/-
NorrellR2.Rung1Cert
===================
Tier 1 (pure-kernel, zero `sorry`, zero `axiom`, zero `native_decide`) formalization of
`PNP-C006` Theorem 2 (UNIFIED-SPEC.md §2):

- **Rung 1 (UNCONDITIONAL pure-kernel verification):**
  `s = 4, I = [(0, 2), (1, 3)], Sh = [0, 1, 2], L = 2, r = 8` (`n₀ = 32, d₀ = 176`),
  `β₀ = 154 / 41`.
  Packs the 25 58-bit primes `p ≡ 1 (mod 12)` into their 1,450-bit CRT product `N₁ > 3³² · 195¹⁷⁶`,
  applies `DFTBridge`'s minimal-orbit shift-Fourier decomposition on the 4 orbit blocks of sizes
  `[24, 18, 21, 18]`, verifies `Tr(M_m^8) mod N₁` by 2 squarings plus a diagonal inner product
  (`M → M² → M⁴ → Tr(M⁴ · M⁴)`) directly in Lean 4's pure GMP `Nat` kernel via `rfl`,
  and concludes:
  - `scaledZNat (rung1Spec.cylMatrix _ _) 154 41 = rung1V` (403 digits, SHA-256 `9b9a201203f5640e`),
  - `154 ^ 7 < 10552 * 41 ^ 7` (strict improvement over Round-1 `PNP-C003`),
  - `gammaNorrell ≤ gammaNorrellProd < 401531 / 1000000`.

- **Rung 2 & Rung 3 (CONDITIONAL pure-kernel theorems + unconditional inequality checks):**
  Parameterized solely on their single integer trace equality `scaledZNat (cylMatrix _) num den = V_k`
  (outside Tier 1's pure-kernel budget; verified independently via multi-backend CRT in `verify_crt_indep.c`),
  with simplicity, `3^d₀ · den^d₀ · V_k < num^(2 d₀)`, `num^7 < 10552 * den^7`, and the decimal
  exponent bounds (`< 401370 / 1000000` and `< 401266 / 1000000`) all proved unconditionally in kernel.
-/
import NorrellR2.DFTBridge

namespace NorrellR2

open scoped BigOperators Matrix

/-! ### 1. Verified `List Nat` modular matrix-squaring kernel -/

/-- Tail-recursive integer dot product (single modular reduction applied at the end). -/
def dotAcc (acc : ℕ) : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => dotAcc (acc + a * b) as bs
  | _, _ => acc

/-- List-of-rows matrix transpose (`d` columns). -/
def transposeList : ℕ → List (List ℕ) → List (List ℕ)
  | 0, _ => []
  | k + 1, m => m.map (fun r => r.headD 0) :: transposeList k (m.map List.tail)

/-- Matrix squaring modulo `mod` using transposed right operand. -/
def sqList (mod d : ℕ) (m : List (List ℕ)) : List (List ℕ) :=
  let mt := transposeList d m
  m.map (fun row => mt.map (fun col => dotAcc 0 row col % mod))

/-- Trace of `m * m` modulo `mod` computed via paired dot products against `mᵀ`. -/
def traceSqAux (mod acc : ℕ) : List (List ℕ) → List (List ℕ) → ℕ
  | r :: rs, c :: cs => traceSqAux mod ((acc + dotAcc 0 r c % mod) % mod) rs cs
  | _, _ => acc % mod

def traceSqList (mod d : ℕ) (m : List (List ℕ)) : ℕ :=
  traceSqAux mod 0 m (transposeList d m)

/-- Trace of `m ^ 8` modulo `mod` using 2 full squarings and 1 diagonal product. -/
def tracePow8List (mod d : ℕ) (m : List (List ℕ)) : ℕ :=
  traceSqList mod d (sqList mod d (sqList mod d m))

/-- Representation invariant linking a `List (List ℕ)` to a `Matrix (Fin d) (Fin d) (ZMod mod)`. -/
def MatRep (mod d : ℕ) (M : List (List ℕ)) (A : Matrix (Fin d) (Fin d) (ZMod mod)) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧
  ∀ i j : Fin d, (((M.getD i.val []).getD j.val 0 : ℕ) : ZMod mod) = A i j

private theorem dotAcc_add (acc : ℕ) : ∀ as bs, dotAcc acc as bs = acc + dotAcc 0 as bs
  | [], _ => by simp [dotAcc]
  | _ :: _, [] => by simp [dotAcc]
  | a :: as, b :: bs => by
    simp only [dotAcc, zero_add]
    rw [dotAcc_add (acc + a * b), dotAcc_add (a * b), Nat.add_assoc]

private theorem dotAcc_eq_sum (mod : ℕ) : ∀ {d : ℕ} (as bs : List ℕ)
    (_ha : as.length = d) (_hb : bs.length = d),
    (dotAcc 0 as bs : ZMod mod) =
      ∑ k : Fin d, ((as.getD k.val 0 : ℕ) : ZMod mod) * ((bs.getD k.val 0 : ℕ) : ZMod mod)
  | 0, [], [], _, _ => by simp [dotAcc]
  | d + 1, a :: as, b :: bs, ha, hb => by
    have ha' : as.length = d := Nat.succ.inj ha
    have hb' : bs.length = d := Nat.succ.inj hb
    simp only [dotAcc, zero_add]
    rw [dotAcc_add, Nat.cast_add, Nat.cast_mul, dotAcc_eq_sum mod as bs ha' hb',
      Fin.sum_univ_succ]
    rfl

private theorem getD_eq_getElem {α : Type*} [Inhabited α] (l : List α) (i : ℕ) (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem length_transposeList : ∀ (k : ℕ) (M : List (List ℕ)),
    (transposeList k M).length = k
  | 0, _ => rfl
  | k + 1, M => by simp [transposeList, length_transposeList k]

private theorem mem_length_transposeList : ∀ (k : ℕ) (M : List (List ℕ)) (r : List ℕ),
    r ∈ transposeList k M → r.length = M.length
  | 0, _, _, h => by simp [transposeList] at h
  | k + 1, M, r, h => by
    simp only [transposeList, List.mem_cons] at h
    rcases h with rfl | h'
    · simp
    · simpa using mem_length_transposeList k (M.map List.tail) r h'

private theorem getD_transposeList : ∀ (k j i : ℕ) (M : List (List ℕ)),
    j < k → i < M.length →
    ((transposeList k M).getD j []).getD i 0 = (M.getD i []).getD j 0
  | 0, _, _, _, hj, _ => by omega
  | k + 1, 0, i, M, _, hi => by
    simp only [transposeList, List.getD_cons_zero]
    rw [getD_eq_getElem _ i (by simpa using hi), List.getElem_map, getD_eq_getElem M i hi]
    cases M[i] <;> rfl
  | k + 1, j + 1, i, M, hj, hi => by
    simp only [transposeList, List.getD_cons_succ]
    rw [getD_transposeList k j i (M.map List.tail) (by omega) (by simpa using hi)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hi, getElem?_pos, Option.map_some,
      Option.getD_some]
    cases M[i] <;> rfl

theorem MatRep.sq {mod d : ℕ} {M : List (List ℕ)} {A : Matrix (Fin d) (Fin d) (ZMod mod)}
    (hM : MatRep mod d M A) : MatRep mod d (sqList mod d M) (A * A) := by
  obtain ⟨hlen, hrlen, hentry⟩ := hM
  refine ⟨by simp [sqList, hlen], ?_, ?_⟩
  · intro r hr
    simp only [sqList, List.mem_map] at hr
    obtain ⟨row, _, rfl⟩ := hr
    simp [length_transposeList]
  · intro i j
    have hi : i.val < M.length := hlen ▸ i.isLt
    have hj : j.val < (transposeList d M).length := (length_transposeList d M).symm ▸ j.isLt
    simp only [sqList]
    rw [getD_eq_getElem _ i.val (by simpa using hi), List.getElem_map,
      getD_eq_getElem _ j.val (by simpa using hj), List.getElem_map, ZMod.natCast_mod]
    have hri : M[i.val].length = d := hrlen M[i.val] (List.getElem_mem hi)
    have hcj : (transposeList d M)[j.val].length = d := by
      rw [mem_length_transposeList d M _ (List.getElem_mem hj), hlen]
    rw [dotAcc_eq_sum mod _ _ hri hcj, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : M[i.val].getD k.val 0 = (M.getD i.val []).getD k.val 0 := by
      rw [getD_eq_getElem M i.val hi]
    have h2 : (transposeList d M)[j.val].getD k.val 0 = (M.getD k.val []).getD j.val 0 := by
      rw [← getD_eq_getElem (transposeList d M) j.val hj [],
        getD_transposeList d j.val k.val M j.isLt (hlen ▸ k.isLt)]
    rw [h1, h2, hentry i k, hentry k j]

private theorem traceSqAux_eq (mod d : ℕ) : ∀ (acc : ℕ) (rs cs : List (List ℕ))
    (_hlen : rs.length = cs.length)
    (_hr : ∀ r ∈ rs, r.length = d) (_hc : ∀ c ∈ cs, c.length = d),
    (traceSqAux mod acc rs cs : ZMod mod) =
      (acc : ZMod mod) + ∑ i : Fin rs.length,
        ∑ k : Fin d, ((rs.getD i.val []).getD k.val 0 : ZMod mod) *
                     ((cs.getD i.val []).getD k.val 0 : ZMod mod)
  | acc, [], [], _, _, _ => by simp [traceSqAux]
  | acc, r :: rs, c :: cs, hlen, hr, hc => by
    simp only [traceSqAux]
    rw [traceSqAux_eq mod d _ rs cs (Nat.succ.inj hlen)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
    simp only [ZMod.natCast_mod, Nat.cast_add]
    rw [show (r :: rs).length = rs.length + 1 from rfl, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    rw [dotAcc_eq_sum mod r c (hr r (List.mem_cons_self ..)) (hc c (List.mem_cons_self ..)),
      add_assoc]

theorem MatRep.traceSq {mod d : ℕ} {M : List (List ℕ)} {A : Matrix (Fin d) (Fin d) (ZMod mod)}
    (hM : MatRep mod d M A) : (traceSqList mod d M : ZMod mod) = (A * A).trace := by
  obtain ⟨hlen, hrlen, hentry⟩ := hM
  unfold traceSqList
  rw [traceSqAux_eq mod d 0 M (transposeList d M) (by rw [hlen, length_transposeList]) hrlen
    (fun c hc => by rw [mem_length_transposeList d M c hc, hlen])]
  simp only [Nat.cast_zero, zero_add, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_bij (fun i _ => ⟨i.val, hlen ▸ i.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using h))
    (fun j _ => ⟨⟨j.val, hlen.symm ▸ j.isLt⟩, Finset.mem_univ _, rfl⟩)
    fun i _ => Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [getD_transposeList d i.val k.val M (hlen ▸ i.isLt) (hlen ▸ k.isLt),
    hentry ⟨i.val, hlen ▸ i.isLt⟩ k, hentry k ⟨i.val, hlen ▸ i.isLt⟩]

theorem MatRep.tracePow8 {mod d : ℕ} {M : List (List ℕ)} {A : Matrix (Fin d) (Fin d) (ZMod mod)}
    (hM : MatRep mod d M A) : (tracePow8List mod d M : ZMod mod) = (A ^ 8).trace := by
  have h8 : A ^ 8 = (A * A * (A * A)) * (A * A * (A * A)) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  rw [h8]
  exact hM.sq.sq.traceSq

/-! ### 2. Rung 1 cylinder spec, 25-prime CRT modulus `N₁`, and `s = 4` orbit table -/

/-- Rung 1 cylindrical seed: `s = 4, I = [(0, 2), (1, 3)], Sh = [0, 1, 2], L = 2, r = 8`
    (`n₀ = 32, d₀ = 176`). -/
def rung1Spec : CylSpec := ⟨4, 8, [(0, 2), (1, 3)], [0, 1, 2], 2⟩

theorem rung1Spec_simple : rung1Spec.IsSimpleSpec := by
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · intro e; fin_cases e <;> decide
  · intro e₁ e₂ h; fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)

/-- The 25 58-bit primes `p ≡ 1 (mod 12)` reconstructed in Stage 1 (`verify_crt_indep.c`). -/
def rung1Primes : List ℕ := [
  288230376151711717,
  288230376151711681,
  288230376151711597,
  288230376151711453,
  288230376151711429,
  288230376151711369,
  288230376151711297,
  288230376151711117,
  288230376151710973,
  288230376151710709,
  288230376151710697,
  288230376151710409,
  288230376151710253,
  288230376151709773,
  288230376151709701,
  288230376151709569,
  288230376151709557,
  288230376151709437,
  288230376151709209,
  288230376151708873,
  288230376151708717,
  288230376151708657,
  288230376151708633,
  288230376151708537,
  288230376151708513
]

/-- 1,450-bit product modulus `N₁ = ∏ rung1Primes > 3^32 · (154 + 41)^176`. -/
def rung1Mod : ℕ :=
  31152557964756870550792582052656036102675896382388697459300939104327789912827568372488916251543220124628556940097043292202511024189639361782378540908196911148384907281274460950923663487876964872291249610139668095202846022143632314200707450344678425253373158492481085133809789908676323876828221910495952151260751029262033058410089164249895051751012808742107605988134435902983248127632087689831994905562845609162440661944028152419223800893

theorem rung1Primes_prod : rung1Primes.prod = rung1Mod := by
  norm_num [rung1Primes, rung1Mod]

/-- Lifted primitive cube root of unity modulo `rung1Mod` (`ω² + ω + 1 ≡ 0 (mod N₁)`). -/
def rung1W : ℕ :=
  19642031389317388701406110196474376008935293284999856944724544788424764476447055286812904125274792253092906136569415165266144938426157360274593158614940106739647049393965467005702652856257193704764893022112184227607470556443468339763795305891171421329323405165335031659562507779156593061548953248283423751476751983066403544996633633987354627483955799154005354451416800490845403904596013833729207631742578290647395748362548255767970786373

/-- Lifted primitive 4th root of unity modulo `rung1Mod` (`ζ² + 1 ≡ 0 (mod N₁)`). -/
def rung1Z : ℕ :=
  25551482214155446132743166180224503301723935627115880963968171500706788770003704250976097137581906902297628863379901885922183911102878200825706645033525079316530324859776571202428464684576211972699772116085537829267782701529167042532802811058495465844677459690179953782063485717555824086376932546661012309437466589062639563161094565629762877859471360914304148743681369508205981104758166471035792554701346652372562380054585655066799509898

/-- Multiplicative inverse of `rung1Z` modulo `rung1Mod`. -/
def rung1ZInv : ℕ :=
  5601075750601424418049415872431532800951960755272816495332767603621001142823864121512819113961313222330928076717141406280327113086761160956671895874671831831854582421497889748495198803300752899591477494054130265935063320614465271667904639286182959408695698802301131351746304191120499790451289363834939841823284440199393495248994598620132173891541447827803457244453066394777267022873921218796202350861498956789878281889442497352424290995

/-- Multiplicative inverse of `4` modulo `rung1Mod`. -/
def rung1Inv4 : ℕ :=
  23364418473567652913094436539492027077006922286791523094475704328245842434620676279366687188657415093471417705072782469151883268142229521336783905681147683361288680460955845713192747615907723654218437207604751071402134516607724235650530587758508818940029868869360813850357342431507242907621166432871964113445563271946524793807566873187421288813259606556580704491100826927237436095724065767373996179172134206871830496458021114314417850670

/-- Exact 403-digit Rung 1 scaled partition function `41^176 · Z_A(154 / 41)`
    (SHA-256 `9b9a201203f5640e884a2afd5b5152a40fcfdd2549b0575f9237358d849fec6b`). -/
def rung1V : ℕ :=
  1523722589704186980430073123556137098323385161459153089781484552830617540480441406207087485585545941596984433004629953388543881136286389177337360567300754442808020443482072526124610333899145800559213444412942041219629170423090134332756267707397441914578125224309008635718220749598756831216275774634190094178246030255153282247245746552760917489138689311112322347933450864065190601398761580932775984774657

theorem rung1Spec_rotInv (w : ZMod rung1Mod) (u v : Fin 4 → ZMod 3) :
    rung1Spec.cylTransfer w (by decide) 154 41 (rotState (by decide) u) (rotState (by decide) v) =
      rung1Spec.cylTransfer w (by decide) 154 41 u v := by
  apply rung1Spec.cylTransfer_rot_invariant w (by decide) 154 41
  let σ : Fin 2 ≃ Fin 2 := ⟨![1, 0], ![1, 0], fun e => by fin_cases e <;> rfl, fun e => by fin_cases e <;> rfl⟩
  refine ⟨σ, fun e => ?_⟩
  fin_cases e <;> decide

theorem rung1W_rel : (rung1W : ZMod rung1Mod) ^ 2 + (rung1W : ZMod rung1Mod) + 1 = 0 := by
  rw [show (rung1W : ZMod rung1Mod) ^ 2 + (rung1W : ZMod rung1Mod) + 1 =
    ((rung1W * rung1W + rung1W + 1 : ℕ) : ZMod rung1Mod) by push_cast; ring,
    ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (by norm_num [rung1W, rung1Mod])

theorem rung1_hasShiftDFT :
    HasShiftDFT 4 (rung1Z : ZMod rung1Mod) (rung1ZInv : ZMod rung1Mod) (rung1Inv4 : ZMod rung1Mod) := by
  have hsq : (rung1Z : ZMod rung1Mod) ^ 2 + 1 = 0 := by
    rw [show (rung1Z : ZMod rung1Mod) ^ 2 + 1 = ((rung1Z * rung1Z + 1 : ℕ) : ZMod rung1Mod) by
      push_cast; ring, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (by norm_num [rung1Z, rung1Mod])
  have hp4 : (rung1Z : ZMod rung1Mod) ^ 4 = 1 := by
    linear_combination ((rung1Z : ZMod rung1Mod) ^ 2 - 1) * hsq
  have hmul : (rung1Z : ZMod rung1Mod) * (rung1ZInv : ZMod rung1Mod) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    norm_num [rung1Z, rung1ZInv, rung1Mod]
  have hinv4 : (4 : ZMod rung1Mod) * (rung1Inv4 : ZMod rung1Mod) = 1 := by
    rw [show (4 : ZMod rung1Mod) = ((4 : ℕ) : ZMod rung1Mod) from rfl, ← Nat.cast_mul,
      ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    norm_num [rung1Inv4, rung1Mod]
  refine ⟨by decide, hmul, hp4, hinv4, fun k hnd => ?_⟩
  rw [Fin.sum_univ_four]
  have hmod : ∀ j : ℕ, (rung1Z : ZMod rung1Mod) ^ (k * j) =
      (rung1Z : ZMod rung1Mod) ^ ((k % 4) * j % 4) := fun j => by
    rw [pow_eq_pow_mod (k * j) hp4, pow_eq_pow_mod _ hp4, Nat.mod_mul_mod, Nat.mod_mod]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, hmod]
  have hr : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h <;> rw [h]
  · linear_combination (1 + (rung1Z : ZMod rung1Mod)) * hsq
  · linear_combination 2 * hsq
  · linear_combination (1 + (rung1Z : ZMod rung1Mod)) * hsq

/-- Little-endian base-3 decoding `ℕ → (Fin 4 → ZMod 3)`. -/
def stateOfNat4 (u : ℕ) (i : Fin 4) : ZMod 3 := ((u / 3 ^ i.val) % 3 : ℕ)

/-- Little-endian base-3 encoding `(Fin 4 → ZMod 3) → ℕ`. -/
def natOfState4 (u : Fin 4 → ZMod 3) : ℕ :=
  (u 0).val + 3 * (u 1).val + 9 * (u 2).val + 27 * (u 3).val

def rotNat4 (u : ℕ) : ℕ :=
  (u / 3) + 27 * (u % 3)

private theorem stateOfNat4_natOfState4 (u : Fin 4 → ZMod 3) :
    stateOfNat4 (natOfState4 u) = u := by
  revert u; decide

private theorem natOfState4_stateOfNat4 (u : Fin 81) :
    natOfState4 (stateOfNat4 u.val) = u.val := by
  revert u; decide

private theorem natOfState4_lt (u : Fin 4 → ZMod 3) : natOfState4 u < 81 := by
  have h0 := (u 0).val_lt; have h1 := (u 1).val_lt
  have h2 := (u 2).val_lt; have h3 := (u 3).val_lt
  simp only [natOfState4]; omega

private theorem rotNat4_spec (u : Fin 81) :
    stateOfNat4 (rotNat4 u.val) = rotState (by decide) (stateOfNat4 u.val) := by
  revert u; decide

private theorem rotNat4_lt (u : ℕ) (hu : u < 81) : rotNat4 u < 81 := by
  simp only [rotNat4]; omega

private theorem rotNat4_iter_spec (k u : ℕ) (hu : u < 81) :
    stateOfNat4 (rotNat4^[k] u) = (rotState (by decide))^[k] (stateOfNat4 u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (rotNat4 u) (rotNat4_lt u hu),
      rotNat4_spec ⟨u, hu⟩]

def orbReps4 : Fin 24 → ℕ :=
  ![0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 20, 22, 23, 25, 26, 40, 41, 44, 50, 53, 80]

def orbPers4 : Fin 24 → ℕ :=
  ![1, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 4, 4, 2, 4, 4, 4, 4, 1, 4, 4, 2, 4, 1]

def orbLookupId4 : Fin 81 → Fin 24 :=
  ![0, 1, 2, 1, 3, 4, 2, 5, 6, 1, 7, 8, 3, 9, 10, 4, 11, 12, 2, 8, 13, 5, 14, 15, 6, 16, 17, 1, 3, 5, 7, 9, 11, 8, 14, 16, 3, 9, 14, 9, 18, 19, 10, 19, 20, 4, 10, 15, 11, 19, 21, 12, 20, 22, 2, 4, 6, 8, 10, 12, 13, 15, 17, 5, 11, 16, 14, 19, 20, 15, 21, 22, 6, 12, 17, 16, 20, 22, 17, 22, 23]

def orbLookupSh4 : Fin 81 → ℕ :=
  ![0, 0, 0, 3, 0, 0, 3, 0, 0, 2, 0, 0, 3, 0, 0, 3, 0, 0, 2, 2, 0, 3, 0, 0, 3, 0, 0, 1, 1, 1, 1, 1, 1, 3, 1, 1, 2, 2, 2, 3, 0, 0, 3, 3, 0, 2, 2, 2, 3, 2, 0, 3, 3, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 3, 2, 2, 3, 3, 0]

private theorem orbRot_lt (a : Fin 24) (j : Fin (orbPers4 a)) :
    rotNat4^[j.val] (orbReps4 a) < 81 := by
  revert a j; decide

/-- Explicit 24-orbit decomposition of `Fin 4 → ZMod 3` under cyclic shift `rotState`. -/
def rung1Orbits : OrbitDecomp (Fin 4 → ZMod 3) 4 (rotState (by decide)) where
  Orb := Fin 24
  rep a := stateOfNat4 (orbReps4 a)
  per a := orbPers4 a
  per_pos a := by revert a; decide
  per_dvd a := by revert a; decide
  rep_periodic a := by
    have hlt : orbReps4 a < 81 := by revert a; decide
    rw [← rotNat4_iter_spec _ _ hlt]
    have heq : rotNat4^[orbPers4 a] (orbReps4 a) = orbReps4 a := by revert a; decide
    rw [heq]
  equiv :=
    { toFun p := stateOfNat4 (rotNat4^[p.2.val] (orbReps4 p.1))
      invFun u :=
        let idx : Fin 81 := ⟨natOfState4 u, natOfState4_lt u⟩
        ⟨orbLookupId4 idx, ⟨orbLookupSh4 idx,
          (by decide : ∀ x : Fin 81, orbLookupSh4 x < orbPers4 (orbLookupId4 x)) idx⟩⟩
      left_inv p := by
        rcases p with ⟨a, j⟩
        have hrlt := orbRot_lt a j
        have h1 : natOfState4 (stateOfNat4 (rotNat4^[j.val] (orbReps4 a))) =
            rotNat4^[j.val] (orbReps4 a) := natOfState4_stateOfNat4 ⟨_, hrlt⟩
        have ha : ∀ (a : Fin 24) (j : Fin (orbPers4 a)),
            orbLookupId4 ⟨rotNat4^[j.val] (orbReps4 a), orbRot_lt a j⟩ = a := by decide
        have hj : ∀ (a : Fin 24) (j : Fin (orbPers4 a)),
            orbLookupSh4 ⟨rotNat4^[j.val] (orbReps4 a), orbRot_lt a j⟩ = j.val := by decide
        apply Sigma.ext
        · simpa [h1] using ha a j
        · exact (Fin.heq_ext_iff (congrArg orbPers4 (by simpa [h1] using ha a j))).mpr
            (by simpa [h1] using hj a j)
      right_inv u := by
        have h : ∀ idx : Fin 81,
            rotNat4^[orbLookupSh4 idx] (orbReps4 (orbLookupId4 idx)) = idx.val := by decide
        have hu := h ⟨natOfState4 u, natOfState4_lt u⟩
        dsimp only at hu ⊢
        rw [hu, stateOfNat4_natOfState4] }
  equiv_apply a j := by
    have hlt : orbReps4 a < 81 := by revert a; decide
    exact rotNat4_iter_spec j.val (orbReps4 a) hlt

/-! ### 3. Computable Rung 1 orbit blocks and pure-kernel trace check -/

def facNat (mod w c : ℕ) : ℕ :=
  if c = 0 then (154 + 41) % mod
  else if c = 1 then (154 + 41 * w) % mod
  else (154 + 41 * (w * w % mod)) % mod

def cylEntryNat (mod f0 f1 f2 u v : ℕ) : ℕ :=
  let fac : ℕ → ℕ := fun c => if c = 0 then f0 else if c = 1 then f1 else f2
  let u0 := u % 3; let u1 := (u / 3) % 3; let u2 := (u / 9) % 3; let u3 := (u / 27) % 3
  let v0 := v % 3; let v1 := (v / 3) % 3; let v2 := (v / 9) % 3; let v3 := (v / 27) % 3
  let dI := fac ((u0 + u2) % 3) * fac ((u1 + u3) % 3) % mod
  let lf := (fac u0 * fac u1 % mod) * (fac u2 * fac u3 % mod) % mod
  let diag := dI * (lf * lf % mod) % mod
  let e0 := (fac ((u0 + v0) % 3) * fac ((u0 + v1) % 3) % mod) * fac ((u0 + v2) % 3) % mod
  let e1 := (fac ((u1 + v1) % 3) * fac ((u1 + v2) % 3) % mod) * fac ((u1 + v3) % 3) % mod
  let e2 := (fac ((u2 + v2) % 3) * fac ((u2 + v3) % 3) % mod) * fac ((u2 + v0) % 3) % mod
  let e3 := (fac ((u3 + v3) % 3) * fac ((u3 + v0) % 3) % mod) * fac ((u3 + v1) % 3) % mod
  let inter := (e0 * e1 % mod) * (e2 * e3 % mod) % mod
  diag * inter % mod

def zpowNat (zp0 zp1 zp2 zp3 k : ℕ) : ℕ :=
  match k % 4 with
  | 0 => zp0
  | 1 => zp1
  | 2 => zp2
  | _ => zp3

def blockEntryNat (mod f0 f1 f2 zp0 zp1 zp2 zp3 m ua ub : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | per + 1, sh =>
    (zpowNat zp0 zp1 zp2 zp3 (m * sh) * cylEntryNat mod f0 f1 f2 ua (rotNat4^[sh] ub) +
      blockEntryNat mod f0 f1 f2 zp0 zp1 zp2 zp3 m ua ub per (sh + 1)) % mod

def buildBlockList (mod w zinv m : ℕ) (act : List (Fin 24)) : List (List ℕ) :=
  let f0 := facNat mod w 0
  let f1 := facNat mod w 1
  let f2 := facNat mod w 2
  let zp0 := 1 % mod
  let zp1 := zinv % mod
  let zp2 := zinv * zinv % mod
  let zp3 := zp2 * zinv % mod
  act.map fun a =>
    let ua := orbReps4 a
    act.map fun b =>
      blockEntryNat mod f0 f1 f2 zp0 zp1 zp2 zp3 m ua (orbReps4 b) (orbPers4 b) 0

def actList0 : List (Fin 24) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def actList1 : List (Fin 24) := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22]
def actList2 : List (Fin 24) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]
def actList3 : List (Fin 24) := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22]

private theorem facNat_cast (mod w : ℕ) (c : ZMod 3) :
    (facNat mod w c.val : ZMod mod) = (154 : ZMod mod) + (41 : ZMod mod) * (w : ZMod mod) ^ c.val := by
  rcases zmod3_cases c with rfl | rfl | rfl <;>
    simp [facNat, ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl] <;> ring

private theorem cylEntryNat_cast (mod w : ℕ) (u v : Fin 81) :
    (cylEntryNat mod (facNat mod w 0) (facNat mod w 1) (facNat mod w 2) u.val v.val : ZMod mod) =
      rung1Spec.cylTransfer (w : ZMod mod) (by decide) 154 41 (stateOfNat4 u.val) (stateOfNat4 v.val) := by
  let F : ZMod 3 → ZMod mod := fun c => (154 : ZMod mod) + (41 : ZMod mod) * (w : ZMod mod) ^ c.val
  have hf : ∀ n : ℕ, ((if n % 3 = 0 then facNat mod w 0 else if n % 3 = 1 then facNat mod w 1
      else facNat mod w 2 : ℕ) : ZMod mod) = F ((n : ZMod 3)) := by
    intro n
    dsimp only [F]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
      simp [h, facNat, ZMod.val_natCast] <;> ring
  have hnorm : ∀ a b : ℕ, (((a % 3 : ℕ) : ZMod 3) + ((b % 3 : ℕ) : ZMod 3)) = ((a + b : ℕ) : ZMod 3) := by
    intro a b; push_cast; simp
  have hrhs : rung1Spec.cylTransfer (w : ZMod mod) (by decide) 154 41 (stateOfNat4 u.val) (stateOfNat4 v.val) =
      (F (stateOfNat4 u.val 0 + stateOfNat4 u.val 2) * F (stateOfNat4 u.val 1 + stateOfNat4 u.val 3)) *
      (F (stateOfNat4 u.val 0) * F (stateOfNat4 u.val 1) * F (stateOfNat4 u.val 2) * F (stateOfNat4 u.val 3)) ^ 2 *
      ((F (stateOfNat4 u.val 0 + stateOfNat4 v.val 0) * F (stateOfNat4 u.val 0 + stateOfNat4 v.val 1) * F (stateOfNat4 u.val 0 + stateOfNat4 v.val 2)) *
       (F (stateOfNat4 u.val 1 + stateOfNat4 v.val 1) * F (stateOfNat4 u.val 1 + stateOfNat4 v.val 2) * F (stateOfNat4 u.val 1 + stateOfNat4 v.val 3)) *
       (F (stateOfNat4 u.val 2 + stateOfNat4 v.val 2) * F (stateOfNat4 u.val 2 + stateOfNat4 v.val 3) * F (stateOfNat4 u.val 2 + stateOfNat4 v.val 0)) *
       (F (stateOfNat4 u.val 3 + stateOfNat4 v.val 3) * F (stateOfNat4 u.val 3 + stateOfNat4 v.val 0) * F (stateOfNat4 u.val 3 + stateOfNat4 v.val 1))) := by
    unfold CylSpec.cylTransfer CylSpec.cylDiag
    change (∏ e : Fin 2, F _) * (∏ i : Fin 4, F _) ^ 2 * (∏ i : Fin 4, ∏ q : Fin 3, F _) = _
    rw [Fin.prod_univ_two, Fin.prod_univ_four, Fin.prod_univ_four]
    simp_rw [Fin.prod_univ_three]
    rfl
  rw [hrhs]
  simp only [stateOfNat4, Nat.pow_zero, Nat.div_one, pow_one, show (3 : ℕ) ^ 2 = 9 from rfl,
    show (3 : ℕ) ^ 3 = 27 from rfl, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, hnorm]
  have hmod3 : ∀ a b : ℕ, ((a % 3 + b % 3 : ℕ) : ZMod 3) = ((a + b : ℕ) : ZMod 3) := by
    intro a b; push_cast; simp
  simp only [cylEntryNat, ZMod.natCast_mod, Nat.cast_mul, hf, hmod3]
  clear hf hmod3
  clear_value F
  simp only [sq]
  ring

private theorem zpowNat_cast (mod zinv : ℕ) (hz4 : (zinv : ZMod mod) ^ 4 = 1) (k : ℕ) :
    (zpowNat (1 % mod) (zinv % mod) (zinv * zinv % mod) ((zinv * zinv % mod) * zinv % mod) k : ZMod mod) =
      (zinv : ZMod mod) ^ k := by
  rw [pow_eq_pow_mod k hz4]
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> simp [zpowNat, h] <;> ring

private theorem blockEntryNat_cast (mod w zinv : ℕ) (hz4 : (zinv : ZMod mod) ^ 4 = 1)
    (m : Fin 4) (ua ub : ℕ) (hua : ua < 81) (hub : ub < 81) :
    ∀ (per sh : ℕ),
      (blockEntryNat mod (facNat mod w 0) (facNat mod w 1) (facNat mod w 2)
        (1 % mod) (zinv % mod) (zinv * zinv % mod) ((zinv * zinv % mod) * zinv % mod)
        m.val ua ub per sh : ZMod mod) =
      ∑ i : Fin per, (zinv : ZMod mod) ^ (m.val * (sh + i.val)) *
        rung1Spec.cylTransfer (w : ZMod mod) (by decide) 154 41
          (stateOfNat4 ua) ((rotState (by decide))^[sh + i.val] (stateOfNat4 ub))
  | 0, _ => by simp [blockEntryNat]
  | per + 1, sh => by
    simp only [blockEntryNat, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ,
      Fin.val_zero, add_zero, Fin.val_succ]
    rw [zpowNat_cast mod zinv hz4, blockEntryNat_cast mod w zinv hz4 m ua ub hua hub per (sh + 1)]
    have hlt : rotNat4^[sh] ub < 81 := by
      induction sh with
      | zero => exact hub
      | succ s ih => rw [Function.iterate_succ_apply']; exact rotNat4_lt _ ih
    rw [cylEntryNat_cast mod w ⟨ua, hua⟩ ⟨rotNat4^[sh] ub, hlt⟩, rotNat4_iter_spec sh ub hub]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [show sh + (i.val + 1) = sh + 1 + i.val by omega]

private theorem tracePow8_block_eq (m : Fin 4) (act : List (Fin 24))
    (hnodup : act.Nodup)
    (hmem : ∀ a : Fin 24, a ∈ act ↔ 4 ∣ m.val * orbPers4 a) :
    (tracePow8List rung1Mod act.length (buildBlockList rung1Mod rung1W rung1ZInv m.val act) : ZMod rung1Mod) =
      (rung1Orbits.blockMatrix (rung1ZInv : ZMod rung1Mod)
        (rung1Spec.cylTransfer (rung1W : ZMod rung1Mod) (by decide) 154 41) m ^ 8).trace := by
  let f : Fin act.length → rung1Orbits.Act m :=
    fun i => ⟨act[i.val], (hmem _).mp (List.getElem_mem i.isLt)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun a => ?_⟩
    · have := congrArg Subtype.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp this)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ((hmem a.1).mpr a.2)
      exact ⟨⟨k, hk⟩, Subtype.ext hka⟩
  let e : Fin act.length ≃ rung1Orbits.Act m := Equiv.ofBijective f hf_bij
  let B := rung1Orbits.blockMatrix (rung1ZInv : ZMod rung1Mod)
    (rung1Spec.cylTransfer (rung1W : ZMod rung1Mod) (by decide) 154 41) m
  let A : Matrix (Fin act.length) (Fin act.length) (ZMod rung1Mod) := B.submatrix e e
  have hrep : MatRep rung1Mod act.length (buildBlockList rung1Mod rung1W rung1ZInv m.val act) A := by
    refine ⟨by simp [buildBlockList], ?_, ?_⟩
    · intro r hr
      simp only [buildBlockList, List.mem_map] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp
    · intro i j
      simp only [buildBlockList]
      rw [getD_eq_getElem _ i.val (by simp), List.getElem_map,
        getD_eq_getElem _ j.val (by simp), List.getElem_map]
      have hua : orbReps4 act[i.val] < 81 := by generalize act[i.val] = x; revert x; decide
      have hub : orbReps4 act[j.val] < 81 := by generalize act[j.val] = x; revert x; decide
      rw [blockEntryNat_cast rung1Mod rung1W rung1ZInv rung1_hasShiftDFT.zinv_pow_s m _ _ hua hub]
      simp only [A, B, Matrix.submatrix_apply, e, f, OrbitDecomp.blockMatrix, rung1Orbits, zero_add]
      rfl
  rw [hrep.tracePow8]
  have hpow8 : ∀ k : ℕ, A ^ k = (B ^ k).submatrix e e := by
    intro k
    induction k with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      exact Matrix.submatrix_mul_equiv (B ^ k) B e e e
  rw [hpow8 8, Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp e (fun x => (B ^ 8) x x)

-- Exact pure-kernel modular block traces `Tr(M_m^8) mod N₁` verified strictly by `rfl`
-- (zero `native_decide`, zero `Lean.ofReduceBool`).
set_option maxRecDepth 2000000 in
theorem rung1_block0_trace :
    tracePow8List rung1Mod actList0.length (buildBlockList rung1Mod rung1W rung1ZInv 0 actList0) =
      1523722299356630049431463198694525571768039290222594428850809770117934693436741576271594166643600978966251029409121308551895886628040601704132988942257286455498397179069274441591493615541747858024215805209500614048095500990131768990503992155641817987290895128077855079385137570271031272548311763035860284383397369379147759070887951811853965320972713448487678262572602412912666478585911020932775984774657 := rfl

set_option maxRecDepth 2000000 in
theorem rung1_block1_trace :
    tracePow8List rung1Mod actList1.length (buildBlockList rung1Mod rung1W rung1ZInv 1 actList1) =
      1653056986797708649041936486512628050162777867264485248457168539421782114293450094284674371645514206058390924524788591134824658617144026194929824167117043338365028546964432753923163719626375853024087133882197635431835011627395656734823425650815528742119025737899403817769816371505893300561067062899048012609444577270847253328862442758552185355119748937299071678510914209994683520000000000000000 := rfl

set_option maxRecDepth 2000000 in
theorem rung1_block2_trace :
    tracePow8List rung1Mod actList2.length (buildBlockList rung1Mod rung1W rung1ZInv 2 actList2) =
      287041442957403192626777738553530089770911002926401704285798345768200135601348593130372596219339704991478726795787070812238596470238916319235183819653075536587682740990604251210511070503282245933155267159407138398569288342087460962082108772625656172611993102080534275543788092815656177410476195683996752635657116368634663288083182066651061605152385146210762705094130695702823483520000000000000000 := rfl

set_option maxRecDepth 2000000 in
theorem rung1_block3_trace :
    tracePow8List rung1Mod actList3.length (buildBlockList rung1Mod rung1W rung1ZInv 3 actList3) =
      1653056986797708649041936486512628050162777867264485248457168539421782114293450094284674371645514206058390924524788591134824658617144026194929824167117043338365028546964432753923163719626375853024087133882197635431835011627395656734823425650815528742119025737899403817769816371505893300561067062899048012609444577270847253328862442758552185355119748937299071678510914209994683520000000000000000 := rfl

/-- **Unconditional pure-kernel Rung 1 trace identity:**
    `41^176 · Z_A(154 / 41) = rung1V` (403 digits, SHA-256 `9b9a201203f5640e`). -/
theorem rung1_scaledZ_eq :
    scaledZNat (rung1Spec.cylMatrix (by decide) (by decide)) 154 41 = rung1V := by
  apply scaledZNat_cyl_eq_of_ring_mod rung1Spec (by decide) (by decide) 154 41 rung1V rung1Mod
  · decide
  · norm_num [rung1V, rung1Mod]
  · exact rung1W_rel
  · refine (rung1Orbits.trace_pow_eq_sum_blocks (rotState_pow_s (by decide)) rung1_hasShiftDFT _
      (rung1Spec_rotInv (rung1W : ZMod rung1Mod)) 8).trans ?_
    rw [Fin.sum_univ_four]
    rw [← tracePow8_block_eq 0 actList0 (by decide) (by decide),
        ← tracePow8_block_eq 1 actList1 (by decide) (by decide),
        ← tracePow8_block_eq 2 actList2 (by decide) (by decide),
        ← tracePow8_block_eq 3 actList3 (by decide) (by decide)]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    rw [rung1_block0_trace, rung1_block1_trace, rung1_block2_trace, rung1_block3_trace]
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    norm_num [rung1V, rung1Mod]

theorem rung1_I2_ineq : 3 ^ 176 * 41 ^ 176 * rung1V < 154 ^ 352 := by
  decide

theorem rung1_beats_m21_nat : 154 ^ 7 < 10552 * 41 ^ 7 := by
  norm_num

theorem rung1_lt_betaMF : (154 : ℝ) / 41 < betaMF := by
  unfold betaMF
  have h2 : (185 / 41 : ℝ) ^ 2 < 21 := by norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21), Real.sqrt_nonneg 21]

theorem rung1_I2 :
    Z_H_re (rung1Spec.cylMatrix (by decide) (by decide)) ((154 : ℝ) / 41) <
      (((154 : ℝ) / 41) ^ 2 / 3) ^ (rung1Spec.r * rung1Spec.dPerLayer) := by
  apply I2_of_scaled_eq (by decide) (V := rung1V)
  · rw [← scaledZNat_cast_real _ (by decide), rung1_scaledZ_eq]
  · simpa [rung1Spec, CylSpec.dPerLayer] using rung1_I2_ineq

/-- **Headline pure-kernel Rung 1 theorem (`PNP-C006` Thm. 2, Rung 1):**
    `γ_N^prod ≤ log(154 / 41) / (3 · log 3)`. -/
theorem gammaNorrellProd_rung1_le :
    gammaNorrellProd ≤ Real.log ((154 : ℝ) / 41) / (3 * Real.log (3 : ℝ)) :=
  gammaNorrellProd_le_of_seed (by decide) (rung1Spec.cylMatrix (by decide) (by decide))
    (by norm_num) rung1_lt_betaMF rung1_I2

/-- Strict improvement of Rung 1 over Round-1 `PNP-C003` (`log₃(10552) / 21`). -/
theorem gammaNorrellProd_rung1_lt_m21 :
    gammaNorrellProd < Real.log (10552 : ℝ) / (21 * Real.log (3 : ℝ)) :=
  lt_of_le_of_lt gammaNorrellProd_rung1_le
    (exponent_lt_m21_of_pow7 (by decide) (by decide) rung1_beats_m21_nat)

set_option maxRecDepth 200000 in
/-- **Headline pure-kernel numeric bound:** `γ_N^prod < 0.401531` (unconditional, zero `native_decide`). -/
theorem gammaNorrellProd_rung1_lt : gammaNorrellProd < 401531 / 1000000 := by
  have h1 : Real.log ((154 : ℝ) / 41) / (3 * Real.log (3 : ℝ)) < (577 : ℝ) / 1437 :=
    exponent_lt_rat_of_pow (by decide) (by decide) (by decide) (by decide)
  linarith [gammaNorrellProd_rung1_le]

/-- Consequence for general qutrit stabilizer rank: `γ_N < 0.401531`. -/
theorem gammaNorrell_rung1_lt : gammaNorrell < 401531 / 1000000 :=
  lt_of_le_of_lt gammaNorrell_le_gammaNorrellProd gammaNorrellProd_rung1_lt

/-! ### 4. Conditional pure-kernel theorems for Rung 2 (`< 0.401370`) and Rung 3 (`< 0.401266`) -/

/-- Rung 2 cylindrical seed: `s = 6, I = [], Sh = [0, 1, 2, 3], L = 1, r = 18` (`n₀ = 108, d₀ = 540`). -/
def rung2Spec : CylSpec := ⟨6, 18, [], [0, 1, 2, 3], 1⟩

theorem rung2Spec_simple : rung2Spec.IsSimpleSpec :=
  ⟨by decide, by decide, fun e => e.elim0, fun e => e.elim0, by decide⟩

/-- Exact 1,327-digit Rung 2 scaled partition function `61^540 · Z_A(229 / 61)`
    (SHA-256 `6b1f87767de10f8f8d45c2c3b3396d66f9a32b149bf5c7b70e2a3d8a0b5b2bb3`). -/
def rung2V : ℕ :=
  7872464545918654752558503239519006144465876726306803912841768365388589254055234372478515446652783668895815595898941690804997924871640588778239214663447626334421416230107637506121794002336217412242027109451124471437362698521211286932826589590411049619313068174107367882875037913113690086574093681728861972791193370184086965580985842519253177027009596344713875988778600547188845959793443327638831956587536467714589788330654141268951400038828893055505680493002978423964248421358592657129810097146467136720710982356316615379839233472200541276463423293266731121652697969962755226061900933675057971966330354807708282840444501373776730422883412844216775322183572615272760079015339717713124485622067268131356640322517723711941976386003438748244878109854791083248463968648089390394704013322861370400698114528020785288223302487889521615329890968710048548789690233387012016303089589331516962792909953163507885222033344606799114997801660750754470889838874415710241139538184405394381961640637969018002581091560918905841558963010006136464316689500725366766246635438109244534003615696463825873092913489195013160592609344446192649860331785830382838634421142025050531161038205831038095021313413929779151276014083979120396083294587038060002025791740693264420334788176456966534458929515577988995487941871168390727917794583122902759531688555572098

set_option maxRecDepth 200000 in
theorem rung2_I2_ineq : 3 ^ 540 * 61 ^ 540 * rung2V < 229 ^ 1080 := by
  decide

theorem rung2_beats_m21_nat : 229 ^ 7 < 10552 * 61 ^ 7 := by
  norm_num

theorem rung2_lt_betaMF : (229 : ℝ) / 61 < betaMF := by
  unfold betaMF
  have h2 : (275 / 61 : ℝ) ^ 2 < 21 := by norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21), Real.sqrt_nonneg 21]

set_option maxRecDepth 200000 in
/-- **Conditional pure-kernel Rung 2 theorem:** Given the single trace equality
    `61^540 · Z_A(229 / 61) = rung2V`, `γ_N^prod < 0.401370`. -/
theorem gammaNorrellProd_rung2_lt
    (hTrace : scaledZNat (rung2Spec.cylMatrix (by decide) (by decide)) 229 61 = rung2V) :
    gammaNorrellProd < 401370 / 1000000 := by
  have hI2 : Z_H_re (rung2Spec.cylMatrix (by decide) (by decide)) ((229 : ℝ) / 61) <
      (((229 : ℝ) / 61) ^ 2 / 3) ^ (rung2Spec.r * rung2Spec.dPerLayer) := by
    apply I2_of_scaled_eq (by decide) (V := rung2V)
    · rw [← scaledZNat_cast_real _ (by decide), hTrace]
    · simpa [rung2Spec, CylSpec.dPerLayer] using rung2_I2_ineq
  have hle := gammaNorrellProd_le_of_seed (by decide)
    (rung2Spec.cylMatrix (by decide) (by decide)) (by norm_num) rung2_lt_betaMF hI2
  have h1 : Real.log ((229 : ℝ) / 61) / (3 * Real.log (3 : ℝ)) < (293 : ℝ) / 730 :=
    exponent_lt_rat_of_pow (by decide) (by decide) (by decide) (by decide)
  linarith

/-- Rung 3 cylindrical seed: `s = 7, I = [], Sh = [0, 1, 2, 4], L = 1, r = 25` (`n₀ = 175, d₀ = 875`). -/
def rung3Spec : CylSpec := ⟨7, 25, [], [0, 1, 2, 4], 1⟩

theorem rung3Spec_simple : rung3Spec.IsSimpleSpec :=
  ⟨by decide, by decide, fun e => e.elim0, fun e => e.elim0, by decide⟩

/-- Exact 2,294-digit Rung 3 scaled partition function `89^875 · Z_A(334 / 89)`
    (SHA-256 `47ba31191ba4c488c8d85e7069bcf4bf5bb7b1200c818fcce462ef6550a870fa`). -/
def rung3V : ℕ :=
  22759021550641196078935625190902022412282200608211039789504914455113227206503040605938860377875444300720926683506702452110350284890341981638217797047298968717845480614741562660087814277581316399556972676425631590027867371584724821075961733710564746815407435397525889990640293289602540000362898396759475374493145025312934367275822798554321839697340846997395458072309073179936614395374516360831107178608560683166342475771582089908755429189371359093837076849037001838184044965558494391636423889640004965689042585456326245389057729480861118151955957590060097070387958798424032320307561740860392882348734121587008123737616726765325960224230498489263997948873002221033458715123634548624045148943478665452370343216113707511286227454940107980177560264666256264057544976770593448718483473534071039689477032493500410059829723873387652447279503289304499990004982693060790194152855888014296611844246301107948897344497992524901302228310491232425701479511537239891226214239973083788192433042737458959533591554632324817286489179898034568089358817361260586623736779497812543387440258607842287241895323215401546916716809367426047820310345950453629454766110031837324416860617174654840230547866542176006313976593397825049068829256117158303498696423642551282758774048048945739646825171961326932156374283245820977972009341047503520400058290667793748995438676869477731118824401389620193012968305044198317607777023498721903722501412489570741996848495921432695743390351208021729473406780095649913255192000641915560195606593965147667873465509315163837189464641683317412563882978446188568191409110537344179646480691352739626784484383566715852788210349869370335354392399196482224420514235488558235878553959315629972069969261115715109083857896674952279763868732014450930414335546250842649607314517326701922277444497448213559360826270641208260422850190605439756065221077302277054150792834867044215490045919988082710991973843551763013602783470714276190298951271010446995359864990825898271225495627369080338817321107505089140432687811313803850400049214538151246288182666046549496643894621671895806339710124235564190220100852533467243867126495004971580901700848362303098761688416583104406548419917738302249343999707355132931939743527550723594823307644124793505513104295749620607694338296407190130100606423440754051308435737539

set_option maxRecDepth 200000 in
theorem rung3_I2_ineq : 3 ^ 875 * 89 ^ 875 * rung3V < 334 ^ 1750 := by
  decide

theorem rung3_beats_m21_nat : 334 ^ 7 < 10552 * 89 ^ 7 := by
  norm_num

theorem rung3_lt_betaMF : (334 : ℝ) / 89 < betaMF := by
  unfold betaMF
  have h2 : (401 / 89 : ℝ) ^ 2 < 21 := by norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21), Real.sqrt_nonneg 21]

set_option maxRecDepth 200000 in
/-- **Conditional pure-kernel Rung 3 theorem:** Given the single trace equality
    `89^875 · Z_A(334 / 89) = rung3V`, `γ_N^prod < 0.401266`. -/
theorem gammaNorrellProd_rung3_lt
    (hTrace : scaledZNat (rung3Spec.cylMatrix (by decide) (by decide)) 334 89 = rung3V) :
    gammaNorrellProd < 401266 / 1000000 := by
  have hI2 : Z_H_re (rung3Spec.cylMatrix (by decide) (by decide)) ((334 : ℝ) / 89) <
      (((334 : ℝ) / 89) ^ 2 / 3) ^ (rung3Spec.r * rung3Spec.dPerLayer) := by
    apply I2_of_scaled_eq (by decide) (V := rung3V)
    · rw [← scaledZNat_cast_real _ (by decide), hTrace]
    · simpa [rung3Spec, CylSpec.dPerLayer] using rung3_I2_ineq
  have hle := gammaNorrellProd_le_of_seed (by decide)
    (rung3Spec.cylMatrix (by decide) (by decide)) (by norm_num) rung3_lt_betaMF hI2
  have h1 : Real.log ((334 : ℝ) / 89) / (3 * Real.log (3 : ℝ)) < (317 : ℝ) / 790 :=
    exponent_lt_rat_of_pow (by decide) (by decide) (by decide) (by decide)
  linarith

end NorrellR2
