/-
NorrellR2.SingleStageConverse
=============================
Tier 1 (pure-kernel, zero `sorry`, zero `axiom`, zero `native_decide`) formalization of
`PNP-C007` Proposition 3, Parts (a), (b), and (c)(i) (UNIFIED-SPEC.md §§2–3):

- **Part (a):** Classical congruence `c_H(M) ≡ (-1)^{|M| - 1} (mod 3)` whenever
  `|M| ≥ 2 · rank(H_M) + 1` (via the `π`-adic proof in `Eis = ℤ[ω]`), direct-sum
  multiplicativity of `fHat H = (-1)^n + c_H(univ)`, Olson's multiset sharpness for all `h ≥ 1`,
  concrete distinct-nonzero 2-core sharpness witnesses `H₂` (`2 × 4`) and `H₃*` (`3 × 6`),
  all `h ≥ 2` 2-core sharpness via `2a + 3b = h`, and the `h = 1` distinct-nonzero impossibility
  (`[(1), (2)]` gives `c_H = 1`).
- **Part (b):** Lightweight representation `EisLoc` of the discrete valuation ring
  `R = ℤ[ω]_{(π)}` (fractions with `3 ∤ den.norm`), ring homomorphisms `toZMod3 : EisLoc →+* ZMod 3`
  and injective `toComplex : EisLoc →+* ℂ`, formal collected support `R_single(t, s; H, α)` for
  arbitrary `K`-adaptive (even non-factored, and specialized to factored `(λ, μ)`) `R`-affine
  weights starting from Poisson identity `(P)`, soundness reconstruction theorem verifying
  `∑ d, collectedCoeff t s H α d • dictVec d = norAPowVec (3 * t + s)`, disjoint `L_H` and
  `B(M, a)` buckets yielding `R_single ≥ LB(t, s, h)`, exact match
  `LB t s 1 = norrellProdBound t s`, rank-deficient `H'` Poisson leaf collapse, and the sharpness
  witness `μ = (-ω / π, 1 / π, 0)` demonstrating necessity of excluding `π` from denominators.
- **Part (c)(i):** Existence and uniqueness of `ρ* ∈ (1/8, 1/2)` (`h₃(2ρ*) = 3ρ*`) and
  `ρ_sing ∈ (1/4, 1/2)` (`h₃(2ρ_sing) = ρ_sing`), rational bracket
  `401823 / 1000000 < γ_∞ = (1 + ρ*) / 3`, Case 1 / Case 2 `ceil`-subadditivity with explicit
  finite-strip bounds on `t < 100` and `s < 50`, matching upper bound at
  `(t, s, h) = (m / 3, m % 3, ⌈ρ* t⌉₊)` via Chernoff bound giving
  `Filter.liminf minExpLB Filter.atTop = gammaInf` (in fact `Filter.Tendsto`), the super-additive
  bound `gammaMixed u ≥ (3 * gammaInf + u * rhoSing) / (3 + u)` for all `u ≥ 0`, and existence/
  uniqueness + strictness of the mixed-regime Legendre saddle `(1 + r*) / (3 + u)` for all `u > 0`.
  (Note: the elementary maximum-term binomial lower bound `3^{n h₃(k/n)} / (n + 1) ≤ C(n, k)` is
  used in place of Robbins' `1 / √(2n)` factor, as both contribute `O(log n / n)` and prove the
  exact same asymptotic theorems with zero extra analytic overhead.)
-/
import NorrellR2.DFTBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Order.IntermediateValue

namespace NorrellR2

open scoped BigOperators Matrix

/-! ### 1. Part (a): Classical mod-3 congruence via `π`-adic valuation in `ℤ[ω]` and sharpness -/

instance : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have hn : x.norm * y.norm = 0 := by rw [← Eis.norm_mul, hxy]; rfl
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((Eis.norm_eq_zero_iff x).mp hx)
    · exact Or.inr ((Eis.norm_eq_zero_iff y).mp hy)

instance : Nontrivial Eis := ⟨0, 1, by decide⟩

instance : IsDomain Eis := NoZeroDivisors.to_isDomain _

private theorem castAdd_ne_natAdd_fin {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := fun h => by
  have := congrArg Fin.val h; dsimp at this; omega

private theorem rank_submatrix_cols_equiv {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (H : Matrix (Fin h) β (ZMod 3)) (e : α ≃ β) :
    (H.submatrix id e).rank = H.rank := by
  have hrange : LinearMap.range (H.submatrix id e).mulVecLin = LinearMap.range H.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ e.symm, funext fun r => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact (Equiv.sum_comp e (fun b => H r b * x (e.symm b))).symm.trans
        (Finset.sum_congr rfl fun a _ => by rw [Equiv.symm_apply_apply])
    · rintro ⟨y, rfl⟩
      refine ⟨y ∘ e, funext fun r => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact Equiv.sum_comp e (fun b => H r b * y b)
  exact congrArg (fun S : Submodule (ZMod 3) (Fin h → ZMod 3) => Module.finrank (ZMod 3) S) hrange

/-- Column restriction `H_M` of `H : Matrix (Fin h) (Fin n) (ZMod 3)` to `M : Finset (Fin n)`. -/
def submatrixCols {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (M : Finset (Fin n)) :
    Matrix (Fin h) M (ZMod 3) :=
  fun r j => H r j.1

theorem rank_submatrixCols_le {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (M : Finset (Fin n)) :
    (submatrixCols H M).rank ≤ h := by
  calc (submatrixCols H M).rank
      = Module.finrank (ZMod 3) (LinearMap.range (submatrixCols H M).mulVecLin) := rfl
    _ ≤ Module.finrank (ZMod 3) (Fin h → ZMod 3) := Submodule.finrank_le _
    _ = h := Module.finrank_fin_fun (ZMod 3)

theorem rank_eq_height_iff_vecMul_inj {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) :
    H.rank = h ↔ ∀ u : Fin h → ZMod 3, H.vecMul u = 0 → u = 0 := by
  rw [← Matrix.rank_transpose, Matrix.rank]
  have hdim := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  simp only [Module.finrank_fin_fun] at hdim
  constructor
  · intro hr u hu
    have hk0 : Module.finrank (ZMod 3) (LinearMap.ker Hᵀ.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker Hᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk0
    have hmem : u ∈ LinearMap.ker Hᵀ.mulVecLin := by
      simpa [LinearMap.mem_ker, Matrix.mulVec_transpose] using hu
    rwa [hbot, Submodule.mem_bot] at hmem
  · intro hinj
    have hbot : LinearMap.ker Hᵀ.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      exact hinj u (by simpa [LinearMap.mem_ker, Matrix.mulVec_transpose] using hu)
    rw [hbot, finrank_bot, add_zero] at hdim
    exact hdim

/-- Replace any matrix `H` over `ZMod 3` by a full-row-rank matrix `G` with `H.rank` rows and
    identical right kernel (`G *ᵥ x = 0 ↔ H *ᵥ x = 0`). -/
theorem exists_fullRank_same_ker {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) :
    ∃ G : Matrix (Fin H.rank) (Fin n) (ZMod 3),
      G.rank = H.rank ∧ ∀ x : Fin n → ZMod 3, G.mulVec x = 0 ↔ H.mulVec x = 0 := by
  set rk := H.rank
  let R := LinearMap.range H.mulVecLin
  have hfr : Module.finrank (ZMod 3) R = rk := rfl
  let e : R ≃ₗ[ZMod 3] (Fin rk → ZMod 3) :=
    LinearEquiv.ofFinrankEq R (Fin rk → ZMod 3) (by simp [hfr])
  let f : (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin rk → ZMod 3) := e.toLinearMap.comp H.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' f, ?_, ?_⟩
  · have hsurj : Function.Surjective f := e.surjective.comp H.mulVecLin.surjective_rangeRestrict
    rw [Matrix.rank, show (LinearMap.toMatrix' f).mulVecLin = Matrix.toLin' (LinearMap.toMatrix' f) from rfl,
      Matrix.toLin'_toMatrix', LinearMap.range_eq_top.mpr hsurj]
    simp
  · intro x
    have hfx : (LinearMap.toMatrix' f).mulVec x = e (H.mulVecLin.rangeRestrict x) := by
      simpa [f] using congrFun (Matrix.toLin'_apply (LinearMap.toMatrix' f) x).symm |> fun _ => by
        rw [← Matrix.toLin'_apply, LinearMap.toLin'_toMatrix']; rfl
    rw [hfx, map_eq_zero_iff e e.injective]
    simp [Subtype.ext_iff]

/-- Alternating binary-kernel sum `c_H(M) = ∑_{∅ ≠ K ⊆ M, H 1_K = 0} (-1)^{|M| - |K|}`. -/
def cH {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (M : Finset (Fin n)) : ℤ :=
  ∑ K ∈ M.powerset.filter (fun K => K.Nonempty ∧ inBinKer H K), (-1 : ℤ) ^ (M.card - K.card)

/-- Including `K = ∅`: `fHat(H) = (-1)^n + c_H(univ) = ∑_{K ∈ binKer H} (-1)^{n - |K|}`. -/
def fHat {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) : ℤ :=
  ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (inBinKer H), (-1 : ℤ) ^ (n - K.card)

theorem fHat_eq_add_cH {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) :
    fHat H = (-1 : ℤ) ^ n + cH H Finset.univ := by
  unfold fHat cH
  have hsplit : (Finset.univ : Finset (Finset (Fin n))).filter (inBinKer H) =
      insert ∅ ((Finset.univ : Finset (Fin n)).powerset.filter
        (fun K => K.Nonempty ∧ inBinKer H K)) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.powerset_univ, Finset.nonempty_iff_ne_empty]
    by_cases hK : K = ∅
    · subst hK; simp [inBinKer_empty]
    · simp [hK]
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private theorem macWilliams_neg_one_eis {h m : ℕ} (G : Matrix (Fin h) (Fin m) (ZMod 3)) :
    (3 : Eis) ^ h * (fHat G : Eis) =
      ∑ u : Fin h → ZMod 3,
        ∏ j : Fin m, ((-1 : Eis) + Eis.omega ^ (∑ r : Fin h, u r * G r j).val) := by
  apply Eis.toComplex_inj
  rw [map_mul, map_pow, map_ofNat, map_intCast, map_sum]
  have havg := matrix_phase_avg G (fun _ : Fin m => (-1 : ℂ)) (fun _ : Fin m => (1 : ℂ))
  have h3 : (3 : ℂ) ^ h * (1 / 3 : ℂ) ^ h = 1 := by rw [← mul_pow]; norm_num
  have hrhs : (fHat G : ℂ) = ∑ K ∈ (Finset.univ : Finset (Finset (Fin m))).filter (inBinKer G),
      (∏ _j ∈ Kᶜ, (-1 : ℂ)) * (∏ _j ∈ K, (1 : ℂ)) := by
    unfold fHat; push_cast
    refine Finset.sum_congr rfl fun K _ => by simp [Finset.card_compl, Fintype.card_fin]
  rw [hrhs, ← havg]
  calc (3 : ℂ) ^ h * ((1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
          ∏ j : Fin m, (-1 + omega3 ^ (∑ r : Fin h, u r * G r j).val * 1))
      = ((3 : ℂ) ^ h * (1 / 3 : ℂ) ^ h) * _ := by ring
    _ = ∑ u : Fin h → ZMod 3,
          Eis.toComplex (∏ j : Fin m, (-1 + Eis.omega ^ (∑ r : Fin h, u r * G r j).val)) := by
        rw [h3, one_mul]
        refine Finset.sum_congr rfl fun u _ => by simp [Eis.toComplex]

private theorem pi_dvd_neg_one_add_omega_pow (c : ZMod 3) :
    Eis.pi ∣ (-1 : Eis) + Eis.omega ^ c.val := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · simp
  · refine ⟨-1, ?_⟩; ext <;> decide
  · refine ⟨Eis.omega ^ 2, ?_⟩; ext <;> decide

/-- **Proposition 3(a) (credited classical mod-3 congruence via `π`-adic proof in `ℤ[ω]`):**
    Whenever `|M| ≥ 2 · rank(H_M) + 1`, `c_H(M) ≡ (-1)^{|M| - 1} (mod 3)`. -/
theorem cH_mod_three_eq {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (M : Finset (Fin n))
    (hcard : 2 * (submatrixCols H M).rank + 1 ≤ M.card) :
    (cH H M : ZMod 3) = ((-1 : ℤ) ^ (M.card - 1) : ZMod 3) := by
  classical
  set m := M.card
  let e : Fin m ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let HM : Matrix (Fin h) (Fin m) (ZMod 3) := fun r j => H r (e j).1
  have hrk_eq : HM.rank = (submatrixCols H M).rank := rank_submatrix_cols_equiv (submatrixCols H M) e
  obtain ⟨G, _, hGker⟩ := exists_fullRank_same_ker HM
  let rk := HM.rank
  have hpi_pow : Eis.pi ^ m ∣ (3 : Eis) ^ rk * (fHat G : Eis) := by
    rw [macWilliams_neg_one_eis]
    refine Finset.dvd_sum fun u _ => ?_
    have hd : ∀ s : Finset (Fin m), Eis.pi ^ s.card ∣
        ∏ j ∈ s, ((-1 : Eis) + Eis.omega ^ (∑ r : Fin rk, u r * G r j).val) := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.prod_insert ha, mul_comm (Eis.pi ^ s.card)]
        exact mul_dvd_mul (pi_dvd_neg_one_add_omega_pow _) ih
    simpa [Finset.card_univ, Fintype.card_fin] using hd Finset.univ
  have h2rk : 2 * rk + 1 ≤ m := by dsimp only [rk]; omega
  have hpi_dvd1 : Eis.pi ^ (2 * rk + 1) ∣ (3 : Eis) ^ rk * (fHat G : Eis) :=
    dvd_trans (pow_dvd_pow Eis.pi h2rk) hpi_pow
  rw [Eis.three_eq_neg_omega_sq_mul_pi_sq, mul_pow, ← pow_mul] at hpi_dvd1
  obtain ⟨q, hq⟩ := hpi_dvd1
  have hpi_ne : Eis.pi ≠ 0 := by intro h; have := congrArg Eis.a h; norm_num [Eis.pi] at this
  have hcancel : (-(Eis.omega ^ 2)) ^ rk * (fHat G : Eis) = Eis.pi * q := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * rk) hpi_ne)
    linear_combination hq
  have hpi_dvd_fhat : Eis.pi ∣ (fHat G : Eis) := by
    refine ⟨(-Eis.omega) ^ rk * q, ?_⟩
    have hunit : (-Eis.omega) ^ rk * (-(Eis.omega ^ 2)) ^ rk = 1 := by
      rw [← mul_pow]
      have : (-Eis.omega) * (-(Eis.omega ^ 2)) = 1 := by ext <;> decide
      rw [this, one_pow]
    linear_combination (-Eis.omega) ^ rk * hcancel - (fHat G : Eis) * hunit
  have hfhat_zmod : (fHat G : ZMod 3) = 0 := by
    have := (Eis.dvd_pi_iff_toZMod3_eq_zero _).mp hpi_dvd_fhat
    simpa using this
  have hfhat_eq : fHat G = (-1 : ℤ) ^ m + cH H M := by
    rw [fHat_eq_add_cH]
    congr 1
    unfold cH
    refine Finset.sum_bij (fun K _ => K.image (fun j => (e j).1)) ?_ ?_ ?_ ?_
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hK ⊢
      refine ⟨fun x hx => ?_, hK.1.image _, ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (e j).2
      · have hHM0 : HM.mulVec (indVec K) = 0 := (hGker (indVec K)).mp ((inBinKer_iff_mulVec G K).mp hK.2)
        rw [inBinKer_iff_mulVec]
        funext r
        have hr0 := congrFun hHM0 r
        simp only [Matrix.mulVec, dotProduct, indVec, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Pi.zero_apply] at hr0 ⊢
        rwa [Finset.sum_image (fun a _ b _ h => e.injective (Subtype.ext h))]
    · intro K₁ _ K₂ _ h
      exact Finset.image_injective (fun a b hab => e.injective (Subtype.ext hab)) h
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_powerset] at hL
      let K : Finset (Fin m) := Finset.univ.filter (fun j => (e j).1 ∈ L)
      have himg : K.image (fun j => (e j).1) = L := by
        ext x
        simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx; exact ⟨e.symm ⟨x, hL.1 hx⟩, by simpa using hx, by simp⟩
      refine ⟨K, ?_, himg⟩
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      obtain ⟨x, hx⟩ := hL.2.1
      refine ⟨⟨e.symm ⟨x, hL.1 hx⟩, by simp [K, hx]⟩, ?_⟩
      rw [inBinKer_iff_mulVec, show G *ᵥ indVec K = 0 ↔ HM *ᵥ indVec K = 0 from hGker (indVec K)]
      funext r
      have hr0 := hL.2.2 r
      simp only [Matrix.mulVec, dotProduct, indVec, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter, Pi.zero_apply, HM]
      rwa [← himg, Finset.sum_image (fun a _ b _ h => e.injective (Subtype.ext h))] at hr0
    · intro K _
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_image_of_injective K (fun a b hab => e.injective (Subtype.ext hab))]
  rw [hfhat_eq, Int.cast_add] at hfhat_zmod
  have hneg : ((-1 : ℤ) ^ m : ZMod 3) = -((-1 : ℤ) ^ (m - 1) : ZMod 3) := by
    have hm1 : 1 ≤ m := by omega
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    push_cast; ring
  push_cast at hfhat_zmod hneg ⊢
  linear_combination hfhat_zmod - hneg

theorem cH_mod_three_ne_zero {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (M : Finset (Fin n))
    (hcard : 2 * (submatrixCols H M).rank + 1 ≤ M.card) :
    (cH H M : ZMod 3) ≠ 0 := by
  rw [cH_mod_three_eq H M hcard]
  push_cast
  exact pow_ne_zero _ (by decide)

/-- Block-diagonal direct sum `H₁ ⊕ H₂` over `ZMod 3`. -/
def blockDiagMat {h₁ n₁ h₂ n₂ : ℕ} (H₁ : Matrix (Fin h₁) (Fin n₁) (ZMod 3))
    (H₂ : Matrix (Fin h₂) (Fin n₂) (ZMod 3)) : Matrix (Fin (h₁ + h₂)) (Fin (n₁ + n₂)) (ZMod 3) :=
  fun r c =>
    Fin.addCases
      (fun r₁ => Fin.addCases (fun c₁ => H₁ r₁ c₁) (fun _ => 0) c)
      (fun r₂ => Fin.addCases (fun _ => 0) (fun c₂ => H₂ r₂ c₂) c)
      r

/-- Direct-sum multiplicativity `fHat (H₁ ⊕ H₂) = fHat H₁ * fHat H₂`. -/
theorem fHat_blockDiagMat {h₁ n₁ h₂ n₂ : ℕ} (H₁ : Matrix (Fin h₁) (Fin n₁) (ZMod 3))
    (H₂ : Matrix (Fin h₂) (Fin n₂) (ZMod 3)) :
    fHat (blockDiagMat H₁ H₂) = fHat H₁ * fHat H₂ := by
  classical
  let e : Finset (Fin n₁) × Finset (Fin n₂) ≃ Finset (Fin (n₁ + n₂)) :=
    { toFun p := p.1.image (Fin.castAdd n₂) ∪ p.2.image (Fin.natAdd n₁)
      invFun K := (Finset.univ.filter (fun i => Fin.castAdd n₂ i ∈ K),
                   Finset.univ.filter (fun j => Fin.natAdd n₁ j ∈ K))
      left_inv p := by
        ext x
        · simp [Ne.symm (castAdd_ne_natAdd_fin _ _)]
        · simp [castAdd_ne_natAdd_fin]
      right_inv K := by
        ext x
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · simp [Ne.symm (castAdd_ne_natAdd_fin _ _)]
        · simp [castAdd_ne_natAdd_fin] }
  have hdisj : ∀ p : Finset (Fin n₁) × Finset (Fin n₂),
      Disjoint (p.1.image (Fin.castAdd n₂)) (p.2.image (Fin.natAdd n₁)) := by
    intro p
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    exact castAdd_ne_natAdd_fin i j hj.symm
  have hker : ∀ p : Finset (Fin n₁) × Finset (Fin n₂),
      inBinKer (blockDiagMat H₁ H₂) (e p) ↔ inBinKer H₁ p.1 ∧ inBinKer H₂ p.2 := by
    intro p
    constructor
    · intro h
      refine ⟨fun r₁ => ?_, fun r₂ => ?_⟩
      · have := h (Fin.castAdd h₂ r₁)
        simpa [e, Finset.sum_union (hdisj p), Finset.sum_image, blockDiagMat] using this
      · have := h (Fin.natAdd h₁ r₂)
        simpa [e, Finset.sum_union (hdisj p), Finset.sum_image, blockDiagMat] using this
    · rintro ⟨h1, h2⟩ r
      refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
      · simpa [e, Finset.sum_union (hdisj p), Finset.sum_image, blockDiagMat] using h1 r₁
      · simpa [e, Finset.sum_union (hdisj p), Finset.sum_image, blockDiagMat] using h2 r₂
  unfold fHat
  rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [Finset.sum_filter (s := Finset.univ (α := Finset (Fin n₁))),
      Finset.sum_filter (s := Finset.univ (α := Finset (Fin n₂))), Finset.sum_mul]
  refine Finset.sum_congr rfl fun K₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K₂ _ => ?_
  simp only [hker]
  have hcard : (e (K₁, K₂)).card = K₁.card + K₂.card := by
    change (K₁.image (Fin.castAdd n₂) ∪ K₂.image (Fin.natAdd n₁)).card = K₁.card + K₂.card
    rw [Finset.card_union_of_disjoint (hdisj (K₁, K₂)),
      Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
      Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)]
  have hle1 : K₁.card ≤ n₁ := by simpa using K₁.card_le_univ
  have hle2 : K₂.card ≤ n₂ := by simpa using K₂.card_le_univ
  by_cases h1 : inBinKer H₁ K₁ <;> by_cases h2 : inBinKer H₂ K₂ <;> simp [h1, h2, hcard]
  rw [← pow_add]; congr 1; omega

/-- Concrete `2 × 4` distinct-nonzero 2-core sharpness matrix `H₂`. -/
def H2sharp : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  ![![1, 1, 1, 2],
    ![0, 1, 2, 0]]

/-- Concrete `3 × 6` distinct-nonzero 2-core sharpness matrix `H₃*`. -/
def H3sharp : Matrix (Fin 3) (Fin 6) (ZMod 3) :=
  ![![1, 2, 1, 0, 0, 1],
    ![2, 0, 0, 0, 2, 1],
    ![0, 1, 0, 1, 0, 2]]

/-- Concrete `1 × 2` Olson multiset sharpness matrix `[(1), (1)]`. -/
def H1olson : Matrix (Fin 1) (Fin 2) (ZMod 3) := ![![1, 1]]

private def IsSharp2Core {h : ℕ} (H : Matrix (Fin h) (Fin (2 * h)) (ZMod 3)) : Prop :=
  H.rank = h ∧
  (∀ j, H.col j ≠ 0) ∧
  Function.Injective H.col ∧
  (∀ j, ∃ K : Finset (Fin (2 * h)), inBinKer H K ∧ j ∈ K) ∧
  fHat H = 1

private theorem H2sharp_isSharp2Core : IsSharp2Core H2sharp := by
  refine ⟨(rank_eq_height_iff_vecMul_inj _).mpr (by decide), ?_, ?_, ?_, by decide⟩
  · intro j; revert j; decide
  · intro j₁ j₂ h; revert j₁ j₂ h; decide
  · intro j; fin_cases j
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 2}, by decide, by decide⟩
    · exact ⟨{0, 3}, by decide, by decide⟩

private theorem H3sharp_isSharp2Core : IsSharp2Core H3sharp := by
  refine ⟨(rank_eq_height_iff_vecMul_inj _).mpr (by decide), ?_, ?_, ?_, by decide⟩
  · intro j; revert j; decide
  · intro j₁ j₂ h; revert j₁ j₂ h; decide
  · intro j; fin_cases j
    · exact ⟨{0, 2, 3, 5}, by decide, by decide⟩
    · exact ⟨{1, 4, 5}, by decide, by decide⟩
    · exact ⟨{0, 2, 3, 5}, by decide, by decide⟩
    · exact ⟨{0, 2, 3, 5}, by decide, by decide⟩
    · exact ⟨{1, 4, 5}, by decide, by decide⟩
    · exact ⟨{0, 2, 3, 5}, by decide, by decide⟩

private theorem fHat_submatrix_finCongr {h n₁ n₂ : ℕ} (H : Matrix (Fin h) (Fin n₁) (ZMod 3))
    (heq : n₁ = n₂) : fHat (H.submatrix id (finCongr heq.symm)) = fHat H := by
  subst heq; rfl

private theorem isSharp2Core_directSum {h₁ h₂ : ℕ}
    {H₁ : Matrix (Fin h₁) (Fin (2 * h₁)) (ZMod 3)}
    {H₂ : Matrix (Fin h₂) (Fin (2 * h₂)) (ZMod 3)}
    (s₁ : IsSharp2Core H₁) (s₂ : IsSharp2Core H₂) :
    ∃ H : Matrix (Fin (h₁ + h₂)) (Fin (2 * (h₁ + h₂))) (ZMod 3), IsSharp2Core H := by
  have heq : 2 * h₁ + 2 * h₂ = 2 * (h₁ + h₂) := by omega
  let B := blockDiagMat H₁ H₂
  let H : Matrix (Fin (h₁ + h₂)) (Fin (2 * (h₁ + h₂))) (ZMod 3) := B.submatrix id (finCongr heq.symm)
  have hB : B.rank = h₁ + h₂ := by
    rw [rank_eq_height_iff_vecMul_inj]
    intro u hu
    have h1 := (rank_eq_height_iff_vecMul_inj H₁).mp s₁.1 (fun r₁ => u (Fin.castAdd h₂ r₁)) (by
      funext c₁; simpa [B, blockDiagMat, Matrix.vecMul, dotProduct, Fin.sum_univ_add] using
        congrFun hu (Fin.castAdd (2 * h₂) c₁))
    have h2 := (rank_eq_height_iff_vecMul_inj H₂).mp s₂.1 (fun r₂ => u (Fin.natAdd h₁ r₂)) (by
      funext c₂; simpa [B, blockDiagMat, Matrix.vecMul, dotProduct, Fin.sum_univ_add] using
        congrFun hu (Fin.natAdd (2 * h₁) c₂))
    funext r
    exact Fin.addCases (fun r₁ => congrFun h1 r₁) (fun r₂ => congrFun h2 r₂) r
  have hcol_ne : ∀ c, B.col c ≠ 0 := by
    intro c
    refine Fin.addCases (fun c₁ hc => s₁.2.1 c₁ ?_) (fun c₂ hc => s₂.2.1 c₂ ?_) c
    · funext r₁; simpa [B, blockDiagMat, Matrix.col] using congrFun hc (Fin.castAdd h₂ r₁)
    · funext r₂; simpa [B, blockDiagMat, Matrix.col] using congrFun hc (Fin.natAdd h₁ r₂)
  have hcol_inj : Function.Injective B.col := by
    intro c₁ c₂
    refine Fin.addCases (motive := fun c₁ => B.col c₁ = B.col c₂ → c₁ = c₂)
      (fun i₁ => Fin.addCases (motive := fun c₂ => B.col (Fin.castAdd _ i₁) = B.col c₂ → Fin.castAdd _ i₁ = c₂)
        (fun i₂ hc => congrArg (Fin.castAdd _) (s₁.2.2.1 (funext fun r₁ => by
          simpa [B, blockDiagMat] using congrFun hc (Fin.castAdd h₂ r₁))))
        (fun j₂ hc => absurd (funext fun r₁ => by
          simpa [B, blockDiagMat] using congrFun hc (Fin.castAdd h₂ r₁)) (s₁.2.1 i₁)) c₂)
      (fun j₁ => Fin.addCases (motive := fun c₂ => B.col (Fin.natAdd _ j₁) = B.col c₂ → Fin.natAdd _ j₁ = c₂)
        (fun i₂ hc => absurd (funext fun r₂ => by
          simpa [B, blockDiagMat] using congrFun hc (Fin.natAdd h₁ r₂)) (s₂.2.1 j₁))
        (fun j₂ hc => congrArg (Fin.natAdd _) (s₂.2.2.1 (funext fun r₂ => by
          simpa [B, blockDiagMat] using congrFun hc (Fin.natAdd h₁ r₂)))) c₂) c₁
  have h2c : ∀ c, ∃ K : Finset (Fin (2 * h₁ + 2 * h₂)), inBinKer B K ∧ c ∈ K := by
    intro c
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · obtain ⟨K, hK, hi⟩ := s₁.2.2.2.1 i
      refine ⟨K.image (Fin.castAdd _), fun r => ?_, Finset.mem_image_of_mem _ hi⟩
      refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
      · simpa [B, blockDiagMat, Finset.sum_image] using hK r₁
      · simp [B, blockDiagMat, Finset.sum_image]
    · obtain ⟨K, hK, hj⟩ := s₂.2.2.2.1 j
      refine ⟨K.image (Fin.natAdd _), fun r => ?_, Finset.mem_image_of_mem _ hj⟩
      refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
      · simp [B, blockDiagMat, Finset.sum_image]
      · simpa [B, blockDiagMat, Finset.sum_image] using hK r₂
  refine ⟨H, ?_, fun j => hcol_ne _, fun j₁ j₂ h => (finCongr heq.symm).injective (hcol_inj h), ?_, ?_⟩
  · rw [show H = B.submatrix id (finCongr heq.symm) from rfl, rank_submatrix_cols_equiv]; exact hB
  · intro j
    obtain ⟨K, hK, hj⟩ := h2c (finCongr heq.symm j)
    refine ⟨K.image (finCongr heq), fun r => ?_, by simpa using Finset.mem_image_of_mem (finCongr heq) hj⟩
    rw [Finset.sum_image (fun _ _ _ _ h => (finCongr heq).injective h)]
    simpa [H] using hK r
  · rw [show fHat H = fHat B from fHat_submatrix_finCongr B heq,
      fHat_blockDiagMat, s₁.2.2.2.2, s₂.2.2.2.2, one_mul]

/-- **Sharpness for all `h ≥ 2`:** via `H₂^{⊕a} ⊕ (H₃*)^{⊕b}` (`2a + 3b = h`), there exists a
    rank-`h` matrix `H ∈ 𝔽₃^{h × 2h}` with pairwise distinct nonzero columns, zero inert columns
    (2-core), and `c_H(univ) = 0`. -/
theorem exists_sharp_2core_ge_two (h : ℕ) (hh : 2 ≤ h) :
    ∃ H : Matrix (Fin h) (Fin (2 * h)) (ZMod 3),
      H.rank = h ∧ (∀ j, H.col j ≠ 0) ∧ Function.Injective H.col ∧
      (∀ j, ∃ K : Finset (Fin (2 * h)), inBinKer H K ∧ j ∈ K) ∧
      cH H Finset.univ = 0 := by
  suffices hs : ∃ H : Matrix (Fin h) (Fin (2 * h)) (ZMod 3), IsSharp2Core H by
    obtain ⟨H, h1, h2, h3, h4, hf⟩ := hs
    have hev : (-1 : ℤ) ^ (2 * h) = 1 := by rw [pow_mul]; norm_num
    rw [fHat_eq_add_cH, hev] at hf
    exact ⟨H, h1, h2, h3, h4, by omega⟩
  induction h using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => exact ⟨H2sharp, H2sharp_isSharp2Core⟩
    | 3 => exact ⟨H3sharp, H3sharp_isSharp2Core⟩
    | k + 4 =>
      obtain ⟨H, hH⟩ := ih (k + 2) (by omega) (by omega)
      obtain ⟨H', hH'⟩ := isSharp2Core_directSum hH H2sharp_isSharp2Core
      exact ⟨H', hH'⟩

/-- Olson multiset sharpness for every `h ≥ 1` (`H = H1olson^{⊕h}`, allowing duplicate columns). -/
theorem exists_sharp_olson (h : ℕ) (hh : 1 ≤ h) :
    ∃ H : Matrix (Fin h) (Fin (2 * h)) (ZMod 3), H.rank = h ∧ cH H Finset.univ = 0 := by
  suffices ∃ H : Matrix (Fin h) (Fin (2 * h)) (ZMod 3), H.rank = h ∧ fHat H = 1 by
    obtain ⟨H, hrk, hf⟩ := this
    rw [fHat_eq_add_cH, show (-1 : ℤ) ^ (2 * h) = 1 by rw [pow_mul]; norm_num] at hf
    exact ⟨H, hrk, by omega⟩
  induction h with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨H1olson, (rank_eq_height_iff_vecMul_inj _).mpr (by decide), by decide⟩
    | succ m =>
      obtain ⟨H, hrk, hf⟩ := ih (by omega)
      let B := blockDiagMat H H1olson
      have heq : 2 * (m + 1) + 2 * 1 = 2 * (m + 2) := by omega
      refine ⟨B.submatrix id (finCongr heq.symm), ?_, ?_⟩
      · rw [rank_submatrix_cols_equiv, rank_eq_height_iff_vecMul_inj]
        intro u hu
        have h1 := (rank_eq_height_iff_vecMul_inj H).mp hrk (fun r => u (Fin.castAdd 1 r)) (by
          funext c; simpa [B, blockDiagMat, Matrix.vecMul, dotProduct, Fin.sum_univ_add] using
            congrFun hu (Fin.castAdd 2 c))
        have h2 : u (Fin.natAdd (m + 1) 0) = 0 := by
          simpa [B, blockDiagMat, H1olson, Matrix.vecMul, dotProduct, Fin.sum_univ_add] using
            congrFun hu (Fin.natAdd (2 * (m + 1)) 0)
        funext r
        exact Fin.addCases (fun r₁ => congrFun h1 r₁) (fun r₂ => by fin_cases r₂; exact h2) r
      · rw [show fHat (B.submatrix id (finCongr heq.symm)) = fHat B from fHat_submatrix_finCongr B heq,
          fHat_blockDiagMat, hf, one_mul]
        decide

/-- At `h = 1`, no `1 × 2` matrix with distinct nonzero columns achieves `c_H(univ) = 0`;
    in particular `[(1), (2)]` gives `c_H = 1`. -/
theorem h1_distinct_nonzero_cH_eq_one (H : Matrix (Fin 1) (Fin 2) (ZMod 3))
    (hnz : ∀ j, H.col j ≠ 0) (hinj : Function.Injective H.col) :
    cH H Finset.univ = 1 := by
  have h0 : H 0 0 ≠ 0 := fun h => hnz 0 (funext fun r => by fin_cases r; exact h)
  have h1 : H 0 1 ≠ 0 := fun h => hnz 1 (funext fun r => by fin_cases r; exact h)
  have hne : H 0 0 ≠ H 0 1 := fun h => by
    have := hinj (funext fun r => by fin_cases r; exact h)
    exact absurd this (by decide)
  rcases zmod3_cases (H 0 0) with ha | ha | ha <;>
    rcases zmod3_cases (H 0 1) with hb | hb | hb
  · exact absurd ha h0
  · exact absurd ha h0
  · exact absurd ha h0
  · exact absurd hb h1
  · exact absurd (ha.trans hb.symm) hne
  · have : H = ![![1, 2]] := by ext r c; fin_cases r; fin_cases c <;> simp [ha, hb]
    rw [this]; decide
  · exact absurd hb h1
  · have : H = ![![2, 1]] := by ext r c; fin_cases r; fin_cases c <;> simp [ha, hb]
    rw [this]; decide
  · exact absurd (ha.trans hb.symm) hne

/-! ### 2. Part (b): DVR `R = ℤ[ω]_{(π)}`, disjoint `(M, a)`-buckets, and `R_single ≥ LB(t, s, h)` -/

/-- Raw fraction `num / den` in `R = ℤ[ω]_{(π)}` with `3 ∤ den.norm`. -/
structure EisLocRaw where
  num : Eis
  den : Eis
  den_ndvd : ¬ (3 ∣ den.norm)

private theorem eis_den_ne_zero (x : EisLocRaw) : x.den ≠ 0 := fun h =>
  x.den_ndvd (by rw [h]; exact dvd_zero 3)

private theorem eis_den_mul_ndvd (x y : EisLocRaw) : ¬ (3 ∣ (x.den * y.den).norm) := by
  rw [Eis.norm_mul]
  intro hd
  rcases (Int.prime_three.dvd_mul).mp hd with h | h
  · exact x.den_ndvd h
  · exact y.den_ndvd h

private def eisLocSetoid : Setoid EisLocRaw where
  r x y := x.num * y.den = y.num * x.den
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {x y z} hxy hyz => by
        apply mul_right_cancel₀ (eis_den_ne_zero y)
        linear_combination z.den * hxy + x.den * hyz }

/-- Lightweight localization `EisLoc ≅ ℤ[ω]_{(π)}` (fractions of `Eis` with denominator norm
    coprime to `3`). -/
def EisLoc : Type := Quotient eisLocSetoid

namespace EisLoc

def mk (num den : Eis) (h : ¬ (3 ∣ den.norm)) : EisLoc := Quotient.mk'' ⟨num, den, h⟩

instance : Zero EisLoc := ⟨mk 0 1 (by decide)⟩
instance : One EisLoc := ⟨mk 1 1 (by decide)⟩
instance : NatCast EisLoc := ⟨fun n => mk n 1 (by decide)⟩
instance : IntCast EisLoc := ⟨fun n => mk n 1 (by decide)⟩

instance : Neg EisLoc := ⟨Quotient.lift (fun x => mk (-x.num) x.den x.den_ndvd) fun x y h =>
  Quotient.sound (by
    have h' : x.num * y.den = y.num * x.den := h
    change (-x.num) * y.den = (-y.num) * x.den
    linear_combination -h')⟩

instance : Add EisLoc := ⟨Quotient.lift₂
  (fun x y => mk (x.num * y.den + y.num * x.den) (x.den * y.den) (eis_den_mul_ndvd x y))
  fun x₁ y₁ x₂ y₂ hx hy => Quotient.sound (by
    have hx' : x₁.num * x₂.den = x₂.num * x₁.den := hx
    have hy' : y₁.num * y₂.den = y₂.num * y₁.den := hy
    change (x₁.num * y₁.den + y₁.num * x₁.den) * (x₂.den * y₂.den) =
      (x₂.num * y₂.den + y₂.num * x₂.den) * (x₁.den * y₁.den)
    linear_combination y₁.den * y₂.den * hx' + x₁.den * x₂.den * hy')⟩

instance : Sub EisLoc := ⟨fun x y => x + (-y)⟩

instance : Mul EisLoc := ⟨Quotient.lift₂
  (fun x y => mk (x.num * y.num) (x.den * y.den) (eis_den_mul_ndvd x y))
  fun x₁ y₁ x₂ y₂ hx hy => Quotient.sound (by
    have hx' : x₁.num * x₂.den = x₂.num * x₁.den := hx
    have hy' : y₁.num * y₂.den = y₂.num * y₁.den := hy
    change (x₁.num * y₁.num) * (x₂.den * y₂.den) = (x₂.num * y₂.num) * (x₁.den * y₁.den)
    linear_combination y₁.num * y₂.den * hx' + x₂.num * x₁.den * hy')⟩

instance : CommRing EisLoc where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; ring)
  zero_add a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  add_zero a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  add_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (by change _ = _; ring)
  neg_add_cancel a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; ring)
  one_mul a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  mul_one a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; ring)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; ring)
  zero_mul a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  mul_zero a := Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; ring)
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (by change _ = _; ring)
  natCast_zero := rfl
  natCast_succ n := Quotient.sound (by change ((n + 1 : ℕ) : Eis) * 1 = ((n : Eis) * 1 + 1 * 1) * 1; simp)
  intCast_ofNat n := rfl
  intCast_negSucc n := Quotient.sound (by
    change (Int.negSucc n : Eis) * 1 = (-(↑(n + 1) : Eis)) * 1; simp)

/-- Canonical inclusion `ℤ[ω] →+* ℤ[ω]_{(π)}`. -/
def ofEis : Eis →+* EisLoc where
  toFun x := mk x 1 (by decide)
  map_one' := rfl
  map_mul' x y := Quotient.sound (by change (x * y) * 1 = (x * y) * 1; rfl)
  map_zero' := rfl
  map_add' x y := Quotient.sound (by change (x + y) * 1 = (x * 1 + y * 1) * 1; ring)

/-- Residue-field homomorphism `φ : ℤ[ω]_{(π)} →+* 𝔽₃` satisfying `φ(ω) = 1`. -/
def toZMod3 : EisLoc →+* ZMod 3 where
  toFun := Quotient.lift (fun x => Eis.toZMod3 x.num * (Eis.toZMod3 x.den)⁻¹) fun x y h => by
    have hx : Eis.toZMod3 x.den ≠ 0 := mt (Eis.toZMod3_eq_zero_iff_three_dvd_norm _).mp x.den_ndvd
    have hy : Eis.toZMod3 y.den ≠ 0 := mt (Eis.toZMod3_eq_zero_iff_three_dvd_norm _).mp y.den_ndvd
    have hm := congrArg Eis.toZMod3 h
    simp only [map_mul] at hm
    field_simp [hx, hy]
    linear_combination hm
  map_one' := by change Eis.toZMod3 1 * (Eis.toZMod3 1)⁻¹ = 1; simp
  map_mul' a b := Quotient.inductionOn₂ a b fun x y => by
    change Eis.toZMod3 (x.num * y.num) * (Eis.toZMod3 (x.den * y.den))⁻¹ = _
    simp; ring
  map_zero' := by change Eis.toZMod3 0 * (Eis.toZMod3 1)⁻¹ = 0; simp
  map_add' a b := Quotient.inductionOn₂ a b fun x y => by
    change Eis.toZMod3 (x.num * y.den + y.num * x.den) * (Eis.toZMod3 (x.den * y.den))⁻¹ =
      Eis.toZMod3 x.num * (Eis.toZMod3 x.den)⁻¹ + Eis.toZMod3 y.num * (Eis.toZMod3 y.den)⁻¹
    have hx : Eis.toZMod3 x.den ≠ 0 := mt (Eis.toZMod3_eq_zero_iff_three_dvd_norm _).mp x.den_ndvd
    have hy : Eis.toZMod3 y.den ≠ 0 := mt (Eis.toZMod3_eq_zero_iff_three_dvd_norm _).mp y.den_ndvd
    simp only [map_add, map_mul, mul_inv]
    field_simp [hx, hy]

@[simp] theorem toZMod3_ofEis (x : Eis) : toZMod3 (ofEis x) = Eis.toZMod3 x := by
  change Eis.toZMod3 x * (Eis.toZMod3 1)⁻¹ = Eis.toZMod3 x; simp

/-- Canonical embedding `ℤ[ω]_{(π)} ↪ ℂ`. -/
noncomputable def toComplex : EisLoc →+* ℂ where
  toFun := Quotient.lift (fun x => Eis.toComplex x.num / Eis.toComplex x.den) fun x y h => by
    have hx : Eis.toComplex x.den ≠ 0 := fun h0 =>
      eis_den_ne_zero x (Eis.toComplex_inj (h0.trans (map_zero _).symm))
    have hy : Eis.toComplex y.den ≠ 0 := fun h0 =>
      eis_den_ne_zero y (Eis.toComplex_inj (h0.trans (map_zero _).symm))
    have hm := congrArg Eis.toComplex h
    simp only [map_mul] at hm
    field_simp [hx, hy]
    linear_combination hm
  map_one' := by change Eis.toComplex 1 / Eis.toComplex 1 = 1; simp
  map_mul' a b := Quotient.inductionOn₂ a b fun x y => by
    change Eis.toComplex (x.num * y.num) / Eis.toComplex (x.den * y.den) = _
    simp; ring
  map_zero' := by change Eis.toComplex 0 / Eis.toComplex 1 = 0; simp
  map_add' a b := Quotient.inductionOn₂ a b fun x y => by
    change Eis.toComplex (x.num * y.den + y.num * x.den) / Eis.toComplex (x.den * y.den) =
      Eis.toComplex x.num / Eis.toComplex x.den + Eis.toComplex y.num / Eis.toComplex y.den
    have hx : Eis.toComplex x.den ≠ 0 := fun h0 =>
      eis_den_ne_zero x (Eis.toComplex_inj (h0.trans (map_zero _).symm))
    have hy : Eis.toComplex y.den ≠ 0 := fun h0 =>
      eis_den_ne_zero y (Eis.toComplex_inj (h0.trans (map_zero _).symm))
    simp only [map_add, map_mul]
    field_simp [hx, hy]

@[simp] theorem toComplex_ofEis (x : Eis) : toComplex (ofEis x) = Eis.toComplex x := by
  change Eis.toComplex x / Eis.toComplex 1 = Eis.toComplex x; simp

theorem toComplex_inj : Function.Injective toComplex := by
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun x y h => Quotient.sound ?_) hab
  have hx : Eis.toComplex x.den ≠ 0 := fun h0 =>
    eis_den_ne_zero x (Eis.toComplex_inj (h0.trans (map_zero _).symm))
  have hy : Eis.toComplex y.den ≠ 0 := fun h0 =>
    eis_den_ne_zero y (Eis.toComplex_inj (h0.trans (map_zero _).symm))
  apply Eis.toComplex_inj
  simp only [map_mul]
  change Eis.toComplex x.num / Eis.toComplex x.den = Eis.toComplex y.num / Eis.toComplex y.den at h
  field_simp [hx, hy] at h
  linear_combination h

end EisLoc

/-- Projective dictionary word `d ∈ D_{3t+s}` emitted by the Poisson outer layer at `(u, a)`. -/
def poissonAtom {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (u : Fin h → ZMod 3) (a : Fin t → ZMod 3) : Fin (3 * t + s) → DictAtom :=
  fun p =>
    match (coordEquiv t s).symm p with
    | Sum.inl (i, b) =>
      if b = 2 then DictAtom.P (a i + ∑ r : Fin h, u r * H r (Fin.castAdd s i))
      else DictAtom.P (a i)
    | Sum.inr j => DictAtom.P (∑ r : Fin h, u r * H r (Fin.natAdd t j))

/-- Projective dictionary word `d ∈ D_{3t+s}` emitted by the correction layer at `(M, a, c)`. -/
def corrAtom {t s : ℕ} (M : Finset (Fin (t + s)))
    (a : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3)
    (c : { p : Fin (t + s) // p ∉ M } → ZMod 3) : Fin (3 * t + s) → DictAtom :=
  fun p =>
    match (coordEquiv t s).symm p with
    | Sum.inl (i, b) =>
      if hi : Fin.castAdd s i ∈ M then DictAtom.B
      else if b = 2 then DictAtom.P (a ⟨i, hi⟩ + c ⟨Fin.castAdd s i, hi⟩)
      else DictAtom.P (a ⟨i, hi⟩)
    | Sum.inr j =>
      if hj : Fin.natAdd t j ∈ M then DictAtom.B
      else DictAtom.P (c ⟨Fin.natAdd t j, hj⟩)

private theorem poissonAtom_ne_corrAtom {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (u : Fin h → ZMod 3) (a : Fin t → ZMod 3)
    {M : Finset (Fin (t + s))} (hM : M.Nonempty)
    (a' : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3)
    (c' : { p : Fin (t + s) // p ∉ M } → ZMod 3) :
    poissonAtom H u a ≠ corrAtom M a' c' := by
  intro heq
  obtain ⟨p, hp⟩ := hM
  refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) p hp
  · have h := congrFun heq (coordEquiv t s (Sum.inl (i, 0)))
    simp [poissonAtom, corrAtom, hi] at h
  · have h := congrFun heq (coordEquiv t s (Sum.inr j))
    simp [poissonAtom, corrAtom, hj] at h

private theorem poissonAtom_inj {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (hrk : H.rank = h) : Function.Injective (fun p : (Fin h → ZMod 3) × (Fin t → ZMod 3) =>
      poissonAtom H p.1 p.2) := by
  rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ heq
  have ha : a₁ = a₂ := by
    funext i
    have h := congrFun heq (coordEquiv t s (Sum.inl (i, 0)))
    simp only [poissonAtom, Equiv.symm_apply_apply, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
      DictAtom.P.injEq] at h
    exact h
  subst ha
  have hu : u₁ = u₂ := by
    have hdiff := (rank_eq_height_iff_vecMul_inj H).mp hrk (u₁ - u₂) (by
      funext p
      simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply, sub_eq_zero]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · have h := congrFun heq (coordEquiv t s (Sum.inl (i, 2)))
        simp only [poissonAtom, Equiv.symm_apply_apply, ↓reduceIte, DictAtom.P.injEq,
          add_right_inj] at h
        exact h
      · have h := congrFun heq (coordEquiv t s (Sum.inr j))
        simp only [poissonAtom, Equiv.symm_apply_apply, DictAtom.P.injEq] at h
        exact h)
    exact sub_eq_zero.mp hdiff
  exact Prod.ext hu rfl

private theorem corrAtom_M_eq {t s : ℕ} {M₁ M₂ : Finset (Fin (t + s))}
    {a₁ : { i : Fin t // Fin.castAdd s i ∉ M₁ } → ZMod 3}
    {c₁ : { p : Fin (t + s) // p ∉ M₁ } → ZMod 3}
    {a₂ : { i : Fin t // Fin.castAdd s i ∉ M₂ } → ZMod 3}
    {c₂ : { p : Fin (t + s) // p ∉ M₂ } → ZMod 3}
    (heq : corrAtom M₁ a₁ c₁ = corrAtom M₂ a₂ c₂) : M₁ = M₂ := by
  ext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · have h := congrFun heq (coordEquiv t s (Sum.inl (i, 0)))
    simp only [corrAtom, Equiv.symm_apply_apply, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h
    by_cases h1 : Fin.castAdd s i ∈ M₁ <;> by_cases h2 : Fin.castAdd s i ∈ M₂ <;> simp_all
  · have h := congrFun heq (coordEquiv t s (Sum.inr j))
    simp only [corrAtom, Equiv.symm_apply_apply] at h
    by_cases h1 : Fin.natAdd t j ∈ M₁ <;> by_cases h2 : Fin.natAdd t j ∈ M₂ <;> simp_all

private theorem corrAtom_inj_same_M {t s : ℕ} (M : Finset (Fin (t + s)))
    {a₁ a₂ : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3}
    {c₁ c₂ : { p : Fin (t + s) // p ∉ M } → ZMod 3}
    (heq : corrAtom M a₁ c₁ = corrAtom M a₂ c₂) : a₁ = a₂ ∧ c₁ = c₂ := by
  have ha : a₁ = a₂ := by
    funext ⟨i, hi⟩
    have h := congrFun heq (coordEquiv t s (Sum.inl (i, 0)))
    simp [corrAtom, hi] at h
    exact h
  subst ha
  refine ⟨rfl, ?_⟩
  funext ⟨p, hp⟩
  refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) p hp
  · have h := congrFun heq (coordEquiv t s (Sum.inl (i, 2)))
    simp [corrAtom, hi] at h
    exact h
  · have h := congrFun heq (coordEquiv t s (Sum.inr j))
    simp [corrAtom, hj] at h
    exact h

/-- Triple weight `|M ∩ [t]|` of a subset `M ⊆ Fin (t + s)`. -/
def tripleWeight (t s : ℕ) (M : Finset (Fin (t + s))) : ℕ :=
  (Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∈ M)).card

/-- Non-factored `K`-adaptive `R`-affine weight assignment (`∑_c α K c = 1` for every nonempty
    `K ∈ binKer H`). Strictly generalizes factored `(λ, μ)` assignments. -/
def IsAffineWeight {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc) : Prop :=
  ∀ K : Finset (Fin (t + s)), K.Nonempty → inBinKer H K →
    ∑ c : ({ p : Fin (t + s) // p ∉ K } → ZMod 3), α K c = 1

/-- Induced `K`-adaptive non-factored weight from per-coordinate `(λ, μ)` affine weights. -/
def factoredWeight {t s : ℕ}
    (lam : Finset (Fin (t + s)) → Fin t → ZMod 3 → EisLoc)
    (mu : Finset (Fin (t + s)) → Fin s → ZMod 3 → EisLoc)
    (K : Finset (Fin (t + s))) (c : { p : Fin (t + s) // p ∉ K } → ZMod 3) : EisLoc :=
  (∏ i : { i : Fin t // Fin.castAdd s i ∉ K }, lam K i.1 (c ⟨Fin.castAdd s i.1, i.2⟩)) *
  (∏ j : { j : Fin s // Fin.natAdd t j ∉ K }, mu K j.1 (c ⟨Fin.natAdd t j.1, j.2⟩))

theorem factoredWeight_isAffine {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (lam : Finset (Fin (t + s)) → Fin t → ZMod 3 → EisLoc)
    (mu : Finset (Fin (t + s)) → Fin s → ZMod 3 → EisLoc)
    (hlam : ∀ K i, ∑ c : ZMod 3, lam K i c = 1)
    (hmu : ∀ K j, ∑ c : ZMod 3, mu K j c = 1) :
    IsAffineWeight H (factoredWeight lam mu) := by
  intro K _ _
  let eIdx : { i : Fin t // Fin.castAdd s i ∉ K } ⊕ { j : Fin s // Fin.natAdd t j ∉ K } ≃
      { p : Fin (t + s) // p ∉ K } :=
    { toFun
        | Sum.inl i => ⟨Fin.castAdd s i.1, i.2⟩
        | Sum.inr j => ⟨Fin.natAdd t j.1, j.2⟩
      invFun p := Fin.addCases (motive := fun x => x ∉ K → _)
        (fun i hi => Sum.inl ⟨i, hi⟩) (fun j hj => Sum.inr ⟨j, hj⟩) p.1 p.2
      left_inv x := by rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;> simp
      right_inv := fun ⟨x, hx⟩ => by induction x using Fin.addCases <;> simp }
  let eFun : ({ p : Fin (t + s) // p ∉ K } → ZMod 3) ≃
      ({ i : Fin t // Fin.castAdd s i ∉ K } → ZMod 3) ×
      ({ j : Fin s // Fin.natAdd t j ∉ K } → ZMod 3) :=
    (Equiv.arrowCongr eIdx (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← Equiv.sum_comp eFun.symm, Fintype.sum_prod_type]
  have h1 : ∀ (c₁ : { i : Fin t // Fin.castAdd s i ∉ K } → ZMod 3)
      (c₂ : { j : Fin s // Fin.natAdd t j ∉ K } → ZMod 3),
      factoredWeight lam mu K (eFun.symm (c₁, c₂)) =
      (∏ i : { i : Fin t // Fin.castAdd s i ∉ K }, lam K i.1 (c₁ i)) *
      (∏ j : { j : Fin s // Fin.natAdd t j ∉ K }, mu K j.1 (c₂ j)) := fun c₁ c₂ => by
    unfold factoredWeight
    congr 1
    · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by
        change lam K i ((Sum.elim c₁ c₂) (eIdx.symm ⟨Fin.castAdd s i, hi⟩)) = lam K i (c₁ ⟨i, hi⟩)
        simp [eIdx]
    · refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by
        change mu K j ((Sum.elim c₁ c₂) (eIdx.symm ⟨Fin.natAdd t j, hj⟩)) = mu K j (c₂ ⟨j, hj⟩)
        simp [eIdx]
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, ← Fintype.prod_sum, hlam, hmu,
    Finset.prod_const_one, mul_one]

/-- Formal collected Poisson-layer coefficient on projective atom `d ∈ D_{3t+s}`. -/
noncomputable def poissonCoeff {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (d : Fin (3 * t + s) → DictAtom) : ℂ :=
  ∑ u : Fin h → ZMod 3, ∑ a : Fin t → ZMod 3,
    if poissonAtom H u a = d then (1 / 3 : ℂ) ^ (t + h) else 0

/-- Clean localized bucket sum in `R = ℤ[ω]_{(π)}` for subset `M`. -/
def corrBucketSumLoc {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc)
    (M : Finset (Fin (t + s))) : EisLoc :=
  ∑ K ∈ M.powerset.filter (fun K => K.Nonempty ∧ inBinKer H K),
    (-1 : EisLoc) ^ (M.card - K.card) *
    ∑ cK : ({ p : Fin (t + s) // p ∉ K } → ZMod 3),
      α K cK * EisLoc.ofEis (Eis.omega ^ (∑ p : { p : Fin (t + s) // p ∉ K },
        if p.1 ∈ M then cK p else 0).val)

/-- Formal collected coefficient map on `D_{3t+s} = Fin (3*t+s) → DictAtom` produced by
    substituting `X_i = ∑_c α(Ψ₃(c) - ω^c Y_i)` and `A_j = ∑_c α(P(c) - ω^c B_j)` into `(P)`
    and expanding every `Ψ₃(c)` canonically. -/
noncomputable def collectedCoeff (t s : ℕ) {h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc)
    (d : Fin (3 * t + s) → DictAtom) : ℂ :=
  poissonCoeff H d -
    ∑ K ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter (fun K => K.Nonempty ∧ inBinKer H K),
      ∑ cK : ({ p : Fin (t + s) // p ∉ K } → ZMod 3),
        ∑ M : Finset (Fin (t + s)),
          if hKM : K ⊆ M then
            ∑ a : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3,
              if corrAtom M a (fun p => cK ⟨p.1, fun hK => p.2 (hKM hK)⟩) = d then
                EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
                  omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
                  (1 / 3 : ℂ) ^ (t - tripleWeight t s M)
              else 0
          else 0

/-- Soundness of `collectedCoeff`: summing `collectedCoeff t s H α d • dictVec d` over all
    `d ∈ D_{3t+s}` reproduces `norAPowVec (3 * t + s) = A^{⊗(3t+s)}` identically. -/
theorem collectedCoeff_sum_eq_norAPowVec {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc)
    (hα : IsAffineWeight H α) :
    ∑ d : Fin (3 * t + s) → DictAtom, collectedCoeff t s H α d • dictVec d =
      norAPowVec (3 * t + s) := by
  classical
  funext idx
  let d : Fin (3 * t + s) → ZMod 3 := digitsP 3 (3 * t + s) idx
  let dT : Fin t → Fin 3 → ZMod 3 := fun i b => d (coordEquiv t s (Sum.inl (i, b)))
  let dS : Fin s → ZMod 3 := fun j => d (coordEquiv t s (Sum.inr j))
  let X : Fin (t + s) → ℂ := Fin.addCases (fun i => norX (dT i 0) (dT i 1) (dT i 2)) (fun j => norA (dS j))
  let Y : Fin (t + s) → ℂ := Fin.addCases (fun i => norY (dT i 0) (dT i 1) (dT i 2)) (fun j => norB (dS j))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, collectedCoeff, sub_mul,
    Finset.sum_sub_distrib]
  -- Collapse the Poisson sum
  have hP : ∑ w : Fin (3 * t + s) → DictAtom, poissonCoeff H w * dictVec w idx =
      (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
        ∏ p : Fin (t + s), (X p + omega3 ^ (∑ r : Fin h, u r * H r p).val * Y p) := by
    simp only [poissonCoeff, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (3 * t + s) → DictAtom))]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdv : ∀ a : Fin t → ZMod 3, dictVec (poissonAtom H u a) idx =
        (∏ i : Fin t, norP (a i) (dT i 0) * norP (a i) (dT i 1) *
          norP (a i + ∑ r : Fin h, u r * H r (Fin.castAdd s i)) (dT i 2)) *
        (∏ j : Fin s, norP (∑ r : Fin h, u r * H r (Fin.natAdd t j)) (dS j)) := by
      intro a; unfold dictVec poissonAtom; rw [prod_coordEquiv]; simp [dict1, dT, dS, d]
    simp_rw [hdv, ← Finset.mul_sum, ← Finset.sum_mul, Fin.prod_univ_add]
    rw [← Fintype.prod_sum (fun i c => norP c (dT i 0) * norP c (dT i 1) *
      norP (c + ∑ r : Fin h, u r * H r (Fin.castAdd s i)) (dT i 2))]
    simp only [← Finset.prod_mul_distrib, pow_add]
    rw [show (1 / 3 : ℂ) ^ t * (1 / 3 : ℂ) ^ h *
        ((∏ x : Fin t, ∑ c : ZMod 3, norP c (dT x 0) * norP c (dT x 1) *
          norP (c + ∑ r : Fin h, u r * H r (Fin.castAdd s x)) (dT x 2)) *
         ∏ j : Fin s, norP (∑ r : Fin h, u r * H r (Fin.natAdd t j)) (dS j)) =
      (1 / 3 : ℂ) ^ h *
        (((1 / 3 : ℂ) ^ t * ∏ x : Fin t, ∑ c : ZMod 3, norP c (dT x 0) * norP c (dT x 1) *
          norP (c + ∑ r : Fin h, u r * H r (Fin.castAdd s x)) (dT x 2)) *
         ∏ j : Fin s, norP (∑ r : Fin h, u r * H r (Fin.natAdd t j)) (dS j)) by ring]
    rw [show (1 / 3 : ℂ) ^ t * ∏ x : Fin t, ∑ c : ZMod 3, norP c (dT x 0) * norP c (dT x 1) *
          norP (c + ∑ r : Fin h, u r * H r (Fin.castAdd s x)) (dT x 2) =
        ∏ x : Fin t, (X (Fin.castAdd s x) + omega3 ^ (∑ r : Fin h, u r * H r (Fin.castAdd s x)).val * Y (Fin.castAdd s x)) by
      have hpc : (1 / 3 : ℂ) ^ t = ∏ _x : Fin t, (1 / 3 : ℂ) := by simp
      rw [hpc, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        simpa [psi3, X, Y] using psi3_eq (∑ r : Fin h, u r * H r (Fin.castAdd s i)) (dT i 0) (dT i 1) (dT i 2)]
    simp [X, Y, norP]
  -- Collapse the correction sum
  have hC : ∑ w : Fin (3 * t + s) → DictAtom,
      (∑ K ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter (fun K => K.Nonempty ∧ inBinKer H K),
        ∑ cK : ({ p : Fin (t + s) // p ∉ K } → ZMod 3),
          ∑ M : Finset (Fin (t + s)),
            if hKM : K ⊆ M then
              ∑ a : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3,
                if corrAtom M a (fun p => cK ⟨p.1, fun hK => p.2 (hKM hK)⟩) = w then
                  EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
                    omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
                    (1 / 3 : ℂ) ^ (t - tripleWeight t s M)
                else 0
            else 0) * dictVec w idx =
      ∑ K ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter (fun K => K.Nonempty ∧ inBinKer H K),
        (∏ p ∈ Kᶜ, X p) * (∏ p ∈ K, Y p) := by
    simp only [Finset.sum_mul, dite_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [Finset.sum_comm]
    have hsum1 : ∑ cK : ({ p : Fin (t + s) // p ∉ K } → ZMod 3), EisLoc.toComplex (α K cK) = 1 := by
      have hm := (Finset.mem_filter.mp hK).2
      have := congrArg EisLoc.toComplex (hα K hm.1 hm.2)
      simpa using this
    conv_rhs => rw [← one_mul ((∏ p ∈ Kᶜ, X p) * (∏ p ∈ K, Y p)), ← hsum1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun cK _ => ?_
    rw [Finset.sum_comm]
    have hMsum : ∀ M : Finset (Fin (t + s)),
        ∑ w : Fin (3 * t + s) → DictAtom,
          (if hKM : K ⊆ M then
            ∑ a : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3,
              if corrAtom M a (fun p => cK ⟨p.1, fun hK' => p.2 (hKM hK')⟩) = w then
                EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
                  omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
                  (1 / 3 : ℂ) ^ (t - tripleWeight t s M) * dictVec w idx
              else 0
          else 0) =
        if hKM : K ⊆ M then
          EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
            omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
            ((∏ p : { p : Fin (t + s) // p ∉ M },
                (X p.1 + omega3 ^ (cK ⟨p.1, fun hK' => p.2 (hKM hK')⟩).val * Y p.1)) *
              (∏ p ∈ M, Y p))
        else 0 := by
      intro M
      by_cases hKM : K ⊆ M
      · simp only [hKM, ↓reduceDIte]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        rw [mul_assoc (EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
          omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val)]
        congr 1
        have hdv : ∀ a : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3,
            dictVec (corrAtom M a (fun p => cK ⟨p.1, fun hK' => p.2 (hKM hK')⟩)) idx =
              (∏ i : { i : Fin t // Fin.castAdd s i ∉ M },
                norP (a i) (dT i.1 0) * norP (a i) (dT i.1 1) *
                  norP (a i + cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩) (dT i.1 2)) *
              (∏ j : { j : Fin s // Fin.natAdd t j ∉ M },
                norP (cK ⟨Fin.natAdd t j.1, fun hK' => j.2 (hKM hK')⟩) (dS j.1)) *
              (∏ p ∈ M, Y p) := by
          intro a
          unfold dictVec corrAtom
          rw [prod_coordEquiv]
          simp only [Equiv.symm_apply_apply]
          have hTsplit : (∏ i : Fin t,
              dict1 (if hi : Fin.castAdd s i ∈ M then DictAtom.B else DictAtom.P (a ⟨i, hi⟩)) (dT i 0) *
              dict1 (if hi : Fin.castAdd s i ∈ M then DictAtom.B else DictAtom.P (a ⟨i, hi⟩)) (dT i 1) *
              dict1 (if hi : Fin.castAdd s i ∈ M then DictAtom.B
                else DictAtom.P (a ⟨i, hi⟩ + cK ⟨Fin.castAdd s i, fun hK' => hi (hKM hK')⟩)) (dT i 2)) =
              (∏ i : { i : Fin t // Fin.castAdd s i ∉ M },
                norP (a i) (dT i.1 0) * norP (a i) (dT i.1 1) *
                  norP (a i + cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩) (dT i.1 2)) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∈ M), Y (Fin.castAdd s i)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin t => Fin.castAdd s i ∈ M),
              mul_comm]
            congr 1
            · refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => by simpa using h)
                (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                (fun x hx => by have hi := (Finset.mem_filter.mp hx).2; simp [hi, dict1])
            · refine Finset.prod_congr rfl fun i hi => by
                have hmi := (Finset.mem_filter.mp hi).2
                simp [hmi, dict1, Y, norY]
          have hSsplit : (∏ j : Fin s,
              dict1 (if hj : Fin.natAdd t j ∈ M then DictAtom.B
                else DictAtom.P (cK ⟨Fin.natAdd t j, fun hK' => hj (hKM hK')⟩)) (dS j)) =
              (∏ j : { j : Fin s // Fin.natAdd t j ∉ M },
                norP (cK ⟨Fin.natAdd t j.1, fun hK' => j.2 (hKM hK')⟩) (dS j.1)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd t j ∈ M), Y (Fin.natAdd t j)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin s => Fin.natAdd t j ∈ M),
              mul_comm]
            congr 1
            · refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => by simpa using h)
                (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                (fun x hx => by have hj := (Finset.mem_filter.mp hx).2; simp [hj, dict1])
            · refine Finset.prod_congr rfl fun j hj => by
                have hmj := (Finset.mem_filter.mp hj).2
                simp [hmj, dict1, Y]
          have hYM : (∏ p ∈ M, Y p) =
              (∏ i ∈ Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∈ M), Y (Fin.castAdd s i)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd t j ∈ M), Y (Fin.natAdd t j)) := by
            trans ∏ p : Fin (t + s), if p ∈ M then Y p else 1
            · rw [← Finset.prod_filter]; congr 1; ext; simp
            · rw [Fin.prod_univ_add]; simp [Finset.prod_filter]
          simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
            dT, dS, d]
          rw [hTsplit, hSsplit, hYM]; ring
        rw [Finset.sum_congr rfl fun a _ => hdv a, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [← Fintype.prod_sum (fun (i : { i : Fin t // Fin.castAdd s i ∉ M }) (c : ZMod 3) =>
          norP c (dT i.1 0) * norP c (dT i.1 1) *
            norP (c + cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩) (dT i.1 2))]
        have hcardc : Fintype.card { i : Fin t // Fin.castAdd s i ∉ M } = t - tripleWeight t s M := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, tripleWeight, ← Fintype.card_subtype]
        have hTpsi : (1 / 3 : ℂ) ^ (t - tripleWeight t s M) *
            ∏ i : { i : Fin t // Fin.castAdd s i ∉ M },
              ∑ x : ZMod 3, norP x (dT i.1 0) * norP x (dT i.1 1) *
                norP (x + cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩) (dT i.1 2) =
            ∏ i : { i : Fin t // Fin.castAdd s i ∉ M },
              (X (Fin.castAdd s i.1) + omega3 ^ (cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩).val *
                Y (Fin.castAdd s i.1)) := by
          rw [← hcardc, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by
            simpa [psi3, X, Y] using psi3_eq (cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩)
              (dT i.1 0) (dT i.1 1) (dT i.1 2)
        have hMc : (∏ p : { p : Fin (t + s) // p ∉ M },
              (X p.1 + omega3 ^ (cK ⟨p.1, fun hK' => p.2 (hKM hK')⟩).val * Y p.1)) =
            (∏ i : { i : Fin t // Fin.castAdd s i ∉ M },
              (X (Fin.castAdd s i.1) + omega3 ^ (cK ⟨Fin.castAdd s i.1, fun hK' => i.2 (hKM hK')⟩).val *
                Y (Fin.castAdd s i.1))) *
            (∏ j : { j : Fin s // Fin.natAdd t j ∉ M },
              norP (cK ⟨Fin.natAdd t j.1, fun hK' => j.2 (hKM hK')⟩) (dS j.1)) := by
          let eM : { i : Fin t // Fin.castAdd s i ∉ M } ⊕ { j : Fin s // Fin.natAdd t j ∉ M } ≃
              { p : Fin (t + s) // p ∉ M } :=
            { toFun := Sum.elim (fun i => ⟨Fin.castAdd s i.1, i.2⟩) (fun j => ⟨Fin.natAdd t j.1, j.2⟩)
              invFun := fun p => Fin.addCases (motive := fun x => x ∉ M → _)
                (fun i hi => Sum.inl ⟨i, hi⟩) (fun j hj => Sum.inr ⟨j, hj⟩) p.1 p.2
              left_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp
              right_inv := fun ⟨x, hx⟩ => by induction x using Fin.addCases <;> simp }
          rw [← Equiv.prod_comp eM, Fintype.prod_sum_type]
          simp [eM, X, Y, norP]
        rw [← mul_assoc, ← mul_assoc, hTpsi, hMc]
      · simp [hKM]
    rw [Finset.sum_congr rfl fun M _ => hMsum M]
    have hfilt : (∑ M : Finset (Fin (t + s)),
        if hKM : K ⊆ M then
          EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
            omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
            ((∏ p : { p : Fin (t + s) // p ∉ M },
                (X p.1 + omega3 ^ (cK ⟨p.1, fun hK' => p.2 (hKM hK')⟩).val * Y p.1)) *
              (∏ p ∈ M, Y p))
        else 0) =
      EisLoc.toComplex (α K cK) * ∑ M : Finset (Fin (t + s)),
        if hKM : K ⊆ M then
          (-1 : ℂ) ^ (M.card - K.card) *
            omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
            ((∏ p : { p : Fin (t + s) // p ∉ M },
                (X p.1 + omega3 ^ (cK ⟨p.1, fun hK' => p.2 (hKM hK')⟩).val * Y p.1)) *
              (∏ p ∈ M, Y p))
        else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by split_ifs <;> ring
    rw [hfilt]
    congr 1
    rw [← Finset.sum_filter_of_ne (p := fun M => K ⊆ M) (fun M _ hne => by by_contra h; exact hne (dif_neg h))]
    -- Binomial expansion `∏_{Kᶜ} X = ∏_{Kᶜ} ((X + ω^{c} Y) - ω^{c} Y)`
    have hexp : (∏ p : { p : Fin (t + s) // p ∉ K }, X p.1) =
        ∑ J : Finset { p : Fin (t + s) // p ∉ K },
          (∏ p ∈ J, (-(omega3 ^ (cK p).val * Y p.1))) *
          (∏ p ∈ Finset.univ \ J, (X p.1 + omega3 ^ (cK p).val * Y p.1)) := by
      rw [← Finset.powerset_univ, ← Finset.prod_add]
      refine Finset.prod_congr rfl fun p _ => by ring
    have hKc : (∏ p ∈ Kᶜ, X p) = ∏ p : { p : Fin (t + s) // p ∉ K }, X p.1 := by
      rw [← Finset.prod_subtype Kᶜ (by simp)]
    rw [hKc, hexp, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun J _ => K ∪ J.image Subtype.val) ?_ ?_ ?_ ?_
    · intro J _; simp [Finset.subset_union_left]
    · intro J₁ _ J₂ _ heq
      have hd₁ : Disjoint K (J₁.image Subtype.val) :=
        Finset.disjoint_left.mpr fun x hxK hxJ => by
          obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hxJ; exact hy hxK
      have hd₂ : Disjoint K (J₂.image Subtype.val) :=
        Finset.disjoint_left.mpr fun x hxK hxJ => by
          obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hxJ; exact hy hxK
      have hi := Finset.union_sdiff_cancel_left hd₁ |>.symm.trans
        (congrArg (· \ K) heq |>.trans (Finset.union_sdiff_cancel_left hd₂))
      exact Finset.image_injective Subtype.val_injective hi
    · intro M hM
      have hKM : K ⊆ M := (Finset.mem_filter.mp hM).2
      refine ⟨Finset.univ.filter (fun p => p.1 ∈ M), Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxK : x ∈ K
      · simp [hxK, hKM hxK]
      · exact ⟨by rintro (h | ⟨⟨y, _⟩, hy, rfl⟩); exact absurd h hxK; exact hy,
               fun hxM => Or.inr ⟨⟨x, hxK⟩, hxM, rfl⟩⟩
    · intro J _
      set M := K ∪ J.image Subtype.val
      have hd : Disjoint K (J.image Subtype.val) :=
        Finset.disjoint_left.mpr fun x hxK hxJ => by
          obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hxJ; exact hy hxK
      have hcard : M.card - K.card = J.card := by
        rw [Finset.card_union_of_disjoint hd, Nat.add_sub_cancel_left,
          Finset.card_image_of_injective _ Subtype.val_injective]
      have hsumc : (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0) =
          ∑ p ∈ J, cK p := by
        rw [← Finset.sum_filter]
        congr 1; ext ⟨x, hxK⟩
        simp [M, hxK]
      have hprodJ : (∏ p ∈ J, -(omega3 ^ (cK p).val * Y p.1)) =
          (-1 : ℂ) ^ J.card * omega3 ^ (∑ p ∈ J, cK p).val * (∏ p ∈ J.image Subtype.val, Y p) := by
        rw [Finset.prod_neg, Finset.prod_mul_distrib, omega3_pow_zmod_sum,
          Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        ring
      have hprodMc : (∏ p ∈ Finset.univ \ J, (X p.1 + omega3 ^ (cK p).val * Y p.1)) =
          ∏ p : { p : Fin (t + s) // p ∉ M },
            (X p.1 + omega3 ^ (cK ⟨p.1, fun hK' => p.2 (Finset.subset_union_left hK')⟩).val * Y p.1) := by
        refine Finset.prod_bij (fun p hp => ⟨p.1, fun hM' => ?_⟩) ?_ ?_ ?_ ?_
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
          rcases Finset.mem_union.mp hM' with hK' | hJ'
          · exact p.2 hK'
          · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hJ'
            exact hp (Subtype.ext hqp ▸ hq)
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Subtype.ext (by simpa using h)
        · intro ⟨x, hxM⟩ _
          have hxK : x ∉ K := fun h => hxM (Finset.subset_union_left h)
          refine ⟨⟨x, hxK⟩, ?_, rfl⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hxJ
          exact hxM (Finset.subset_union_right (Finset.mem_image_of_mem Subtype.val hxJ))
        · intro _ _; rfl
      rw [dif_pos Finset.subset_union_left, hcard, hsumc, hprodJ, hprodMc, Finset.prod_union hd]
      ring
  rw [hP, hC]
  have hlhs : norAPowVec (3 * t + s) idx = ∏ p : Fin (t + s), X p := by
    unfold norAPowVec; rw [prod_coordEquiv, Fin.prod_univ_add]; simp [X, norX, dT, dS, d]
  rw [hlhs, matrix_poisson_abstract H X Y]

/-- Formal collected support size `R_single(t, s; H, α)` over the projective dictionary `D_{3t+s}`. -/
noncomputable def R_single (t s : ℕ) {h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc) : ℕ :=
  (Finset.univ.filter (fun d : Fin (3 * t + s) → DictAtom => collectedCoeff t s H α d ≠ 0)).card

/-- Universal single-stage combinatorial lower bound `LB(t, s, h)` (UNIFIED-SPEC §2, Prop. 3(b)). -/
def LB (t s h : ℕ) : ℕ :=
  3 ^ (t + h) +
    ∑ w₁ ∈ Finset.range (t + 1),
      ∑ w₂ ∈ Finset.range (s + 1),
        if 2 * h + 1 ≤ w₁ + w₂ then t.choose w₁ * s.choose w₂ * 3 ^ (t - w₁) else 0

/-- Bucket sum identity: clearing `3^{t - |M₁|}` across `B(M, a)` lands in `-R` with residue
    `(-1)^{|M|} (mod 3)` whenever `|M| ≥ 2 · rank(H_M) + 1`. -/
private theorem bucket_has_nonzero {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc)
    (hα : IsAffineWeight H α)
    (M : Finset (Fin (t + s))) (hcard : 2 * (submatrixCols H M).rank + 1 ≤ M.card)
    (a : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3) :
    ∃ cM : { p : Fin (t + s) // p ∉ M } → ZMod 3,
      collectedCoeff t s H α (corrAtom M a cM) ≠ 0 := by
  classical
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hall
  push Not at hall
  have hzero : ∑ cM : ({ p : Fin (t + s) // p ∉ M } → ZMod 3),
      (3 : ℂ) ^ (t - tripleWeight t s M) * collectedCoeff t s H α (corrAtom M a cM) = 0 :=
    Finset.sum_eq_zero fun cM _ => by rw [hall cM, mul_zero]
  have h3can : (1 / 3 : ℂ) ^ (t - tripleWeight t s M) * (3 : ℂ) ^ (t - tripleWeight t s M) = 1 := by
    rw [← mul_pow]; norm_num
  have hsum_eq : ∑ cM : ({ p : Fin (t + s) // p ∉ M } → ZMod 3),
      (3 : ℂ) ^ (t - tripleWeight t s M) * collectedCoeff t s H α (corrAtom M a cM) =
      -EisLoc.toComplex (corrBucketSumLoc H α M) := by
    have hp0 : ∀ cM, poissonCoeff H (corrAtom M a cM) = 0 := fun cM =>
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a' _ =>
        if_neg (poissonAtom_ne_corrAtom H u a' hMne a cM)
    simp_rw [collectedCoeff, hp0, zero_sub, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    unfold corrBucketSumLoc
    rw [map_sum]
    rw [Finset.sum_filter, Finset.sum_filter]
    have hpowset : M.powerset = (Finset.univ : Finset (Finset (Fin (t + s)))).filter (· ⊆ M) := by
      ext K; simp
    rw [hpowset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hK : K.Nonempty ∧ inBinKer H K
    · simp only [hK, true_and, ↓reduceIte]
      by_cases hKM : K ⊆ M
      · simp only [hKM, ↓reduceIte, map_mul, map_pow, map_neg, map_one, map_sum,
          EisLoc.toComplex_ofEis, Eis.toComplex, Eis.evalHom_omega]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cK _ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single M]
        · simp only [hKM, ↓reduceDIte, Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_eq_single a]
          · let cM₀ : { p : Fin (t + s) // p ∉ M } → ZMod 3 := fun p => cK ⟨p.1, fun h => p.2 (hKM h)⟩
            rw [Finset.sum_eq_single cM₀]
            · simp only [cM₀, ↓reduceIte]; linear_combination
                EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
                  omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val * h3can
            · intro cM _ hne
              rw [mul_ite, mul_zero, if_neg]; intro heq
              exact hne (corrAtom_inj_same_M M heq).2.symm
            · simp
          · intro a' _ hne
            refine Finset.sum_eq_zero fun cM _ => by
              rw [mul_ite, mul_zero, if_neg]; intro heq
              exact hne (corrAtom_inj_same_M M heq).1
          · simp
        · intro M' _ hne
          refine Finset.sum_eq_zero fun cM _ => ?_
          split_ifs with hKM'
          · rw [Finset.mul_sum]
            refine Finset.sum_eq_zero fun a' _ => by
              rw [mul_ite, mul_zero, if_neg]; intro heq
              exact hne (corrAtom_M_eq heq)
          · simp
        · simp
      · simp only [hKM, ↓reduceIte]
        refine Finset.sum_eq_zero fun cM _ => Finset.sum_eq_zero fun cK _ =>
          Finset.sum_eq_zero fun M' _ => ?_
        split_ifs with hKM'
        · rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun a' _ => by
            rw [mul_ite, mul_zero, if_neg]; intro heq
            exact hKM (by rwa [← corrAtom_M_eq heq])
        · simp
    · simp [hK]
  rw [hsum_eq, neg_eq_zero] at hzero
  have hloc0 : corrBucketSumLoc H α M = 0 := EisLoc.toComplex_inj (hzero.trans (map_zero _).symm)
  have hz3 := congrArg EisLoc.toZMod3 hloc0
  simp only [corrBucketSumLoc, map_sum, map_mul, map_pow, map_neg, map_one, EisLoc.toZMod3_ofEis,
    show Eis.toZMod3 Eis.omega = 1 from rfl, one_pow, mul_one, ← Finset.mul_sum, map_zero] at hz3
  have hcollapse : ∑ K ∈ M.powerset.filter (fun K => K.Nonempty ∧ inBinKer H K),
      (-1 : ZMod 3) ^ (M.card - K.card) * ∑ cK : ({ p : Fin (t + s) // p ∉ K } → ZMod 3),
        EisLoc.toZMod3 (α K cK) = (cH H M : ZMod 3) := by
    unfold cH; push_cast
    refine Finset.sum_congr rfl fun K hK => ?_
    have hm := (Finset.mem_filter.mp hK).2
    have h1 := congrArg EisLoc.toZMod3 (hα K hm.1 hm.2)
    simp only [map_sum, map_one] at h1
    rw [h1, mul_one]
  rw [hcollapse] at hz3
  exact cH_mod_three_ne_zero H M hcard hz3

/-- **Proposition 3(b) (sharp rank-per-subset lower bound, non-factored `K`-adaptive `R`-affine):** -/
theorem R_single_ge_sharp {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (hrk : H.rank = h)
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc)
    (hα : IsAffineWeight H α) :
    3 ^ (t + h) +
      ∑ M ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter
          (fun M => 2 * (submatrixCols H M).rank + 1 ≤ M.card),
        3 ^ (t - tripleWeight t s M) ≤ R_single t s H α := by
  classical
  set goodM := (Finset.univ : Finset (Finset (Fin (t + s)))).filter
    (fun M => 2 * (submatrixCols H M).rank + 1 ≤ M.card)
  let supp := (Finset.univ : Finset (Fin (3 * t + s) → DictAtom)).filter
    (fun d => collectedCoeff t s H α d ≠ 0)
  let idxType := ((Fin h → ZMod 3) × (Fin t → ZMod 3)) ⊕
    (Σ M : { M : Finset (Fin (t + s)) // M ∈ goodM }, { i : Fin t // Fin.castAdd s i ∉ M.1 } → ZMod 3)
  choose cWit hcWit using fun (M : { M // M ∈ goodM })
      (a : { i : Fin t // Fin.castAdd s i ∉ M.1 } → ZMod 3) =>
    bucket_has_nonzero H α hα M.1 (Finset.mem_filter.mp M.2).2 a
  let witness : idxType → Fin (3 * t + s) → DictAtom
    | Sum.inl (u, a) => poissonAtom H u a
    | Sum.inr ⟨M, a⟩ => corrAtom M.1 a (cWit M a)
  have hinj : Function.Injective witness := by
    rintro (⟨u₁, a₁⟩ | ⟨M₁, a₁⟩) (⟨u₂, a₂⟩ | ⟨M₂, a₂⟩) heq
    · exact congrArg Sum.inl (poissonAtom_inj H hrk heq)
    · have hM2 : M₂.1.Nonempty := Finset.card_pos.mp (by have hc := (Finset.mem_filter.mp M₂.2).2; omega)
      exact absurd heq (poissonAtom_ne_corrAtom H u₁ a₁ hM2 a₂ _)
    · have hM1 : M₁.1.Nonempty := Finset.card_pos.mp (by have hc := (Finset.mem_filter.mp M₁.2).2; omega)
      exact absurd heq.symm (poissonAtom_ne_corrAtom H u₂ a₂ hM1 a₁ _)
    · have hM : M₁ = M₂ := Subtype.ext (corrAtom_M_eq heq)
      subst hM
      exact congrArg (fun a => (Sum.inr ⟨M₁, a⟩ : idxType)) (corrAtom_inj_same_M M₁.1 heq).1
  have hmem : ∀ x : idxType, witness x ∈ supp := by
    rintro (⟨u, a⟩ | ⟨M, a⟩)
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, witness, collectedCoeff]
      have hc0 : ∑ K ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter
            (fun K => K.Nonempty ∧ inBinKer H K),
          ∑ cK : ({ p : Fin (t + s) // p ∉ K } → ZMod 3),
          ∑ M : Finset (Fin (t + s)),
            (if hKM : K ⊆ M then
              ∑ a' : { i : Fin t // Fin.castAdd s i ∉ M } → ZMod 3,
                if corrAtom M a' (fun p => cK ⟨p.1, fun hK => p.2 (hKM hK)⟩) = poissonAtom H u a then
                  EisLoc.toComplex (α K cK) * (-1 : ℂ) ^ (M.card - K.card) *
                    omega3 ^ (∑ p : { p : Fin (t + s) // p ∉ K }, if p.1 ∈ M then cK p else 0).val *
                    (1 / 3 : ℂ) ^ (t - tripleWeight t s M)
                else (0 : ℂ)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun K hK => Finset.sum_eq_zero fun cK _ =>
          Finset.sum_eq_zero fun M _ => ?_
        split_ifs with hKM
        · refine Finset.sum_eq_zero fun a' _ => if_neg fun heq =>
            poissonAtom_ne_corrAtom H u a ((Finset.mem_filter.mp hK).2.1.mono hKM) _ _ heq.symm
        · rfl
      have hp : poissonCoeff H (poissonAtom H u a) = (1 / 3 : ℂ) ^ (t + h) := by
        unfold poissonCoeff
        rw [← Fintype.sum_prod_type', Finset.sum_eq_single (u, a)]
        · simp
        · rintro ⟨u', a'⟩ _ hne; exact if_neg fun heq => hne (poissonAtom_inj H hrk heq)
        · simp
      rw [hp, hc0, sub_zero]
      exact pow_ne_zero _ (by norm_num)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcWit M a⟩
  have hle : Fintype.card idxType ≤ supp.card := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
    exact Finset.card_le_card fun d hd => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd; exact hmem x
  have hcard_idx : Fintype.card idxType = 3 ^ (t + h) + ∑ M ∈ goodM, 3 ^ (t - tripleWeight t s M) := by
    simp only [idxType, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, ← pow_add, add_comm h t]
    congr 1
    rw [← Finset.sum_coe_sort goodM]
    refine Finset.sum_congr rfl fun M _ => ?_
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, tripleWeight, ← Fintype.card_subtype]
  exact hcard_idx ▸ hle

/-- **Proposition 3(b) (`R_single ≥ LB(t, s, h)` for all mixed `(t, s)`, rank-`h` `H`, and
    `K`-adaptive `R`-affine weights).** -/
theorem R_single_ge_LB {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (hrk : H.rank = h)
    (α : (K : Finset (Fin (t + s))) → ({ p : Fin (t + s) // p ∉ K } → ZMod 3) → EisLoc)
    (hα : IsAffineWeight H α) :
    LB t s h ≤ R_single t s H α := by
  classical
  refine le_trans ?_ (R_single_ge_sharp H hrk α hα)
  unfold LB
  apply Nat.add_le_add_left
  let e : Finset (Fin t) × Finset (Fin s) ≃ Finset (Fin (t + s)) :=
    { toFun p := p.1.image (Fin.castAdd s) ∪ p.2.image (Fin.natAdd t)
      invFun M := (Finset.univ.filter (fun i => Fin.castAdd s i ∈ M),
                   Finset.univ.filter (fun j => Fin.natAdd t j ∈ M))
      left_inv p := by ext x <;> simp [Ne.symm (castAdd_ne_natAdd_fin _ _), castAdd_ne_natAdd_fin]
      right_inv M := by
        ext x; refine Fin.addCases (fun i => by simp [Ne.symm (castAdd_ne_natAdd_fin _ _)])
          (fun j => by simp [castAdd_ne_natAdd_fin]) x }
  have htw : ∀ p : Finset (Fin t) × Finset (Fin s), tripleWeight t s (e p) = p.1.card := fun p => by
    simp [tripleWeight, e, Ne.symm (castAdd_ne_natAdd_fin _ _)]
  have hcard : ∀ p : Finset (Fin t) × Finset (Fin s), (e p).card = p.1.card + p.2.card := fun p => by
    have hd : Disjoint (p.1.image (Fin.castAdd s)) (p.2.image (Fin.natAdd t)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        exact castAdd_ne_natAdd_fin i j hj.symm
    change (p.1.image (Fin.castAdd s) ∪ p.2.image (Fin.natAdd t)).card = p.1.card + p.2.card
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
      Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)]
  have hmono : ∑ M ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter
      (fun M => 2 * h + 1 ≤ M.card), 3 ^ (t - tripleWeight t s M) ≤
    ∑ M ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter
      (fun M => 2 * (submatrixCols H M).rank + 1 ≤ M.card), 3 ^ (t - tripleWeight t s M) := by
    refine Finset.sum_le_sum_of_subset fun M hM => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    have := rank_submatrixCols_le H M
    omega
  refine le_trans (le_of_eq ?_) hmono
  rw [Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [hcard, htw]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (t + 1))
    (g := Finset.card) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  have hinner : ∀ S ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun S => S.card = w₁),
      ∑ T : Finset (Fin s), (if 2 * h + 1 ≤ S.card + T.card then 3 ^ (t - S.card) else 0) =
      ∑ w₂ ∈ Finset.range (s + 1), if 2 * h + 1 ≤ w₁ + w₂ then s.choose w₂ * 3 ^ (t - w₁) else 0 := by
    intro S hS
    rw [(Finset.mem_filter.mp hS).2]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (s + 1))
      (g := Finset.card) (fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ)))]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hfib : (Finset.univ : Finset (Finset (Fin s))).filter (fun T => T.card = w₂) =
        (Finset.univ : Finset (Fin s)).powersetCard w₂ := by ext T; simp [Finset.mem_powersetCard]
    rw [hfib, Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const]
  have hfib : (Finset.univ : Finset (Finset (Fin t))).filter (fun S => S.card = w₁) =
      (Finset.univ : Finset (Fin t)).powersetCard w₁ := by ext S; simp [Finset.mem_powersetCard]
  rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> ring

/-- Corollary for factored per-coordinate `K`-adaptive `R`-affine weights `(λ, μ)`. -/
theorem R_single_factored_ge_LB {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (hrk : H.rank = h)
    (lam : Finset (Fin (t + s)) → Fin t → ZMod 3 → EisLoc)
    (mu : Finset (Fin (t + s)) → Fin s → ZMod 3 → EisLoc)
    (hlam : ∀ K i, ∑ c : ZMod 3, lam K i c = 1)
    (hmu : ∀ K j, ∑ c : ZMod 3, mu K j c = 1) :
    LB t s h ≤ R_single t s H (factoredWeight lam mu) :=
  R_single_ge_LB H hrk _ (factoredWeight_isAffine H lam mu hlam hmu)

/-- Exact identity `LB t s 1 = norrellProdBound t s` (Round-1 `PNP-C003`) for all `t, s : ℕ`. -/
theorem LB_eq_norrellProdBound (t s : ℕ) : LB t s 1 = norrellProdBound t s := by
  unfold LB norrellProdBound
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hls : l ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjt, Nat.choose_symm hjt, Nat.choose_symm hls]

/-- Exact benchmark spot checks recovering Pullagurla (`m = 4, 5, 8, 10`) and `PNP-C003` (`m = 21`). -/
theorem LB_spot_checks :
    LB 0 4 1 = 8 ∧ LB 1 2 1 = 10 ∧ LB 2 2 1 = 36 ∧ LB 3 1 1 = 92 ∧ LB 7 0 1 = 10552 := by
  decide

/-- Rank-deficient collapse: any `H' ∈ 𝔽₃^{h' × (t+s)}` of rank `h` collapses to a full-row-rank
    `H ∈ 𝔽₃^{h × (t+s)}` with identical binary kernel and identical deduplicated Poisson layer
    (both support of cardinality `3^{t + h}` and collected coefficient `3^{-(t + h)}`). -/
theorem rank_deficient_poisson_collapse {t s h' : ℕ}
    (H' : Matrix (Fin h') (Fin (t + s)) (ZMod 3)) :
    ∃ H : Matrix (Fin H'.rank) (Fin (t + s)) (ZMod 3),
      H.rank = H'.rank ∧
      (∀ K, inBinKer H' K ↔ inBinKer H K) ∧
      (∀ d, poissonCoeff H' d = poissonCoeff H d) ∧
      (Finset.univ.filter (fun d => poissonCoeff H' d ≠ 0)).card = 3 ^ (t + H'.rank) := by
  classical
  obtain ⟨H, hHrk', hker⟩ := exists_fullRank_same_ker H'
  let h := H'.rank
  have hsub : LinearMap.range H'ᵀ.mulVecLin = LinearMap.range Hᵀ.mulVecLin := by
    have hbot : ∀ v : Fin (t + s) → ZMod 3,
        (∀ u', dotProduct (H'.vecMul u') v = 0) ↔ (∀ u, dotProduct (H.vecMul u) v = 0) := by
      intro v
      simp_rw [← Matrix.dotProduct_mulVec]
      constructor
      · intro h1 u
        have hv : H'.mulVec v = 0 := funext fun r' => by simpa using h1 (Pi.single r' 1)
        change dotProduct u (H.mulVec v) = 0
        rw [(hker v).mpr hv, dotProduct_zero]
      · intro h1 u'
        have hv : H.mulVec v = 0 := funext fun r => by simpa using h1 (Pi.single r 1)
        change dotProduct u' (H'.mulVec v) = 0
        rw [(hker v).mp hv, dotProduct_zero]
    have hfin1 : Module.finrank (ZMod 3) (LinearMap.range H'ᵀ.mulVecLin) = h := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    have hfin2 : Module.finrank (ZMod 3) (LinearMap.range Hᵀ.mulVecLin) = h := by
      rw [← Matrix.rank, Matrix.rank_transpose, hHrk']
    apply Submodule.eq_of_le_of_finrank_eq _ (hfin1.trans hfin2.symm)
    intro y hy
    obtain ⟨u', rfl⟩ := hy
    by_contra hnot
    let W := LinearMap.range Hᵀ.mulVecLin
    let q : (Fin (t + s) → ZMod 3) ⧸ W := Submodule.mkQ W (H'ᵀ.mulVecLin u')
    have hne : q ≠ 0 := by
      intro hq0
      exact hnot ((Submodule.Quotient.mk_eq_zero W).mp hq0)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 3) {q})
    let φ : ((Fin (t + s) → ZMod 3) ⧸ W) →ₗ[ZMod 3] ZMod 3 :=
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 3) _ q hne).symm.toLinearMap.comp
        (Submodule.linearProjOfIsCompl _ _ hC)
    have hφ : φ q ≠ 0 := by
      have hproj : Submodule.linearProjOfIsCompl _ _ hC q = ⟨q, Submodule.mem_span_singleton_self q⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hC ⟨q, Submodule.mem_span_singleton_self q⟩
      simp [φ, hproj, hne]
    let ψ : (Fin (t + s) → ZMod 3) →ₗ[ZMod 3] ZMod 3 := φ.comp W.mkQ
    let v : Fin (t + s) → ZMod 3 := fun j => ψ (Pi.single j 1)
    have hψ : ∀ z, dotProduct z v = ψ z := fun z => by
      conv_rhs => rw [pi_eq_sum_univ z, map_sum]
      simp only [dotProduct, v]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_eq_mul]; congr 2; funext j₁; simp [Pi.single_apply, eq_comm]
    have hvH : ∀ u, dotProduct (H.vecMul u) v = 0 := fun u => by
      rw [hψ, show H.vecMul u = Hᵀ.mulVecLin u from (Matrix.mulVec_transpose H u).symm]
      change φ (Submodule.Quotient.mk (Hᵀ.mulVecLin u)) = 0
      rw [(Submodule.Quotient.mk_eq_zero W).mpr ⟨u, rfl⟩, map_zero]
    have hvH' := (hbot v).mpr hvH u'
    rw [hψ, show H'.vecMul u' = H'ᵀ.mulVecLin u' from (Matrix.mulVec_transpose H' u').symm] at hvH'
    exact hφ hvH'
  have hHinj : Function.Injective Hᵀ.mulVecLin := fun u₁ u₂ heq =>
    sub_eq_zero.mp ((rank_eq_height_iff_vecMul_inj H).mp hHrk' (u₁ - u₂) (by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_sub]; exact sub_eq_zero.mpr heq))
  let eRow : (Fin h → ZMod 3) ≃ₗ[ZMod 3] LinearMap.range Hᵀ.mulVecLin :=
    LinearEquiv.ofInjective Hᵀ.mulVecLin hHinj
  let L : (Fin h' → ZMod 3) →ₗ[ZMod 3] (Fin h → ZMod 3) :=
    eRow.symm.toLinearMap.comp ((LinearEquiv.ofEq _ _ hsub).toLinearMap.comp H'ᵀ.mulVecLin.rangeRestrict)
  have hLvec : ∀ u', H.vecMul (L u') = H'.vecMul u' := fun u' => by
    have h1 : (eRow (L u')).1 = H'ᵀ.mulVecLin u' :=
      congrArg Subtype.val (eRow.apply_symm_apply ((LinearEquiv.ofEq _ _ hsub) (H'ᵀ.mulVecLin.rangeRestrict u')))
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]
    exact h1
  have hLsurj : Function.Surjective L :=
    eRow.symm.surjective.comp ((LinearEquiv.ofEq _ _ hsub).surjective.comp H'ᵀ.mulVecLin.surjective_rangeRestrict)
  have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker L) + h = h' := by
    have hd := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, add_comm] at hd
    exact hd
  have hfib_card : ∀ u : Fin h → ZMod 3,
      ((Finset.univ : Finset (Fin h' → ZMod 3)).filter (fun u' => L u' = u)).card = 3 ^ (h' - h) := by
    intro u
    obtain ⟨u₀, rfl⟩ := hLsurj u
    let ef : LinearMap.ker L ≃ { u' : Fin h' → ZMod 3 // L u' = L u₀ } :=
      { toFun k := ⟨u₀ + k.1, by simp [k.2]⟩
        invFun v := ⟨v.1 - u₀, by simp [v.2]⟩
        left_inv k := Subtype.ext (by simp)
        right_inv v := Subtype.ext (by simp) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr ef, Module.card_eq_pow_finrank (K := ZMod 3),
      ZMod.card]
    congr 1; omega
  have hcoeff : ∀ d, poissonCoeff H' d = poissonCoeff H d := by
    intro d
    unfold poissonCoeff
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := L)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpat : ∀ u' ∈ Finset.univ.filter (fun u' => L u' = u), poissonAtom H' u' = poissonAtom H u := by
      intro u' hu'
      have heq := (Finset.mem_filter.mp hu').2
      funext a p
      simp only [poissonAtom]
      have hv := fun c => congrFun (hLvec u') c
      simp only [Matrix.vecMul, dotProduct, heq] at hv
      cases (coordEquiv t s).symm p with
      | inl ib => rcases ib with ⟨i, b⟩; dsimp only; split_ifs <;> simp only [← hv] <;> rfl
      | inr j => dsimp only; simp only [← hv]; rfl
    rw [Finset.sum_congr rfl fun u' hu' => by rw [hpat u' hu'], Finset.sum_const, hfib_card u,
      nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [show t + h' = (h' - h) + (t + h) by omega, Nat.cast_pow, Nat.cast_ofNat, pow_add,
        ← mul_assoc, ← mul_pow]
      norm_num; rfl
    · simp
  refine ⟨H, hHrk', fun K => by rw [inBinKer_iff_mulVec, inBinKer_iff_mulVec, hker], hcoeff, ?_⟩
  simp_rw [hcoeff]
  have hsupp : (Finset.univ.filter (fun d => poissonCoeff H d ≠ 0)) =
      Finset.univ.image (fun p : (Fin h → ZMod 3) × (Fin t → ZMod 3) => poissonAtom H p.1 p.2) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    constructor
    · intro hne
      by_contra hnone
      push Not at hnone
      exact hne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => if_neg (hnone u a))
    · rintro ⟨u, a, rfl⟩
      unfold poissonCoeff
      rw [← Fintype.sum_prod_type', Finset.sum_eq_single (u, a)]
      · simp
      · rintro ⟨u', a'⟩ _ hne; exact if_neg fun heq => hne (poissonAtom_inj H hHrk' heq)
      · simp
  rw [hsupp, Finset.card_image_of_injective _ (poissonAtom_inj H hHrk')]
  simp [pow_add, mul_comm]

/-- Sharpness witness `μ = (-ω / π, 1 / π, 0)` in `ℂ` (denominator `π = 1 - ω` of norm `3`). -/
noncomputable def muSharp : ZMod 3 → ℂ
  | 0 => -omega3 / (1 - omega3)
  | 1 => 1 / (1 - omega3)
  | 2 => 0

/-- **Sharpness of localizing at `(π)` (`FIX-C007-2`):** `μ = (-ω / π, 1 / π, 0)` is affine,
    annihilates `B` (so `A = ∑_c μ_c P(c)`), and lies outside `R = ℤ[ω]_{(π)}`. -/
theorem pi_localization_sharp :
    (∑ c : ZMod 3, muSharp c = 1) ∧
    (∑ c : ZMod 3, muSharp c * omega3 ^ c.val = 0) ∧
    (∀ z : ZMod 3, norA z = ∑ c : ZMod 3, muSharp c * norP c z) ∧
    (¬ ∃ x : EisLoc, EisLoc.toComplex x = 1 / (1 - omega3)) := by
  have hpi := one_sub_omega3_ne_zero
  have h1 : ∑ c : ZMod 3, muSharp c = 1 := by
    rw [sum_zmod3]; simp [muSharp]; field_simp [hpi]; ring
  have h2 : ∑ c : ZMod 3, muSharp c * omega3 ^ c.val = 0 := by
    rw [sum_zmod3]; simp [muSharp, ZMod.val_one]; field_simp [hpi]; ring
  refine ⟨h1, h2, fun z => ?_, ?_⟩
  · simp_rw [norP, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      show ∀ c : ZMod 3, muSharp c * (omega3 ^ c.val * norB z) = (muSharp c * omega3 ^ c.val) * norB z
        from fun _ => by ring, ← Finset.sum_mul, h1, h2]
    ring
  · rintro ⟨x, hx⟩
    refine Quotient.inductionOn x (fun r hr => ?_) hx
    change Eis.toComplex r.num / Eis.toComplex r.den = 1 / (1 - omega3) at hr
    have hden_ne : Eis.toComplex r.den ≠ 0 := fun h0 =>
      eis_den_ne_zero r (Eis.toComplex_inj (h0.trans (map_zero _).symm))
    have hpi_c : Eis.toComplex Eis.pi = 1 - omega3 := by simp [Eis.pi, Eis.toComplex, Eis.evalHom]; ring
    rw [← hpi_c] at hr
    field_simp [hden_ne, hpi_c ▸ hpi] at hr
    have heis : r.num * Eis.pi = r.den := Eis.toComplex_inj (by simpa using hr)
    have hdvd : 3 ∣ r.den.norm := by
      rw [← heis, Eis.norm_mul, Eis.norm_pi]
      exact dvd_mul_left 3 _
    exact r.den_ndvd hdvd

/-! ### 3. Part (c)(i): Asymptotic mixed-`(t, s)` floor `γ_∞` and super-additive `γ_mixed(u)` -/

/-- Base-3 binary entropy `h₃(a) = -(a log a + (1 - a) log(1 - a)) / log 3`. -/
noncomputable def h3 (a : ℝ) : ℝ :=
  -(a * Real.log a + (1 - a) * Real.log (1 - a)) / Real.log 3

private theorem log3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)

private theorem hasDerivAt_h3 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt h3 (Real.log ((1 - a) / a) / Real.log 3) a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have d1 : HasDerivAt (fun x => x * Real.log x) (Real.log a + 1) a := by
    simpa [mul_inv_cancel₀ ha0.ne'] using (hasDerivAt_id a).mul (Real.hasDerivAt_log ha0.ne')
  have d2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - a) + 1)) a := by
    have hsub : HasDerivAt (fun x => (1 : ℝ) - x) (-1) a := by
      simpa using (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a)
    have hlog := hsub.log h1a.ne'
    convert hsub.mul hlog using 1
    field_simp [h1a.ne']; ring
  convert (d1.add d2).neg.div_const (Real.log 3) using 1
  rw [Real.log_div h1a.ne' ha0.ne']
  ring

private theorem continuousOn_h3 : ContinuousOn h3 (Set.Ioo 0 1) := fun a ha =>
  (hasDerivAt_h3 ha.1 ha.2).continuousAt.continuousWithinAt

/-- Integer criterion for `c * (p / q) < h₃(2p / q)` (with `0 < 2p < q`). -/
private theorem mul_rat_lt_h3 {c p q : ℕ} (hp : 0 < p) (hq : 2 * p < q)
    (hint : 3 ^ (c * p) * (2 * p) ^ (2 * p) * (q - 2 * p) ^ (q - 2 * p) < q ^ q) :
    (c : ℝ) * ((p : ℝ) / q) < h3 (2 * ((p : ℝ) / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have haR : (0 : ℝ) < 2 * p := by exact_mod_cast (by omega : 0 < 2 * p)
  have hbR : (0 : ℝ) < (q - 2 * p : ℕ) := by exact_mod_cast (by omega : 0 < q - 2 * p)
  have hcast : ((q - 2 * p : ℕ) : ℝ) = (q : ℝ) - 2 * p := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hbR' : (0 : ℝ) < (q : ℝ) - 2 * p := by linarith
  have hintR : (3 : ℝ) ^ (c * p) * (2 * p : ℝ) ^ (2 * p) * ((q : ℝ) - 2 * p) ^ (q - 2 * p) <
      (q : ℝ) ^ q := by rw [← hcast]; exact_mod_cast hint
  have hlog := Real.log_lt_log (by positivity) hintR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [hcast] at hlog
  unfold h3
  rw [lt_div_iff₀ log3_pos]
  have h1 : Real.log (2 * ((p : ℝ) / q)) = Real.log (2 * p) - Real.log q := by
    rw [show 2 * ((p : ℝ) / q) = (2 * p) / q by ring, Real.log_div haR.ne' hqR.ne']
  have h2 : Real.log (1 - 2 * ((p : ℝ) / q)) = Real.log (q - 2 * p) - Real.log q := by
    rw [show 1 - 2 * ((p : ℝ) / q) = (q - 2 * p) / q by field_simp [hqR.ne'],
      Real.log_div (by linarith) hqR.ne']
  rw [h1, h2]
  have hmul : ((c : ℝ) * ((p : ℝ) / q) * Real.log 3) * q <
      (-(2 * ((p : ℝ) / q) * (Real.log (2 * p) - Real.log q) +
        (1 - 2 * ((p : ℝ) / q)) * (Real.log (q - 2 * p) - Real.log q))) * q := by
    have hL : ((c : ℝ) * ((p : ℝ) / q) * Real.log 3) * q = (c : ℝ) * p * Real.log 3 := by field_simp [hqR.ne']
    have hR : (-(2 * ((p : ℝ) / q) * (Real.log (2 * p) - Real.log q) +
        (1 - 2 * ((p : ℝ) / q)) * (Real.log (q - 2 * p) - Real.log q))) * q =
      (q : ℝ) * Real.log q - 2 * p * Real.log (2 * p) - (q - 2 * p) * Real.log (q - 2 * p) := by
      field_simp [hqR.ne']; ring
    linarith [hlog]
  exact lt_of_mul_lt_mul_right hmul hqR.le

/-- Integer criterion for `h₃(2p / q) < c * (p / q)` (with `0 < 2p < q`). -/
private theorem h3_lt_mul_rat {c p q : ℕ} (hp : 0 < p) (hq : 2 * p < q)
    (hint : q ^ q < 3 ^ (c * p) * (2 * p) ^ (2 * p) * (q - 2 * p) ^ (q - 2 * p)) :
    h3 (2 * ((p : ℝ) / q)) < (c : ℝ) * ((p : ℝ) / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have haR : (0 : ℝ) < 2 * p := by exact_mod_cast (by omega : 0 < 2 * p)
  have hbR : (0 : ℝ) < (q - 2 * p : ℕ) := by exact_mod_cast (by omega : 0 < q - 2 * p)
  have hcast : ((q - 2 * p : ℕ) : ℝ) = (q : ℝ) - 2 * p := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hbR' : (0 : ℝ) < (q : ℝ) - 2 * p := by linarith
  have hintR : (q : ℝ) ^ q <
      (3 : ℝ) ^ (c * p) * (2 * p : ℝ) ^ (2 * p) * ((q : ℝ) - 2 * p) ^ (q - 2 * p) := by
    rw [← hcast]; exact_mod_cast hint
  have hlog := Real.log_lt_log (by positivity) hintR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [hcast] at hlog
  unfold h3
  rw [div_lt_iff₀ log3_pos]
  have h1 : Real.log (2 * ((p : ℝ) / q)) = Real.log (2 * p) - Real.log q := by
    rw [show 2 * ((p : ℝ) / q) = (2 * p) / q by ring, Real.log_div haR.ne' hqR.ne']
  have h2 : Real.log (1 - 2 * ((p : ℝ) / q)) = Real.log (q - 2 * p) - Real.log q := by
    rw [show 1 - 2 * ((p : ℝ) / q) = (q - 2 * p) / q by field_simp [hqR.ne'],
      Real.log_div (by linarith) hqR.ne']
  rw [h1, h2]
  have hmul : (-(2 * ((p : ℝ) / q) * (Real.log (2 * p) - Real.log q) +
      (1 - 2 * ((p : ℝ) / q)) * (Real.log (q - 2 * p) - Real.log q))) * q <
      ((c : ℝ) * ((p : ℝ) / q) * Real.log 3) * q := by
    have hL : (-(2 * ((p : ℝ) / q) * (Real.log (2 * p) - Real.log q) +
        (1 - 2 * ((p : ℝ) / q)) * (Real.log (q - 2 * p) - Real.log q))) * q =
      (q : ℝ) * Real.log q - 2 * p * Real.log (2 * p) - (q - 2 * p) * Real.log (q - 2 * p) := by
      field_simp [hqR.ne']; ring
    have hR : ((c : ℝ) * ((p : ℝ) / q) * Real.log 3) * q = (c : ℝ) * p * Real.log 3 := by field_simp [hqR.ne']
    linarith [hlog]
  exact lt_of_mul_lt_mul_right hmul hqR.le

private theorem fStar_strictAntiOn : StrictAntiOn (fun r => h3 (2 * r) - 3 * r) (Set.Ioo (1 / 8) (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro r hr
    have hr1 : (1 : ℝ) / 8 < r := hr.1
    have hr2 : r < 1 / 2 := hr.2
    have hcont2 : ContinuousAt (fun x : ℝ => 2 * x) r := continuousAt_const.mul continuousAt_id
    exact (((hasDerivAt_h3 (by linarith) (by linarith)).continuousAt.comp hcont2).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have hr1 : (1 : ℝ) / 8 < r := hr.1
    have hr2 : r < 1 / 2 := hr.2
    have hd1 : HasDerivAt (fun x => h3 (2 * x)) (Real.log ((1 - 2 * r) / (2 * r)) / Real.log 3 * 2) r :=
      (hasDerivAt_h3 (by linarith) (by linarith)).comp r
        (by simpa using (hasDerivAt_const r (2 : ℝ)).mul (hasDerivAt_id r))
    have hd : HasDerivAt (fun x => h3 (2 * x) - 3 * x) (Real.log ((1 - 2 * r) / (2 * r)) / Real.log 3 * 2 - 3) r :=
      hd1.sub (by simpa using (hasDerivAt_const r (3 : ℝ)).mul (hasDerivAt_id r))
    rw [hd.deriv, sub_neg]
    rw [show Real.log ((1 - 2 * r) / (2 * r)) / Real.log 3 * 2 =
      Real.log (((1 - 2 * r) / (2 * r)) ^ 2) / Real.log 3 by rw [Real.log_pow]; push_cast; ring,
      div_lt_iff₀ log3_pos, show 3 * Real.log 3 = Real.log (3 ^ 3) by rw [Real.log_pow]; norm_num]
    have hnn : 0 < (1 - 2 * r) / (2 * r) := div_pos (by linarith) (by linarith)
    apply Real.log_lt_log (sq_pos_of_pos hnn)
    have hrat : (1 - 2 * r) / (2 * r) < 3 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith

private theorem fSing_strictAntiOn : StrictAntiOn (fun r => h3 (2 * r) - r) (Set.Ioo (1 / 4) (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro r hr
    have hr1 : (1 : ℝ) / 4 < r := hr.1
    have hr2 : r < 1 / 2 := hr.2
    have hcont2 : ContinuousAt (fun x : ℝ => 2 * x) r := continuousAt_const.mul continuousAt_id
    exact (((hasDerivAt_h3 (by linarith) (by linarith)).continuousAt.comp hcont2).sub
      continuousAt_id).continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    have hd1 : HasDerivAt (fun x => h3 (2 * x)) (Real.log ((1 - 2 * r) / (2 * r)) / Real.log 3 * 2) r :=
      (hasDerivAt_h3 (by linarith [hr.1]) (by linarith [hr.2])).comp r
        (by simpa using (hasDerivAt_const r (2 : ℝ)).mul (hasDerivAt_id r))
    have hd : HasDerivAt (fun x => h3 (2 * x) - x) (Real.log ((1 - 2 * r) / (2 * r)) / Real.log 3 * 2 - 1) r :=
      hd1.sub (hasDerivAt_id r)
    rw [hd.deriv]
    have hrat : (1 - 2 * r) / (2 * r) < 1 := by
      rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
    have hlog_neg : Real.log ((1 - 2 * r) / (2 * r)) < 0 :=
      Real.log_neg (div_pos (by linarith [hr.2]) (by linarith [hr.1])) hrat
    have hdiv_neg : Real.log ((1 - 2 * r) / (2 * r)) / Real.log 3 < 0 :=
      div_neg_of_neg_of_pos hlog_neg log3_pos
    linarith

set_option maxRecDepth 200000 in
private theorem rhoStar_lo_ineq : 0 < h3 (2 * ((308 : ℝ) / 1499)) - 3 * ((308 : ℝ) / 1499) :=
  sub_pos.mpr (by simpa using mul_rat_lt_h3 (c := 3) (p := 308) (q := 1499) (by decide) (by decide) (by decide))

private theorem rhoStar_hi_ineq : h3 (2 * ((15 : ℝ) / 73)) - 3 * ((15 : ℝ) / 73) < 0 :=
  sub_neg.mpr (by simpa using h3_lt_mul_rat (c := 3) (p := 15) (q := 73) (by decide) (by decide) (by norm_num))

private theorem rhoSing_lo_ineq : 0 < h3 (2 * ((41 : ℝ) / 100)) - ((41 : ℝ) / 100) :=
  sub_pos.mpr (by simpa using mul_rat_lt_h3 (c := 1) (p := 41) (q := 100) (by decide) (by decide) (by norm_num))

private theorem rhoSing_hi_ineq : h3 (2 * ((42 : ℝ) / 100)) - ((42 : ℝ) / 100) < 0 :=
  sub_neg.mpr (by simpa using h3_lt_mul_rat (c := 1) (p := 42) (q := 100) (by decide) (by decide) (by norm_num))

/-- Existence and uniqueness of `ρ* ∈ (1/8, 1/2)` solving `h₃(2ρ*) = 3ρ*`. -/
theorem existsUnique_rhoStar : ∃! r : ℝ, r ∈ Set.Ioo (1 / 8) (1 / 2) ∧ h3 (2 * r) = 3 * r := by
  let f : ℝ → ℝ := fun r => h3 (2 * r) - 3 * r
  have hcont : ContinuousOn f (Set.Icc (308 / 1499) (15 / 73)) := fun r hr => by
    have h1 : (308 : ℝ) / 1499 ≤ r := hr.1
    have h2 : r ≤ 15 / 73 := hr.2
    have hcont2 : ContinuousAt (fun x : ℝ => 2 * x) r := continuousAt_const.mul continuousAt_id
    exact (((hasDerivAt_h3 (by linarith) (by linarith)).continuousAt.comp hcont2).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  obtain ⟨r, hrIcc, hrf⟩ := intermediate_value_Icc' (by norm_num : (308 : ℝ) / 1499 ≤ 15 / 73) hcont
    ⟨rhoStar_hi_ineq.le, rhoStar_lo_ineq.le⟩
  refine ⟨r, ⟨⟨by linarith [hrIcc.1], by linarith [hrIcc.2]⟩, sub_eq_zero.mp hrf⟩, ?_⟩
  rintro r' ⟨hr', heq'⟩
  exact fStar_strictAntiOn.injOn hr' ⟨by linarith [hrIcc.1], by linarith [hrIcc.2]⟩
    ((sub_eq_zero.mpr heq').trans hrf.symm)

/-- Existence and uniqueness of `ρ_sing ∈ (1/4, 1/2)` solving `h₃(2ρ_sing) = ρ_sing`. -/
theorem existsUnique_rhoSing : ∃! r : ℝ, r ∈ Set.Ioo (1 / 4) (1 / 2) ∧ h3 (2 * r) = r := by
  let f : ℝ → ℝ := fun r => h3 (2 * r) - r
  have hcont : ContinuousOn f (Set.Icc (41 / 100) (42 / 100)) := fun r hr => by
    have h1 : (41 : ℝ) / 100 ≤ r := hr.1
    have h2 : r ≤ 42 / 100 := hr.2
    have hcont2 : ContinuousAt (fun x : ℝ => 2 * x) r := continuousAt_const.mul continuousAt_id
    exact (((hasDerivAt_h3 (by linarith) (by linarith)).continuousAt.comp hcont2).sub
      continuousAt_id).continuousWithinAt
  obtain ⟨r, hrIcc, hrf⟩ := intermediate_value_Icc' (by norm_num : (41 : ℝ) / 100 ≤ 42 / 100) hcont
    ⟨rhoSing_hi_ineq.le, rhoSing_lo_ineq.le⟩
  refine ⟨r, ⟨⟨by linarith [hrIcc.1], by linarith [hrIcc.2]⟩, sub_eq_zero.mp hrf⟩, ?_⟩
  rintro r' ⟨hr', heq'⟩
  exact fSing_strictAntiOn.injOn hr' ⟨by linarith [hrIcc.1], by linarith [hrIcc.2]⟩
    ((sub_eq_zero.mpr heq').trans hrf.symm)

/-- The unique pure-triple balance root `ρ* ≈ 0.20547126...` in `(1/8, 1/2)`. -/
noncomputable def rhoStar : ℝ := existsUnique_rhoStar.exists.choose

/-- Asymptotic single-stage optimality floor `γ_∞ = (1 + ρ*) / 3 ≈ 0.40182375...`. -/
noncomputable def gammaInf : ℝ := (1 + rhoStar) / 3

/-- The unique pure-singleton balance root `ρ_sing ≈ 0.41499112...` in `(1/4, 1/2)`. -/
noncomputable def rhoSing : ℝ := existsUnique_rhoSing.exists.choose

theorem rhoStar_mem : rhoStar ∈ Set.Ioo (1 / 8) (1 / 2) :=
  existsUnique_rhoStar.exists.choose_spec.1

theorem rhoStar_eq : h3 (2 * rhoStar) = 3 * rhoStar :=
  existsUnique_rhoStar.exists.choose_spec.2

theorem rhoSing_mem : rhoSing ∈ Set.Ioo (1 / 4) (1 / 2) :=
  existsUnique_rhoSing.exists.choose_spec.1

theorem rhoSing_eq : h3 (2 * rhoSing) = rhoSing :=
  existsUnique_rhoSing.exists.choose_spec.2

theorem rhoStar_bounds : (308 : ℝ) / 1499 < rhoStar ∧ rhoStar < 15 / 73 := by
  have h0 : h3 (2 * rhoStar) - 3 * rhoStar = 0 := sub_eq_zero.mpr rhoStar_eq
  constructor
  · by_contra h; push_neg at h
    rcases eq_or_lt_of_le h with heq | hlt
    · linarith [heq ▸ rhoStar_lo_ineq]
    · have := fStar_strictAntiOn rhoStar_mem ⟨by norm_num, by norm_num⟩ hlt
      linarith [rhoStar_lo_ineq]
  · by_contra h; push_neg at h
    rcases eq_or_lt_of_le h with heq | hlt
    · linarith [heq ▸ rhoStar_hi_ineq]
    · have := fStar_strictAntiOn ⟨by norm_num, by norm_num⟩ rhoStar_mem hlt
      linarith [rhoStar_hi_ineq]

/-- **Explicit rational lower bound (PNP-C007):** `0.401823 < γ_∞ = (1 + ρ*) / 3`. -/
theorem gammaInf_gt : (401823 : ℝ) / 1000000 < gammaInf := by
  unfold gammaInf; linarith [rhoStar_bounds.1]

theorem rhoSing_bounds : (41 : ℝ) / 100 < rhoSing ∧ rhoSing < 42 / 100 := by
  have h0 : h3 (2 * rhoSing) - rhoSing = 0 := sub_eq_zero.mpr rhoSing_eq
  constructor
  · by_contra h; push_neg at h
    rcases eq_or_lt_of_le h with heq | hlt
    · linarith [heq ▸ rhoSing_lo_ineq]
    · have := fSing_strictAntiOn rhoSing_mem ⟨by norm_num, by norm_num⟩ hlt
      linarith [rhoSing_lo_ineq]
  · by_contra h; push_neg at h
    rcases eq_or_lt_of_le h with heq | hlt
    · linarith [heq ▸ rhoSing_hi_ineq]
    · have := fSing_strictAntiOn ⟨by norm_num, by norm_num⟩ rhoSing_mem hlt
      linarith [rhoSing_hi_ineq]

theorem gammaInf_lt_rhoSing : gammaInf < rhoSing := by
  unfold gammaInf; linarith [rhoStar_bounds.2, rhoSing_bounds.1]

/-- Elementary maximum-term binomial lower bound:
    `n · h₃(k / n) - log₃(n + 1) ≤ log₃ C(n, k)` for all `0 < k < n`. -/
private theorem log3_choose_ge {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (n : ℝ) * h3 ((k : ℝ) / n) - Real.log ((n : ℝ) + 1) / Real.log 3 ≤
      Real.log (n.choose k : ℝ) / Real.log 3 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a : ℝ := (k : ℝ) / n
  have ha0 : 0 < a := div_pos (by exact_mod_cast hk0) hn
  have ha1 : a < 1 := (div_lt_one hn).mpr (by exact_mod_cast hkn)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let term : ℕ → ℝ := fun j => (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - j)
  have hstep_le : ∀ j < k, term j ≤ term (j + 1) := by
    intro j hj
    have hrec : (n.choose (j + 1) : ℝ) * (j + 1 : ℝ) = (n.choose j : ℝ) * (n - j : ℝ) := by
      have hN := Nat.choose_succ_right_eq n j
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub (by omega)
      rw [← hcast]; exact_mod_cast hN
    have hpow1 : a ^ (j + 1) = a ^ j * a := pow_succ a j
    have hpow2 : (1 - a) ^ (n - j) = (1 - a) ^ (n - (j + 1)) * (1 - a) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
    simp only [term, hpow1, hpow2]
    have hratio : (j + 1 : ℝ) * (1 - a) ≤ (n - j : ℝ) * a := by
      have hjk : (j + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      simp only [a]; field_simp [hn.ne']; nlinarith
    have hpos : 0 ≤ (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - (j + 1)) := by positivity
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    apply le_of_mul_le_mul_right _ hj1
    calc (n.choose j : ℝ) * a ^ j * ((1 - a) ^ (n - (j + 1)) * (1 - a)) * (j + 1)
        = (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - (j + 1)) * ((j + 1) * (1 - a)) := by ring
      _ ≤ (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - (j + 1)) * ((n - j) * a) := by gcongr
      _ = ((n.choose j : ℝ) * (n - j)) * (a ^ j * a * (1 - a) ^ (n - (j + 1))) := by ring
      _ = (n.choose (j + 1) : ℝ) * (a ^ j * a) * (1 - a) ^ (n - (j + 1)) * (j + 1) := by rw [← hrec]; ring
  have hstep_ge : ∀ j, k ≤ j → j < n → term (j + 1) ≤ term j := by
    intro j hkj hjn
    have hrec : (n.choose (j + 1) : ℝ) * (j + 1 : ℝ) = (n.choose j : ℝ) * (n - j : ℝ) := by
      have hN := Nat.choose_succ_right_eq n j
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub (by omega)
      rw [← hcast]; exact_mod_cast hN
    have hpow1 : a ^ (j + 1) = a ^ j * a := pow_succ a j
    have hpow2 : (1 - a) ^ (n - j) = (1 - a) ^ (n - (j + 1)) * (1 - a) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
    simp only [term, hpow1, hpow2]
    have hratio : (n - j : ℝ) * a ≤ (j + 1 : ℝ) * (1 - a) := by
      have hjk : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      simp only [a]; field_simp [hn.ne']; nlinarith
    have hpos : 0 ≤ (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - (j + 1)) := by positivity
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    apply le_of_mul_le_mul_right _ hj1
    calc (n.choose (j + 1) : ℝ) * (a ^ j * a) * (1 - a) ^ (n - (j + 1)) * (j + 1)
        = ((n.choose (j + 1) : ℝ) * (j + 1)) * (a ^ j * a * (1 - a) ^ (n - (j + 1))) := by ring
      _ = (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - (j + 1)) * ((n - j) * a) := by rw [hrec]; ring
      _ ≤ (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - (j + 1)) * ((j + 1) * (1 - a)) := by gcongr
      _ = _ := by ring
  have hmax : ∀ j ∈ Finset.range (n + 1), term j ≤ term k := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_total j k with hle | hge
    · have hdown : ∀ d, d ≤ k → term (k - d) ≤ term k := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 : term (k - (d + 1)) ≤ term (k - (d + 1) + 1) := hstep_le _ (by omega)
          rw [show k - (d + 1) + 1 = k - d by omega] at h1
          exact le_trans h1 (ih (by omega))
      simpa [Nat.sub_sub_self hle] using hdown (k - j) (Nat.sub_le k j)
    · have hup : ∀ d, k + d ≤ n → term (k + d) ≤ term k := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          rw [← Nat.add_assoc]
          exact le_trans (hstep_ge (k + d) (by omega) (by omega)) (ih (by omega))
      simpa [Nat.add_sub_of_le hge] using hup (j - k) (by omega)
  have hsum1 : (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), term j := by
    have := add_pow a (1 - a) n
    rw [add_sub_cancel, one_pow] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => by simp [term]; ring
  have h1le : (1 : ℝ) ≤ ((n : ℝ) + 1) * term k := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), term j := hsum1
      _ ≤ ∑ _j ∈ Finset.range (n + 1), term k := Finset.sum_le_sum hmax
      _ = ((n : ℝ) + 1) * term k := by simp [Finset.sum_const]
  have hlog := Real.log_le_log zero_lt_one h1le
  have hch_pos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hch_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - a) := by
    have : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
    rw [this]; simp only [a]; field_simp [hn.ne']
  have hk_eq : (k : ℝ) = (n : ℝ) * a := by simp only [a]; field_simp [hn.ne']
  rw [hk_eq, hnk] at hlog
  unfold h3
  rw [show (n : ℝ) * (-(a * Real.log a + (1 - a) * Real.log (1 - a)) / Real.log 3) -
      Real.log ((n : ℝ) + 1) / Real.log 3 =
    (-((n : ℝ) * a * Real.log a + (n : ℝ) * (1 - a) * Real.log (1 - a)) - Real.log ((n : ℝ) + 1)) /
      Real.log 3 by ring]
  exact div_le_div_of_nonneg_right (by linarith) log3_pos.le

/-- Elementary Chernoff upper bound on the binomial tail of `LB t s h` for any `z ≥ 1`. -/
theorem LB_tail_chernoff (t s h : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (∑ w₁ ∈ Finset.range (t + 1), ∑ w₂ ∈ Finset.range (s + 1),
      if 2 * h + 1 ≤ w₁ + w₂ then (t.choose w₁ * s.choose w₂ * 3 ^ (t - w₁) : ℝ) else 0) ≤
    z ^ (-(2 * h : ℤ)) * (3 + z) ^ t * (1 + z) ^ s := by
  have hzpos : 0 < z := by linarith
  have hsum : (∑ w₁ ∈ Finset.range (t + 1), ∑ w₂ ∈ Finset.range (s + 1),
      (t.choose w₁ * s.choose w₂ * 3 ^ (t - w₁) : ℝ) * z ^ (w₁ + w₂)) =
      (3 + z) ^ t * (1 + z) ^ s := by
    rw [add_comm 3 z, add_comm 1 z, add_pow z 3 t, add_pow z 1 s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => by rw [pow_add, one_pow, mul_one]; ring
  rw [show (-(2 * h : ℤ)) = -((2 * h : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
    show (z ^ (2 * h))⁻¹ * (3 + z) ^ t * (1 + z) ^ s = ((3 + z) ^ t * (1 + z) ^ s) / z ^ (2 * h) by ring,
    le_div_iff₀ (by positivity), Finset.sum_mul, ← hsum]
  refine Finset.sum_le_sum fun w₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w₂ _ => ?_
  split_ifs with hc
  · have hp : z ^ (2 * h) ≤ z ^ (w₁ + w₂) := pow_le_pow_right₀ hz (by omega)
    gcongr
  · rw [zero_mul]; positivity

private theorem h3_mono_le_half {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    h3 x ≤ h3 y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope h3
      (fun z => Real.log ((1 - z) / z) / Real.log 3) hlt
      (continuousOn_h3.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz => hasDerivAt_h3 (by linarith [hz.1]) (by linarith [hz.2]))
    have hrat : (1 : ℝ) ≤ (1 - ξ) / ξ := by rw [le_div_iff₀ (by linarith [hξ.1])]; linarith [hξ.2]
    have hnn : 0 ≤ Real.log ((1 - ξ) / ξ) / Real.log 3 := div_nonneg (Real.log_nonneg hrat) log3_pos.le
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hd
    have hdiff : 0 ≤ h3 y - h3 x := by rw [← hd]; exact mul_nonneg hnn (sub_nonneg.mpr hxy)
    linarith

private theorem h3_lip3_le_nine_tenths {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy : y ≤ 9 / 10) :
    h3 x - 3 * (y - x) ≤ h3 y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope h3
      (fun z => Real.log ((1 - z) / z) / Real.log 3) hlt
      (continuousOn_h3.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz => hasDerivAt_h3 (by linarith [hz.1]) (by linarith [hz.2]))
    have hrat : (1 : ℝ) / 27 ≤ (1 - ξ) / ξ := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hξ.1])]; linarith [hξ.2]
    have hlog_ge : -3 * Real.log 3 ≤ Real.log ((1 - ξ) / ξ) := by
      rw [show -3 * Real.log 3 = Real.log (1 / 27) by
        rw [one_div, Real.log_inv, show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) hrat
    have hdiv_ge : -3 ≤ Real.log ((1 - ξ) / ξ) / Real.log 3 := (le_div_iff₀ log3_pos).mpr hlog_ge
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hd
    have hdiff := mul_le_mul_of_nonneg_right hdiv_ge (sub_nonneg.mpr hxy)
    linarith

set_option maxHeartbeats 400000 in
/-- Uniform Case-1 / Case-2 lower bound on `log₃ LB(t, s, h)` across ALL `(t, s, h)` with
    `3t + s ≥ 1` (handling the finite strips `0 ≤ t < 100` and `0 ≤ s < 50` explicitly). -/
theorem uniform_log3_LB_ge :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ t s h : ℕ, 1 ≤ 3 * t + s →
      3 * gammaInf * (t : ℝ) + rhoSing * (s : ℝ)
        - 2 * Real.log ((3 * t + s : ℝ) + 1) / Real.log 3 - K₀ ≤
        Real.log (LB t s h : ℝ) / Real.log 3 := by
  set a₁ := 2 * rhoStar
  set a₂ := 2 * rhoSing
  have ha₁_lo : (41 : ℝ) / 100 < a₁ := by simp only [a₁]; linarith [rhoStar_bounds.1]
  have ha₁_hi : a₁ < 42 / 100 := by simp only [a₁]; linarith [rhoStar_bounds.2]
  have ha₂_lo : (82 : ℝ) / 100 < a₂ := by simp only [a₂]; linarith [rhoSing_bounds.1]
  have ha₂_hi : a₂ < 84 / 100 := by simp only [a₂]; linarith [rhoSing_bounds.2]
  -- Lipschitz slope bounds for `g₁(a) = h₃(a) + 1 - a` on `[a₁, 0.5]` and `h₃(b)` on `[a₂, 0.9]`
  set c₁ : ℝ := 2
  set c₂ : ℝ := 3
  set K₀ : ℝ := max (3 * gammaInf * 100) c₁ + max (rhoSing * 50) c₂
  have hK₀_nn : 0 ≤ K₀ := add_nonneg (le_trans (by norm_num [c₁]) (le_max_right _ _))
    (le_trans (by norm_num [c₂]) (le_max_right _ _))
  refine ⟨K₀, hK₀_nn, fun t s h hm => ?_⟩
  have hLB_pos : (0 : ℝ) < (LB t s h : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (by decide : 0 < 3) (t + h)) (Nat.le_add_right _ _)
  have hlogm_nn : 0 ≤ Real.log ((3 * t + s : ℝ) + 1) / Real.log 3 :=
    div_nonneg (Real.log_nonneg (by linarith)) log3_pos.le
  by_cases hcase : rhoStar * (t : ℝ) + rhoSing * (s : ℝ) ≤ (h : ℝ)
  · -- Case 1: `h ≥ ρ* t + ρ_sing s` — dominated by the `3^{t + h}` Poisson leaf term
    have hpow : (3 : ℝ) ^ (t + h) ≤ (LB t s h : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hdiv : (t : ℝ) + (h : ℝ) ≤ Real.log (LB t s h : ℝ) / Real.log 3 :=
      (le_div_iff₀ log3_pos).mpr (by linarith)
    have hgt : 3 * gammaInf * (t : ℝ) = (t : ℝ) + rhoStar * (t : ℝ) := by unfold gammaInf; ring
    have hlog2 : 0 ≤ 2 * Real.log (3 * (t : ℝ) + (s : ℝ) + 1) / Real.log 3 := by
      rw [mul_div_assoc]; linarith
    linarith [hK₀_nn, hlog2, hdiv, hcase, hgt]
  · -- Case 2: `h < ρ* t + ρ_sing s` — single tail term `(w₁, w₂) = (⌈a₁ t⌉₊, ⌈a₂ s⌉₊)`
    push Not at hcase
    set w₁ := Nat.ceil (a₁ * (t : ℝ))
    set w₂ := Nat.ceil (a₂ * (s : ℝ))
    have hw₁_ge : a₁ * (t : ℝ) ≤ (w₁ : ℝ) := Nat.le_ceil _
    have hw₂_ge : a₂ * (s : ℝ) ≤ (w₂ : ℝ) := Nat.le_ceil _
    have hw₁_le_t : w₁ ≤ t := Nat.ceil_le.mpr (by nlinarith)
    have hw₂_le_s : w₂ ≤ s := Nat.ceil_le.mpr (by nlinarith)
    have hsum_gt : 2 * (h : ℝ) < (w₁ : ℝ) + (w₂ : ℝ) := by simp only [a₁, a₂] at hw₁_ge hw₂_ge; linarith
    have hsum_ge : 2 * h + 1 ≤ w₁ + w₂ := by
      have : 2 * h < w₁ + w₂ := by exact_mod_cast hsum_gt
      omega
    have hsingle : (t.choose w₁ * 3 ^ (t - w₁)) * s.choose w₂ ≤ LB t s h := by
      refine le_trans ?_ (Nat.le_add_left _ (3 ^ (t + h)))
      have h1 := Finset.single_le_sum (s := Finset.range (t + 1)) (a := w₁)
        (f := fun i => ∑ j ∈ Finset.range (s + 1),
          if 2 * h + 1 ≤ i + j then t.choose i * s.choose j * 3 ^ (t - i) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have h2 := Finset.single_le_sum (s := Finset.range (s + 1)) (a := w₂)
        (f := fun j => if 2 * h + 1 ≤ w₁ + j then t.choose w₁ * s.choose j * 3 ^ (t - w₁) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      simp only [hsum_ge, ↓reduceIte] at h2
      calc _ = t.choose w₁ * s.choose w₂ * 3 ^ (t - w₁) := by ring
        _ ≤ _ := le_trans h2 h1
    have ht_pos : (0 : ℝ) < (t.choose w₁ * 3 ^ (t - w₁) : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hw₁_le_t) (by positivity)
    have hs_pos : (0 : ℝ) < (s.choose w₂ : ℕ) := by exact_mod_cast Nat.choose_pos hw₂_le_s
    have hsplit_log : Real.log ((t.choose w₁ * 3 ^ (t - w₁) : ℕ) : ℝ) / Real.log 3 +
        Real.log (s.choose w₂ : ℝ) / Real.log 3 ≤ Real.log (LB t s h : ℝ) / Real.log 3 := by
      rw [← add_div, ← Real.log_mul ht_pos.ne' hs_pos.ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos ht_pos hs_pos) (by exact_mod_cast hsingle))
        log3_pos.le
    -- Triple factor lower bound (split at `t < 100` vs `t ≥ 100`)
    have hT_bd : 3 * gammaInf * (t : ℝ) - Real.log ((3 * t + s : ℝ) + 1) / Real.log 3 -
        max (3 * gammaInf * 100) c₁ ≤ Real.log ((t.choose w₁ * 3 ^ (t - w₁) : ℕ) : ℝ) / Real.log 3 := by
      by_cases ht100 : t < 100
      · have hge1 : (1 : ℝ) ≤ (t.choose w₁ * 3 ^ (t - w₁) : ℕ) := by
          exact_mod_cast Nat.mul_pos (Nat.choose_pos hw₁_le_t) (by positivity)
        have hln0 : 0 ≤ Real.log ((t.choose w₁ * 3 ^ (t - w₁) : ℕ) : ℝ) / Real.log 3 :=
          div_nonneg (Real.log_nonneg hge1) log3_pos.le
        have htR : (t : ℝ) ≤ 100 := by exact_mod_cast ht100.le
        have hg_nn : 0 ≤ gammaInf := by linarith [gammaInf_gt]
        have hlemax : 3 * gammaInf * 100 ≤ max (3 * gammaInf * 100) c₁ := le_max_left _ _
        nlinarith
      · push_neg at ht100
        have htR : (100 : ℝ) ≤ t := by exact_mod_cast ht100
        have hw₁_lt : (w₁ : ℝ) < a₁ * t + 1 := Nat.ceil_lt_add_one (by positivity)
        have hw₁_pos : 0 < w₁ := Nat.ceil_pos.mpr (by nlinarith)
        have hw₁_ltn : w₁ < t := by exact_mod_cast (show (w₁ : ℝ) < t by nlinarith)
        set a : ℝ := (w₁ : ℝ) / t
        have ha_ge : a₁ ≤ a := (le_div_iff₀ (by linarith)).mpr hw₁_ge
        have ha_le : a ≤ a₁ + 1 / t := by rw [div_le_iff₀ (by linarith)]; field_simp; linarith
        have ha_half : a ≤ 1 / 2 := by nlinarith [show (1 : ℝ) / t ≤ 1 / 100 by exact one_div_le_one_div_of_le (by norm_num) htR]
        have hch := log3_choose_ge hw₁_pos hw₁_ltn
        have hcast_t : Real.log ((t.choose w₁ * 3 ^ (t - w₁) : ℕ) : ℝ) / Real.log 3 =
            Real.log (t.choose w₁ : ℝ) / Real.log 3 + ((t : ℝ) - w₁) := by
          push_cast
          rw [Real.log_mul (by exact_mod_cast (Nat.choose_pos hw₁_le_t).ne') (by positivity),
            Real.log_pow, add_div, mul_div_cancel_right₀ _ log3_pos.ne', Nat.cast_sub hw₁_le_t]
        have hta : (t : ℝ) * a = (w₁ : ℝ) := mul_div_cancel₀ _ (by linarith)
        have hta1 : (t : ℝ) * (a - a₁) ≤ 1 := by linarith
        have hlogt : Real.log ((t : ℝ) + 1) / Real.log 3 ≤ Real.log ((3 * t + s : ℝ) + 1) / Real.log 3 :=
          div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) log3_pos.le
        have hbase : h3 a₁ + 1 - a₁ = 3 * gammaInf := by
          unfold gammaInf; simp only [a₁, rhoStar_eq]; ring
        have hcalc : 3 * gammaInf * (t : ℝ) - 1 ≤ (t : ℝ) * h3 a + ((t : ℝ) - w₁) := by
          have hmono : h3 a₁ ≤ h3 a := h3_mono_le_half (by linarith) ha_ge ha_half
          have ht_nn : (0 : ℝ) ≤ t := by linarith
          have htm : (t : ℝ) * h3 a₁ ≤ (t : ℝ) * h3 a := mul_le_mul_of_nonneg_left hmono ht_nn
          have hbg : 3 * gammaInf * (t : ℝ) = (t : ℝ) * h3 a₁ + (t : ℝ) - (t : ℝ) * a₁ := by rw [← hbase]; ring
          linarith [hbg, htm, hta, hta1]
        have hc1 : (1 : ℝ) ≤ max (3 * gammaInf * 100) c₁ := le_trans (by norm_num [c₁]) (le_max_right _ _)
        have hch' : (t : ℝ) * h3 a - Real.log ((t : ℝ) + 1) / Real.log 3 ≤ Real.log (t.choose w₁ : ℝ) / Real.log 3 := hch
        rw [hcast_t]; linarith [hcalc, hc1, hch', hlogt]
    -- Singleton factor lower bound (split at `s < 50` vs `s ≥ 50`)
    have hS_bd : rhoSing * (s : ℝ) - Real.log ((3 * t + s : ℝ) + 1) / Real.log 3 -
        max (rhoSing * 50) c₂ ≤ Real.log (s.choose w₂ : ℝ) / Real.log 3 := by
      by_cases hs50 : s < 50
      · have hln0 : 0 ≤ Real.log (s.choose w₂ : ℝ) / Real.log 3 :=
          div_nonneg (Real.log_natCast_nonneg _) log3_pos.le
        have hsR : (s : ℝ) ≤ 50 := by exact_mod_cast hs50.le
        have hsr_nn : 0 ≤ rhoSing := by linarith [rhoSing_bounds.1]
        have hlemax : rhoSing * 50 ≤ max (rhoSing * 50) c₂ := le_max_left _ _
        nlinarith
      · push Not at hs50
        have hsR : (50 : ℝ) ≤ s := by exact_mod_cast hs50
        have hw₂_lt : (w₂ : ℝ) < a₂ * s + 1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith))
        have hw₂_pos : 0 < w₂ := Nat.ceil_pos.mpr (mul_pos (by linarith) (by linarith))
        have hw₂_ltn : w₂ < s := by
          have h84 : a₂ * (s : ℝ) ≤ (42 / 50 : ℝ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [ha₂_hi]) (by linarith)
          exact Nat.cast_lt.mp (lt_trans hw₂_lt (by linarith [hsR, h84]))
        set b : ℝ := (w₂ : ℝ) / s
        have hb_ge : a₂ ≤ b := (le_div_iff₀ (by linarith)).mpr hw₂_ge
        have hb_9 : b ≤ 9 / 10 := by
          rw [div_le_iff₀ (by linarith)]
          have h84 : a₂ * (s : ℝ) ≤ (84 / 100 : ℝ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right ha₂_hi.le (by linarith)
          linarith [hsR, hw₂_lt, h84]
        have hmvt : h3 a₂ - 3 * (b - a₂) ≤ h3 b := h3_lip3_le_nine_tenths (by linarith) hb_ge hb_9
        have hch := log3_choose_ge hw₂_pos hw₂_ltn
        have hsb : (s : ℝ) * b = (w₂ : ℝ) := mul_div_cancel₀ _ (by linarith)
        have hsba : (s : ℝ) * (b - a₂) ≤ 1 := by linarith
        have hlogs : Real.log ((s : ℝ) + 1) / Real.log 3 ≤ Real.log ((3 * t + s : ℝ) + 1) / Real.log 3 :=
          div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) log3_pos.le
        have hlemax : (3 : ℝ) ≤ max (rhoSing * 50) c₂ := le_max_right _ _
        simp only [a₂, rhoSing_eq] at hmvt
        have hs_mul : rhoSing * (s : ℝ) - 3 ≤ (s : ℝ) * h3 b := by
          have hs_nn : (0 : ℝ) ≤ s := by linarith
          have h1 := mul_le_mul_of_nonneg_left hmvt hs_nn
          linarith [h1, hsba]
        have hch' : (s : ℝ) * h3 b - Real.log ((s : ℝ) + 1) / Real.log 3 ≤ Real.log (s.choose w₂ : ℝ) / Real.log 3 := hch
        linarith [hch', hlogs, hlemax, hs_mul]
    have hl2 : 2 * Real.log (3 * (t : ℝ) + (s : ℝ) + 1) / Real.log 3 =
        Real.log (3 * (t : ℝ) + (s : ℝ) + 1) / Real.log 3 + Real.log (3 * (t : ℝ) + (s : ℝ) + 1) / Real.log 3 := by ring
    linarith [hsplit_log, hT_bd, hS_bd, hl2]

/-- Minimum per-copy base-3 exponent of `LB t s h` over `0 ≤ h ≤ t + s` for fixed `(t, s)`. -/
noncomputable def minExpAt (t s : ℕ) : ℝ :=
  let m := 3 * t + s
  if m = 0 then 0
  else (Finset.range (t + s + 1)).inf' Finset.nonempty_range_add_one
    (fun h => Real.log (LB t s h : ℝ) / ((m : ℝ) * Real.log 3))

/-- Minimum per-copy base-3 exponent of `LB t s h` across all `3t + s = m`, `0 ≤ h ≤ t + s`. -/
noncomputable def minExpLB (m : ℕ) : ℝ :=
  if m = 0 then 0
  else (Finset.range (m / 3 + 1)).inf' Finset.nonempty_range_add_one
    (fun t => minExpAt t (m - 3 * t))

theorem log_add_one_div_tendsto :
    Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 (by norm_num)
  simp only [mul_one, add_zero, zero_mul, Real.rpow_one] at h1
  have h2 : Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hcomp := h1.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [Function.comp_def] using hcomp
  refine squeeze_zero_norm' (a := fun m : ℕ => 2 * (Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1))) ?_
    (by simpa using h2.const_mul 2)
  rw [Filter.eventually_atTop]
  refine ⟨1, fun m hm => ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hln : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Matching upper bound** at `(t, s, h) = (m / 3, m % 3, ⌈ρ* t⌉₊)` via Chernoff bound. -/
theorem minExpLB_le_witness :
    ∃ C_up : ℝ, 0 ≤ C_up ∧ ∀ m : ℕ, 3 ≤ m → minExpLB m ≤ gammaInf + C_up / (m : ℝ) := by
  set a₁ := 2 * rhoStar
  have ha₁_pos : 0 < a₁ := by simp only [a₁]; linarith [rhoStar_bounds.1]
  have ha₁_lt : a₁ < 1 := by simp only [a₁]; linarith [rhoStar_bounds.2]
  set z₁ : ℝ := 3 * a₁ / (1 - a₁)
  have hz₁_gt : 1 < z₁ := by
    rw [one_lt_div (sub_pos.mpr ha₁_lt)]; simp only [a₁]; linarith [rhoStar_bounds.1]
  have hz₁_id : Real.log (3 + z₁) - a₁ * Real.log z₁ = (1 + rhoStar) * Real.log 3 := by
    have h3z : 3 + z₁ = 3 / (1 - a₁) := by simp only [z₁]; field_simp [(sub_pos.mpr ha₁_lt).ne']; ring
    rw [h3z, Real.log_div (by norm_num) (sub_pos.mpr ha₁_lt).ne',
      show z₁ = (3 * a₁) / (1 - a₁) from rfl,
      Real.log_div (by positivity) (sub_pos.mpr ha₁_lt).ne',
      Real.log_mul (by norm_num) ha₁_pos.ne']
    have heq := rhoStar_eq
    unfold h3 at heq
    rw [div_eq_iff log3_pos.ne'] at heq
    simp only [a₁] at *
    linarith
  set K : ℝ := 3 + (1 + z₁) ^ 2
  have hK_ge : 1 ≤ K := by nlinarith
  set C_up : ℝ := Real.log K / Real.log 3
  refine ⟨C_up, div_nonneg (Real.log_nonneg hK_ge) log3_pos.le, fun m hm => ?_⟩
  set t := m / 3
  set s := m % 3
  have hm_eq : 3 * t + s = m := Nat.div_add_mod m 3
  have hs_le : s ≤ 2 := by omega
  set h := Nat.ceil (rhoStar * (t : ℝ))
  have hh_le : h ≤ t := Nat.ceil_le.mpr (by nlinarith [rhoStar_bounds.2])
  have hh_lt : (h : ℝ) < rhoStar * t + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith [rhoStar_bounds.1]) (Nat.cast_nonneg t))
  have h1 : minExpLB m ≤ minExpAt t s := by
    simp only [minExpLB, show m ≠ 0 by omega, ↓reduceIte]
    have hms : m - 3 * t = s := by omega
    rw [← hms]
    exact Finset.inf'_le (fun i => minExpAt i (m - 3 * i)) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  have h2 : minExpAt t s ≤ Real.log (LB t s h : ℝ) / ((m : ℝ) * Real.log 3) := by
    simp only [minExpAt, hm_eq, show m ≠ 0 by omega, ↓reduceIte]
    exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  have hch := LB_tail_chernoff t s h hz₁_gt.le
  have hLB_le : (LB t s h : ℝ) ≤ K * Real.exp ((t : ℝ) * (1 + rhoStar) * Real.log 3) := by
    have hcast : (LB t s h : ℝ) = (3 : ℝ) ^ (t + h) +
        ∑ w₁ ∈ Finset.range (t + 1), ∑ w₂ ∈ Finset.range (s + 1),
          if 2 * h + 1 ≤ w₁ + w₂ then (t.choose w₁ * s.choose w₂ * 3 ^ (t - w₁) : ℝ) else 0 := by
      unfold LB; push_cast
      refine congrArg _ (Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_)
      split_ifs <;> simp
    have ht1 : (3 : ℝ) ^ (t + h) ≤ 3 * Real.exp ((t : ℝ) * (1 + rhoStar) * Real.log 3) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (t + h)),
        ← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add, Real.log_pow]
      apply Real.exp_le_exp.mpr
      rw [Real.log_exp, Nat.cast_add, show Real.log (3 : ℝ) + (t : ℝ) * (1 + rhoStar) * Real.log 3 =
        ((t : ℝ) * (1 + rhoStar) + 1) * Real.log 3 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [hh_lt]) log3_pos.le
    have ht2 : z₁ ^ (-(2 * h : ℤ)) * (3 + z₁) ^ t * (1 + z₁) ^ s ≤
        (1 + z₁) ^ 2 * Real.exp ((t : ℝ) * (1 + rhoStar) * Real.log 3) := by
      have hs2 : (1 + z₁) ^ s ≤ (1 + z₁) ^ 2 := pow_le_pow_right₀ (by linarith) hs_le
      have hcore : z₁ ^ (-(2 * h : ℤ)) * (3 + z₁) ^ t ≤
          Real.exp ((t : ℝ) * (1 + rhoStar) * Real.log 3) := by
        have hp : 0 < z₁ ^ (-(2 * h : ℤ)) * (3 + z₁) ^ t := by positivity
        rw [← Real.exp_log hp]
        apply Real.exp_le_exp.mpr
        rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_pow]
        push_cast
        have h2h : a₁ * (t : ℝ) ≤ 2 * (h : ℝ) := by simp only [a₁]; linarith [Nat.le_ceil (rhoStar * t)]
        have hlz : 0 < Real.log z₁ := Real.log_pos hz₁_gt
        nlinarith [hz₁_id]
      have hcore_nn : 0 ≤ z₁ ^ (-(2 * h : ℤ)) * (3 + z₁) ^ t := by positivity
      calc z₁ ^ (-(2 * h : ℤ)) * (3 + z₁) ^ t * (1 + z₁) ^ s
          ≤ z₁ ^ (-(2 * h : ℤ)) * (3 + z₁) ^ t * (1 + z₁) ^ 2 := by gcongr
        _ ≤ Real.exp ((t : ℝ) * (1 + rhoStar) * Real.log 3) * (1 + z₁) ^ 2 := by gcongr
        _ = (1 + z₁) ^ 2 * Real.exp ((t : ℝ) * (1 + rhoStar) * Real.log 3) := mul_comm _ _
    linarith
  have hLB_pos : (0 : ℝ) < (LB t s h : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (by decide : 0 < 3) (t + h)) (Nat.le_add_right _ _)
  have hlog := Real.log_le_log hLB_pos hLB_le
  rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht3 : 3 * (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 * t ≤ m)
  refine le_trans (le_trans h1 h2) ?_
  rw [div_le_iff₀ (mul_pos hmR log3_pos)]
  have hsimp : (gammaInf + C_up / (m : ℝ)) * ((m : ℝ) * Real.log 3) =
      gammaInf * (m : ℝ) * Real.log 3 + Real.log K := by
    simp only [C_up]; field_simp [hmR.ne', log3_pos.ne']
  rw [hsimp]
  have hginf : (t : ℝ) * (1 + rhoStar) ≤ gammaInf * (m : ℝ) := by
    unfold gammaInf; nlinarith [rhoStar_bounds.1]
  nlinarith [log3_pos]

/-- **Proposition 3(c)(i) (exact limit across all `(t, s, h)`):** `minExpLB m → γ_∞`. -/
theorem minExpLB_tendsto_gammaInf : Filter.Tendsto minExpLB Filter.atTop (nhds gammaInf) := by
  obtain ⟨K₀, hK₀, hlo⟩ := uniform_log3_LB_ge
  obtain ⟨C_up, hCup, hhi⟩ := minExpLB_le_witness
  have hlow_t : Filter.Tendsto (fun m : ℕ =>
      gammaInf - 2 * (Real.log ((m : ℝ) + 1) / (m : ℝ)) / Real.log 3 - K₀ / (m : ℝ))
      Filter.atTop (nhds gammaInf) := by
    have := (tendsto_const_nhds (x := gammaInf)).sub
      ((log_add_one_div_tendsto.const_mul 2).div_const (Real.log 3)) |>.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := K₀))
    simpa using this
  have hhi_t : Filter.Tendsto (fun m : ℕ => gammaInf + C_up / (m : ℝ)) Filter.atTop (nhds gammaInf) := by
    simpa using (tendsto_const_nhds (x := gammaInf)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C_up))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hhi_t ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    simp only [minExpLB, show m ≠ 0 by omega, ↓reduceIte, Finset.le_inf'_iff]
    intro t ht
    set s := m - 3 * t
    have hm_eq : 3 * t + s = m := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht); omega
    simp only [minExpAt, hm_eq, show m ≠ 0 by omega, ↓reduceIte, Finset.le_inf'_iff]
    intro h _
    have hb := hlo t s h (by omega)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have htsR : (3 * t + s : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    rw [htsR] at hb
    have hginf : gammaInf * (m : ℝ) ≤ 3 * gammaInf * (t : ℝ) + rhoSing * (s : ℝ) := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hglt : gammaInf < rhoSing := gammaInf_lt_rhoSing
      rw [← htsR]
      nlinarith
    rw [show Real.log (LB t s h : ℝ) / ((m : ℝ) * Real.log 3) =
      (Real.log (LB t s h : ℝ) / Real.log 3) / (m : ℝ) by ring, le_div_iff₀ hmR]
    have hlhs : (gammaInf - 2 * (Real.log ((m : ℝ) + 1) / (m : ℝ)) / Real.log 3 - K₀ / (m : ℝ)) * (m : ℝ) =
        gammaInf * (m : ℝ) - 2 * Real.log ((m : ℝ) + 1) / Real.log 3 - K₀ := by
      field_simp [hmR.ne']
    linarith [hlhs, hginf, hb]
  · rw [Filter.eventually_atTop]
    exact ⟨3, hhi⟩

/-- **Proposition 3(c)(i) (`Filter.liminf = γ_∞`).** -/
theorem minExpLB_liminf_eq_gammaInf : Filter.liminf minExpLB Filter.atTop = gammaInf :=
  minExpLB_tendsto_gammaInf.liminf_eq

/-- Mixed-regime asymptotic exponent `γ_mixed(u) = liminf_{t → ∞} min_h log₃ LB(t, ⌊ut⌋, h) / (3t + ⌊ut⌋)`. -/
noncomputable def gammaMixed (u : ℝ) : ℝ :=
  Filter.liminf (fun t : ℕ => minExpAt t (Nat.floor (u * (t : ℝ)))) Filter.atTop

/-- **Proposition 3(c)(i) (super-additive lower bound):**
    `γ_mixed(u) ≥ (3 γ_∞ + u ρ_sing) / (3 + u)` for every `u ≥ 0`. -/
theorem gammaMixed_ge_superadditive {u : ℝ} (hu : 0 ≤ u) :
    (3 * gammaInf + u * rhoSing) / (3 + u) ≤ gammaMixed u := by
  obtain ⟨K₀, hK₀, hlo⟩ := uniform_log3_LB_ge
  let low : ℕ → ℝ := fun t =>
    let s := Nat.floor (u * (t : ℝ))
    let m : ℝ := (3 * t + s : ℝ)
    (3 * gammaInf * t + rhoSing * s - 2 * Real.log (m + 1) / Real.log 3 - K₀) / m
  have hlow_tend : Filter.Tendsto low Filter.atTop (nhds ((3 * gammaInf + u * rhoSing) / (3 + u))) := by
    have hst : Filter.Tendsto (fun t : ℕ => (Nat.floor (u * (t : ℝ)) : ℝ) / (t : ℝ))
        Filter.atTop (nhds u) := by
      refine squeeze_zero_norm' (a := fun t : ℕ => (1 : ℝ) / (t : ℝ)) (f := fun t : ℕ => (Nat.floor (u * (t : ℝ)) : ℝ) / (t : ℝ) - u) ?_
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))) |> fun h => by
          simpa using h.add_const u
      rw [Filter.eventually_atTop]
      refine ⟨1, fun t ht => ?_⟩
      have htR : (0 : ℝ) < t := by exact_mod_cast ht
      have h1 : (Nat.floor (u * t) : ℝ) ≤ u * t := Nat.floor_le (by positivity)
      have h2 : u * t - 1 < (Nat.floor (u * t) : ℝ) := Nat.sub_one_lt_floor _
      dsimp only
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [show -(1 / (t : ℝ)) = (-1 : ℝ) / (t : ℝ) by ring, le_sub_iff_add_le,
          show (-1 : ℝ) / (t : ℝ) + u = (u * (t : ℝ) - 1) / (t : ℝ) by field_simp [htR.ne']; ring]
        exact div_le_div_of_nonneg_right h2.le htR.le
      · rw [sub_le_iff_le_add]
        exact le_trans ((div_le_iff₀ htR).mpr h1) (by linarith [div_nonneg zero_le_one htR.le])
    have hm_div : Filter.Tendsto (fun t : ℕ => (3 * (t : ℝ) + (Nat.floor (u * t) : ℝ)) / (t : ℝ))
        Filter.atTop (nhds (3 + u)) := by
      have := (tendsto_const_nhds (x := (3 : ℝ))).add hst
      refine this.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => by
        have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only; field_simp [htR]⟩)
    have hm_top : Filter.Tendsto (fun t : ℕ => 3 * t + Nat.floor (u * (t : ℝ))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun t ht => by omega⟩
    have hlog_m : Filter.Tendsto (fun t : ℕ =>
        let m := 3 * t + Nat.floor (u * (t : ℝ))
        Real.log ((m : ℝ) + 1) / (m : ℝ)) Filter.atTop (nhds 0) :=
      log_add_one_div_tendsto.comp hm_top
    have hnum_div : Filter.Tendsto (fun t : ℕ =>
        (3 * gammaInf * (t : ℝ) + rhoSing * (Nat.floor (u * t) : ℝ)) / (t : ℝ))
        Filter.atTop (nhds (3 * gammaInf + u * rhoSing)) := by
      have := (tendsto_const_nhds (x := 3 * gammaInf)).add (hst.const_mul rhoSing)
      rw [mul_comm rhoSing u] at this
      refine this.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => by
        have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only; field_simp [htR]⟩)
    have hratio := hnum_div.div hm_div (by linarith)
    have hK_m : Filter.Tendsto (fun t : ℕ => K₀ / (3 * (t : ℝ) + (Nat.floor (u * t) : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm_top).congr
        (fun t => by simp [Function.comp_def]))
    have htot : Filter.Tendsto (fun t : ℕ =>
        (3 * gammaInf * (t : ℝ) + rhoSing * (Nat.floor (u * t) : ℝ)) / (t : ℝ) /
          ((3 * (t : ℝ) + (Nat.floor (u * t) : ℝ)) / (t : ℝ)) -
        2 * (Real.log ((3 * t + Nat.floor (u * (t : ℝ)) : ℕ) + 1) / (3 * t + Nat.floor (u * (t : ℝ)) : ℕ)) / Real.log 3 -
        K₀ / (3 * (t : ℝ) + (Nat.floor (u * t) : ℝ)))
        Filter.atTop (nhds ((3 * gammaInf + u * rhoSing) / (3 + u))) := by
      simpa using (hratio.sub ((hlog_m.const_mul 2).div_const (Real.log 3))).sub hK_m
    refine htot.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [low, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [htR]
  rw [← hlow_tend.liminf_eq]
  apply Filter.liminf_le_liminf
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun t ht => ?_⟩
    set s := Nat.floor (u * (t : ℝ))
    have hm1 : 1 ≤ 3 * t + s := by omega
    simp only [minExpAt, show 3 * t + s ≠ 0 by omega, ↓reduceIte, Finset.le_inf'_iff, low]
    intro h _
    have hb := hlo t s h hm1
    have hmR : (0 : ℝ) < (3 * t + s : ℝ) := by exact_mod_cast hm1
    have hcast_m : ((3 * t + s : ℕ) : ℝ) = 3 * (t : ℝ) + (s : ℝ) := by push_cast; rfl
    have hdiv_eq : Real.log (LB t s h : ℝ) / ((3 * (t : ℝ) + (s : ℝ)) * Real.log 3) =
        (Real.log (LB t s h : ℝ) / Real.log 3) / (3 * (t : ℝ) + (s : ℝ)) := by
      rw [div_div, mul_comm (Real.log 3)]
    rw [hcast_m, hdiv_eq]
    exact div_le_div_of_nonneg_right hb hmR.le
  · exact hlow_tend.isBoundedUnder_ge
  · refine (Filter.isBoundedUnder_of (⟨(1 : ℝ), fun t => ?_⟩ : ∃ b : ℝ, ∀ t : ℕ, minExpAt t ⌊u * (t : ℝ)⌋₊ ≤ b)).isCoboundedUnder_ge
    by_cases ht0 : t = 0
    · subst ht0; simp [minExpAt]
    · set s := Nat.floor (u * (t : ℝ))
      set m := 3 * t + s
      simp only [minExpAt]
      rw [if_neg (show 3 * t + s ≠ 0 by omega)]
      refine le_trans (Finset.inf'_le (fun h => Real.log (LB t s h : ℝ) / ((3 * t + s : ℕ) * Real.log 3))
        (show t + s ∈ Finset.range (t + s + 1) from Finset.mem_range.mpr (by omega))) ?_
      have hLB_top : LB t s (t + s) = 3 ^ (2 * t + s) := by
        unfold LB
        have hz : ∑ w₁ ∈ Finset.range (t + 1), ∑ w₂ ∈ Finset.range (s + 1),
            (if 2 * (t + s) + 1 ≤ w₁ + w₂ then t.choose w₁ * s.choose w₂ * 3 ^ (t - w₁) else 0) = 0 :=
          Finset.sum_eq_zero fun w₁ hw₁ => Finset.sum_eq_zero fun w₂ hw₂ => by
            rw [if_neg]; have := Finset.mem_range.mp hw₁; have := Finset.mem_range.mp hw₂; omega
        rw [hz, add_zero, show t + (t + s) = 2 * t + s by omega]
      rw [hLB_top, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        show ((2 * t + s : ℕ) : ℝ) * Real.log 3 / ((m : ℝ) * Real.log 3) = ((2 * t + s : ℕ) : ℝ) / m by
          field_simp [log3_pos.ne']]
      rw [div_le_one (by exact_mod_cast (by omega : 0 < m))]
      exact_mod_cast (by omega : 2 * t + s ≤ m)

set_option maxHeartbeats 400000 in
/-- **Strictness of the Legendre mixed saddle for all `u > 0` (`FIX-C007-5`):**
    There exists a unique `z* > 1` solving the saddle equation
    `log₃(3 + z) + u log₃(1 + z) - ψ(z) log₃ z = 1 + ψ(z) / 2` where
    `ψ(z) = z / (3 + z) + u z / (1 + z)`, and `γ_saddle = (1 + ψ(z*) / 2) / (3 + u)`
    strictly exceeds `(3 γ_∞ + u ρ_sing) / (3 + u)`. -/
theorem exists_mixed_saddle_strict {u : ℝ} (hu : 0 < u) :
    ∃ z : ℝ, 1 < z ∧
      let r := (z / (3 + z) + u * z / (1 + z)) / 2
      Real.log (3 + z) / Real.log 3 + u * Real.log (1 + z) / Real.log 3
        - 2 * r * Real.log z / Real.log 3 = 1 + r ∧
      (3 * gammaInf + u * rhoSing) / (3 + u) < (1 + r) / (3 + u) := by
  set a₁ := 2 * rhoStar
  set a₂ := 2 * rhoSing
  have ha₁_pos : 0 < a₁ := by simp only [a₁]; linarith [rhoStar_bounds.1]
  have ha₁_lt : a₁ < 1 := by simp only [a₁]; linarith [rhoStar_bounds.2]
  have ha₂_pos : 0 < a₂ := by simp only [a₂]; linarith [rhoSing_bounds.1]
  have ha₂_lt : a₂ < 1 := by simp only [a₂]; linarith [rhoSing_bounds.2]
  set z₁ : ℝ := 3 * a₁ / (1 - a₁)
  set z₂ : ℝ := a₂ / (1 - a₂)
  have hz₁_gt : 1 < z₁ := by
    rw [one_lt_div (sub_pos.mpr ha₁_lt)]; simp only [a₁]; linarith [rhoStar_bounds.1]
  have hz₁_lt3 : z₁ < 3 := by
    rw [div_lt_iff₀ (sub_pos.mpr ha₁_lt)]; simp only [a₁]; linarith [rhoStar_bounds.2]
  have hz₂_gt4 : 4 < z₂ := by
    rw [lt_div_iff₀ (sub_pos.mpr ha₂_lt)]; simp only [a₂]; linarith [rhoSing_bounds.1]
  have hz₁₂ : z₁ < z₂ := by linarith
  let φ₁ : ℝ → ℝ := fun z =>
    Real.log (3 + z) / Real.log 3 - (z / (3 + z)) * (Real.log z / Real.log 3 + 1 / 2) - 1
  let φ₂ : ℝ → ℝ := fun z =>
    Real.log (1 + z) / Real.log 3 - (z / (1 + z)) * (Real.log z / Real.log 3 + 1 / 2)
  have hφ₁_val : ∀ z : ℝ, 0 < z → φ₁ z = h3 (z / (3 + z)) + 1 - z / (3 + z) - 1 - z / (3 + z) / 2 := by
    intro z hz
    have h3z : 0 < 3 + z := by linarith
    have h1m : 1 - z / (3 + z) = 3 / (3 + z) := by field_simp [h3z.ne']; ring
    simp only [φ₁, h3, h1m, Real.log_div hz.ne' h3z.ne', Real.log_div (by norm_num : (3 : ℝ) ≠ 0) h3z.ne']
    field_simp [h3z.ne', log3_pos.ne']; ring
  have hφ₂_val : ∀ z : ℝ, 0 < z → φ₂ z = h3 (z / (1 + z)) - z / (1 + z) / 2 := by
    intro z hz
    have h1z : 0 < 1 + z := by linarith
    have h1m : 1 - z / (1 + z) = 1 / (1 + z) := by field_simp [h1z.ne']; ring
    simp only [φ₂, h3, h1m, Real.log_div hz.ne' h1z.ne', Real.log_div one_ne_zero h1z.ne', Real.log_one]
    field_simp [h1z.ne', log3_pos.ne']; ring
  have hφ₁_z₁ : φ₁ z₁ = 0 := by
    rw [hφ₁_val z₁ (by linarith)]
    have hz : z₁ / (3 + z₁) = a₁ := by simp only [z₁]; field_simp [(sub_pos.mpr ha₁_lt).ne']; ring
    rw [hz]; simp only [a₁, rhoStar_eq]; ring
  have hφ₂_z₂ : φ₂ z₂ = 0 := by
    rw [hφ₂_val z₂ (by linarith)]
    have hz : z₂ / (1 + z₂) = a₂ := by simp only [z₂]; field_simp [(sub_pos.mpr ha₂_lt).ne']; ring
    rw [hz]; simp only [a₂, rhoSing_eq]; ring
  have hφ₁_hd : ∀ z : ℝ, 0 < z →
      HasDerivAt φ₁ (-(3 / (3 + z) ^ 2) * (Real.log z / Real.log 3 + 1 / 2)) z := fun z hz0 => by
    have h3z : 0 < 3 + z := by linarith
    have hadd : HasDerivAt (fun x : ℝ => 3 + x) 1 z := by simpa using (hasDerivAt_const z (3 : ℝ)).add (hasDerivAt_id z)
    have d1 : HasDerivAt (fun x => Real.log (3 + x) / Real.log 3) (1 / (3 + z) / Real.log 3) z :=
      ((hadd.log h3z.ne').div_const _).congr_deriv (by ring)
    have d2 : HasDerivAt (fun x => x / (3 + x)) (3 / (3 + z) ^ 2) z :=
      ((hasDerivAt_id z).div hadd h3z.ne').congr_deriv (by dsimp only [id]; ring)
    have d3 : HasDerivAt (fun x => Real.log x / Real.log 3 + 1 / 2) (1 / z / Real.log 3) z := by
      have := ((Real.hasDerivAt_log hz0.ne').div_const (Real.log 3)).add_const (1 / 2 : ℝ)
      convert this using 1; ring
    convert (d1.sub (d2.mul d3)).sub_const (1 : ℝ) using 1
    field_simp [hz0.ne', h3z.ne', log3_pos.ne']; ring
  have hφ₂_hd : ∀ z : ℝ, 0 < z →
      HasDerivAt φ₂ (-(1 / (1 + z) ^ 2) * (Real.log z / Real.log 3 + 1 / 2)) z := fun z hz0 => by
    have h1z : 0 < 1 + z := by linarith
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by simpa using (hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)
    have d1 : HasDerivAt (fun x => Real.log (1 + x) / Real.log 3) (1 / (1 + z) / Real.log 3) z :=
      ((hadd.log h1z.ne').div_const _).congr_deriv (by ring)
    have d2 : HasDerivAt (fun x => x / (1 + x)) (1 / (1 + z) ^ 2) z :=
      ((hasDerivAt_id z).div hadd h1z.ne').congr_deriv (by dsimp only [id]; ring)
    have d3 : HasDerivAt (fun x => Real.log x / Real.log 3 + 1 / 2) (1 / z / Real.log 3) z := by
      have := ((Real.hasDerivAt_log hz0.ne').div_const (Real.log 3)).add_const (1 / 2 : ℝ)
      convert this using 1; ring
    convert d1.sub (d2.mul d3) using 1
    field_simp [hz0.ne', h1z.ne', log3_pos.ne']; ring
  have hφ₁_anti : StrictAntiOn φ₁ (Set.Ici z₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici z₁)
    · exact fun z hz => (hφ₁_hd z (by linarith [Set.mem_Ici.mp hz, hz₁_gt])).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := by linarith [Set.mem_Ioi.mp hz, hz₁_gt]
      have h3z : 0 < 3 + z := by linarith
      rw [(hφ₁_hd z hz0).deriv]
      have hlz : 0 < Real.log z := Real.log_pos (by linarith [Set.mem_Ioi.mp hz, hz₁_gt])
      have : 0 < Real.log z / Real.log 3 + 1 / 2 := by positivity
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos h3z)]
  have hφ₂_anti : StrictAntiOn φ₂ (Set.Ici z₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici z₁)
    · exact fun z hz => (hφ₂_hd z (by linarith [Set.mem_Ici.mp hz, hz₁_gt])).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := by linarith [Set.mem_Ioi.mp hz, hz₁_gt]
      have h1z : 0 < 1 + z := by linarith
      rw [(hφ₂_hd z hz0).deriv]
      have hlz : 0 < Real.log z := Real.log_pos (by linarith [Set.mem_Ioi.mp hz, hz₁_gt])
      have : 0 < Real.log z / Real.log 3 + 1 / 2 := by positivity
      nlinarith [div_pos one_pos (sq_pos_of_pos h1z)]
  let F : ℝ → ℝ := fun z => φ₁ z + u * φ₂ z
  have hFz₁ : 0 < F z₁ := by
    have h2pos : 0 < φ₂ z₁ := by rw [← hφ₂_z₂]; exact hφ₂_anti Set.left_mem_Ici hz₁₂.le hz₁₂
    simp only [F, hφ₁_z₁, zero_add]; exact mul_pos hu h2pos
  have hFz₂ : F z₂ < 0 := by
    have h1neg : φ₁ z₂ < 0 := by rw [← hφ₁_z₁]; exact hφ₁_anti Set.left_mem_Ici hz₁₂.le hz₁₂
    simp only [F, hφ₂_z₂, mul_zero, add_zero]; exact h1neg
  have hcont : ContinuousOn F (Set.Icc z₁ z₂) := fun z hz =>
    have hz0 : 0 < z := by linarith [hz.1, hz₁_gt]
    ((hφ₁_hd z hz0).continuousAt.add (continuousAt_const.mul (hφ₂_hd z hz0).continuousAt)).continuousWithinAt
  obtain ⟨z, hzIcc, hFz⟩ := intermediate_value_Icc' hz₁₂.le hcont ⟨hFz₂.le, hFz₁.le⟩
  have hzz₁ : z₁ < z := lt_of_le_of_ne hzIcc.1 (fun h => by linarith [h ▸ hFz₁])
  have hzz₂ : z < z₂ := lt_of_le_of_ne hzIcc.2 (fun h => by linarith [h ▸ hFz₂])
  refine ⟨z, by linarith, ?_, ?_⟩
  · have heq : φ₁ z + u * φ₂ z = 0 := hFz
    simp only [φ₁, φ₂] at heq
    set L3 := Real.log 3
    set Lz := Real.log z
    set L3z := Real.log (3 + z)
    set L1z := Real.log (1 + z)
    set p1 := z / (3 + z)
    set p2 := z / (1 + z)
    rw [show u * z / (1 + z) = u * p2 by ring]
    linear_combination heq
  · -- Strict concavity of `h₃`: `h₃(x) - h₃(y) > h₃'(x) * (x - y)` for `x ≠ y` in `(0, 1)`
    have hconc : ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
        Real.log ((1 - x) / x) / Real.log 3 * (x - y) < h3 x - h3 y := by
      intro x y hx hy hne
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope h3
          (fun t => Real.log ((1 - t) / t) / Real.log 3) hxy
          (continuousOn_h3.mono fun t ht => ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hy.2]⟩)
          (fun t ht => hasDerivAt_h3 (by linarith [ht.1, hx.1]) (by linarith [ht.2, hy.2]))
        have hrat : (1 - ξ) / ξ < (1 - x) / x := by
          rw [div_lt_div_iff₀ (by linarith [hξ.1, hx.1]) hx.1]; nlinarith [hξ.1]
        have hlt := div_lt_div_of_pos_right
          (Real.log_lt_log (div_pos (by linarith [hξ.2, hy.2]) (by linarith [hξ.1, hx.1])) hrat) log3_pos
        rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hd
        have hpos : 0 < y - x := sub_pos.mpr hxy
        have hm := mul_lt_mul_of_pos_right hlt hpos
        linarith [hd, hm]
      · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope h3
          (fun t => Real.log ((1 - t) / t) / Real.log 3) hyx
          (continuousOn_h3.mono fun t ht => ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hx.2]⟩)
          (fun t ht => hasDerivAt_h3 (by linarith [ht.1, hy.1]) (by linarith [ht.2, hx.2]))
        have hrat : (1 - x) / x < (1 - ξ) / ξ := by
          rw [div_lt_div_iff₀ hx.1 (by linarith [hξ.1, hy.1])]; nlinarith [hξ.2]
        have hlt := div_lt_div_of_pos_right
          (Real.log_lt_log (div_pos (by linarith [hx.2]) hx.1) hrat) log3_pos
        rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hd
        have hpos : 0 < x - y := sub_pos.mpr hyx
        have hm := mul_lt_mul_of_pos_right hlt hpos
        linarith [hd, hm]
    set b₁ := z / (3 + z)
    set b₂ := z / (1 + z)
    have hb₁_gt : a₁ < b₁ := by
      have : a₁ = z₁ / (3 + z₁) := by simp only [z₁]; field_simp [(sub_pos.mpr ha₁_lt).ne']; ring
      rw [this, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hb₂_lt : b₂ < a₂ := by
      have : a₂ = z₂ / (1 + z₂) := by simp only [z₂]; field_simp [(sub_pos.mpr ha₂_lt).ne']; ring
      rw [this, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hz0 : 0 < z := by linarith
    have h3z0 : 0 < 3 + z := by linarith
    have h1z0 : 0 < 1 + z := by linarith
    have hc₁ := hconc b₁ a₁ ⟨div_pos hz0 h3z0, (div_lt_one h3z0).mpr (by linarith)⟩
      ⟨ha₁_pos, ha₁_lt⟩ hb₁_gt.ne'
    have hc₂ := hconc b₂ a₂ ⟨div_pos hz0 h1z0, (div_lt_one h1z0).mpr (by linarith)⟩
      ⟨ha₂_pos, ha₂_lt⟩ hb₂_lt.ne
    have hb1_rat : (1 - b₁) / b₁ = 3 / z := by simp only [b₁]; field_simp [hz0.ne', h3z0.ne']; ring
    have hb2_rat : (1 - b₂) / b₂ = 1 / z := by simp only [b₂]; field_simp [hz0.ne', h1z0.ne']; ring
    have hder₁ : Real.log ((1 - b₁) / b₁) / Real.log 3 = 1 - Real.log z / Real.log 3 := by
      rw [hb1_rat, Real.log_div (by norm_num) hz0.ne', sub_div, div_self log3_pos.ne']
    have hder₂ : Real.log ((1 - b₂) / b₂) / Real.log 3 = -(Real.log z / Real.log 3) := by
      rw [hb2_rat, one_div, Real.log_inv, neg_div]
    rw [hder₁] at hc₁
    rw [hder₂] at hc₂
    have hF0 : (h3 b₁ - b₁ - b₁ / 2) + u * (h3 b₂ - b₂ / 2) = 0 := by
      have h1 := hφ₁_val z hz0
      have h2 := hφ₂_val z hz0
      dsimp only [F] at hFz
      dsimp only [b₁, b₂]
      linear_combination hFz - h1 - u * h2
    have hr_gt : rhoStar + u * rhoSing < (b₁ + u * b₂) / 2 := by
      have hc₂u := mul_lt_mul_of_pos_left hc₂ hu
      have hcomb : (1 - Real.log z / Real.log 3) * (b₁ - a₁) +
          u * (-(Real.log z / Real.log 3) * (b₂ - a₂)) < (h3 b₁ - h3 a₁) + u * (h3 b₂ - h3 a₂) :=
        add_lt_add hc₁ hc₂u
      have ha1_eq : h3 a₁ = 3 * rhoStar := rhoStar_eq
      have ha2_eq : h3 a₂ = rhoSing := rhoSing_eq
      have hdiff_id : (h3 b₁ - h3 a₁) + u * (h3 b₂ - h3 a₂) -
          ((1 - Real.log z / Real.log 3) * (b₁ - a₁) + u * (-(Real.log z / Real.log 3) * (b₂ - a₂))) =
          (1 / 2 + Real.log z / Real.log 3) * (b₁ + u * b₂ - 2 * (rhoStar + u * rhoSing)) := by
        rw [ha1_eq, ha2_eq]; dsimp only [a₁, a₂]; linear_combination hF0
      have hlz_pos : 0 < 1 / 2 + Real.log z / Real.log 3 := by
        have hlz : 0 < Real.log z := Real.log_pos (by linarith [hz₁_gt, hzz₁])
        have := div_pos hlz log3_pos
        linarith
      have hprod_pos : 0 < (1 / 2 + Real.log z / Real.log 3) * (b₁ + u * b₂ - 2 * (rhoStar + u * rhoSing)) := by
        linarith [hcomb, hdiff_id]
      have hpos := pos_of_mul_pos_right hprod_pos hlz_pos.le
      linarith
    apply div_lt_div_of_pos_right _ (by linarith)
    unfold gammaInf; rw [show u * z / (1 + z) = u * b₂ by ring]; linarith [hr_gt]

end NorrellR2
