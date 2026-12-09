/-
NorrellR2.DFTBridge
===================
Tier 1 (pure-kernel, zero `sorry`, zero `native_decide`) formalization of:
1. Lightweight Eisenstein integers `Eis = ℤ[ω]` (`ω² + ω + 1 = 0`) with injective embedding
   into `ℂ` and universal homomorphism `evalHom w hw : Eis →+* R` for any commutative ring `R`.
2. Scaled natural-number MacWilliams partition function `scaledZNat H num den` with upper bound
   `scaledZNat H num den ≤ 3^h * (num + den)^t`.
3. Cylindrical graph specification `CylSpec`, all-`(+1)` incidence matrix `cylMatrix`,
   simplicity theorem for `s, r ≥ 3`, and layer transfer matrix identity
   `(cylTransfer Eis.omega cfg ^ cfg.r).trace = (scaledZNat (cylMatrix cfg) num den : Eis)`.
4. Minimal-orbit shift-Fourier decomposition `(T ^ r).trace = ∑ m, (orbitBlock m ^ r).trace`
   over any `CommRing R` with `IsUnit (s : R)` and an `s`-th root of unity satisfying full
   orthogonality (specialized both to prime fields `ZMod p` and to arbitrary CRT product rings).
5. `s = 7, I = [], Sh = [0, 1, 2, 4]` Frobenius monomial similarity collapsing the traces of
   `{1, 2, 4}` and `{3, 5, 6}` modulo any admissible ring.
6. Nonnegative CRT uniqueness (`crt_unique_nat`, `scaledZNat_eq_of_crt`) and single-modulus
   uniqueness (`scaledZNat_eq_of_mod_eq`).
-/
import NorrellR2.SeededRecursion
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace NorrellR2

open scoped BigOperators Matrix

/-! ### 1. Eisenstein integers `Eis = ℤ[ω]` -/

/-- Eisenstein integer `a + b · ω` where `ω² + ω + 1 = 0`. -/
@[ext]
structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Eis

/-- The generator `ω ∈ ℤ[ω]`. -/
def omega : Eis := ⟨0, 1⟩

/-- The ramified prime `π = 1 - ω ∈ ℤ[ω]` of norm `3`. -/
def pi : Eis := ⟨1, -1⟩

/-- Field norm `N(a + b ω) = a² - a b + b²`. -/
def norm (x : Eis) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2

instance : Zero Eis := ⟨⟨0, 0⟩⟩
instance : One Eis := ⟨⟨1, 0⟩⟩
instance : Add Eis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub Eis := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Eis := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
instance : NatCast Eis := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast Eis := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_a : (0 : Eis).a = 0 := rfl
@[simp] theorem zero_b : (0 : Eis).b = 0 := rfl
@[simp] theorem one_a : (1 : Eis).a = 1 := rfl
@[simp] theorem one_b : (1 : Eis).b = 0 := rfl
@[simp] theorem add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : Eis) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Eis) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : Eis) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Eis) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : Eis).a = n := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : Eis).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : Eis).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : Eis).b = 0 := rfl

instance : CommRing Eis where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq] <;> ring

theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  ext <;> decide

theorem omega_pow_three : omega ^ 3 = 1 := by
  ext <;> decide

theorem pi_eq : pi = 1 - omega := by ext <;> decide
theorem norm_pi : pi.norm = 3 := by decide
theorem norm_mul (x y : Eis) : (x * y).norm = x.norm * y.norm := by simp [norm]; ring
theorem norm_nonneg (x : Eis) : 0 ≤ x.norm := by
  simp only [norm]
  nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

theorem norm_eq_zero_iff (x : Eis) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    simp only [norm] at h
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b)]
    have ha : x.a = 0 := by nlinarith
    exact Eis.ext ha hb
  · rintro rfl; rfl

theorem norm_intCast (n : ℤ) : (n : Eis).norm = n ^ 2 := by simp [norm]

theorem three_eq_neg_omega_sq_mul_pi_sq : (3 : Eis) = -(omega ^ 2) * pi ^ 2 := by
  ext <;> decide

theorem one_sub_omega_sq_eq : (1 : Eis) - omega ^ 2 = -(omega ^ 2) * pi := by
  ext <;> decide

/-- Universal ring homomorphism `ℤ[ω] →+* R` sending `ω ↦ w` (given `w² + w + 1 = 0`). -/
def evalHom {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 + w + 1 = 0) : Eis →+* R where
  toFun x := (x.a : R) + (x.b : R) * w
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(x.b : R) * (y.b : R) * hw
  map_zero' := by simp
  map_add' x y := by simp; ring

@[simp] theorem evalHom_omega {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 + w + 1 = 0) :
    evalHom w hw omega = w := by simp [evalHom, omega]

/-- Canonical ring embedding `ℤ[ω] ↪ ℂ`. -/
noncomputable def toComplex : Eis →+* ℂ :=
  evalHom omega3 omega3_sq_add_omega3_add_one

theorem omega3_im_pos : 0 < omega3.im := by
  unfold omega3
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem toComplex_inj : Function.Injective toComplex := by
  intro x y hxy
  have him := congrArg Complex.im hxy
  simp only [toComplex, evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_add, zero_mul,
    add_zero] at him
  have hbR : (x.b : ℝ) = (y.b : ℝ) := mul_right_cancel₀ omega3_im_pos.ne' him
  have hb : x.b = y.b := by exact_mod_cast hbR
  have hre := congrArg Complex.re hxy
  simp only [toComplex, evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hb,
    Complex.add_re, Complex.intCast_re, add_left_inj] at hre
  have ha : x.a = y.a := by exact_mod_cast hre
  exact Eis.ext ha hb

/-- Residue homomorphism `ℤ[ω] →+* ZMod 3` sending `ω ↦ 1` (kernel `(π)`). -/
def toZMod3 : Eis →+* ZMod 3 :=
  evalHom (1 : ZMod 3) (by decide)

theorem toZMod3_pi : toZMod3 pi = 0 := by decide

theorem toZMod3_eq_zero_iff_three_dvd_norm (x : Eis) : toZMod3 x = 0 ↔ 3 ∣ x.norm := by
  simp only [toZMod3, evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_one,
    ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd, norm]
  have hid : x.a ^ 2 - x.a * x.b + x.b ^ 2 = (x.a + x.b) ^ 2 - 3 * x.a * x.b := by ring
  rw [hid]
  constructor
  · intro h
    have h2 : (3 : ℤ) ∣ (x.a + x.b) ^ 2 := dvd_trans h (dvd_pow_self _ (by decide))
    exact dvd_sub h2 ⟨x.a * x.b, by ring⟩
  · intro h
    have h2 : (3 : ℤ) ∣ (x.a + x.b) ^ 2 := by
      have h3 : (3 : ℤ) ∣ (x.a + x.b) ^ 2 - 3 * x.a * x.b + 3 * x.a * x.b :=
        dvd_add h ⟨x.a * x.b, by ring⟩
      rwa [sub_add_cancel] at h3
    exact Int.Prime.dvd_pow' (by norm_num : Nat.Prime 3) h2

theorem dvd_pi_iff_toZMod3_eq_zero (x : Eis) : pi ∣ x ↔ toZMod3 x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩; simp [toZMod3_pi]
  · intro h
    simp only [toZMod3, evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_one,
      ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨⟨x.a - k, k⟩, ?_⟩
    have ha : (x.a : ℤ) = (1 : ℤ) * (x.a - k) - (-1 : ℤ) * k := by omega
    have hb : (x.b : ℤ) = (1 : ℤ) * k + (-1 : ℤ) * (x.a - k) - (-1 : ℤ) * k := by omega
    exact Eis.ext ha hb

end Eis

/-! ### 2. Scaled natural-number MacWilliams partition function -/

/-- Exact nonnegative integer `den^t · Z_H(num / den) = 3^h · ∑_{K ∈ binKer H} num^{t-|K|} den^{|K|}`. -/
def scaledZNat {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (num den : ℕ) : ℕ :=
  3 ^ h * ∑ K ∈ (Finset.univ : Finset (Finset (Fin t))).filter (inBinKer H),
    num ^ (t - K.card) * den ^ K.card

theorem scaledZNat_cast_real {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3))
    {num den : ℕ} (hden : 1 ≤ den) :
    (scaledZNat H num den : ℝ) = (den : ℝ) ^ t * Z_H_re H ((num : ℝ) / (den : ℝ)) := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [Z_H_re_eq]
  unfold scaledZNat W_H
  push_cast
  rw [← mul_assoc, mul_comm ((den : ℝ) ^ t) ((3 : ℝ) ^ h), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hle : K.card ≤ t := by simpa using K.card_le_univ
  rw [div_pow, show (den : ℝ) ^ t * ((num : ℝ) ^ (t - K.card) / (den : ℝ) ^ (t - K.card)) =
    (num : ℝ) ^ (t - K.card) * (den : ℝ) ^ K.card by
    have ht : (den : ℝ) ^ t = (den : ℝ) ^ (t - K.card) * (den : ℝ) ^ K.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [ht]; field_simp [(pow_ne_zero _ hden_pos.ne' : (den : ℝ) ^ (t - K.card) ≠ 0)]]

theorem scaledZNat_cast_complex {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (num den : ℕ) :
    (scaledZNat H num den : ℂ) =
      ∑ u : Fin h → ZMod 3,
        ∏ i : Fin t, ((num : ℂ) + (den : ℂ) * omega3 ^ (∑ r : Fin h, u r * H r i).val) := by
  have havg := matrix_phase_avg H (fun _ : Fin t => (num : ℂ)) (fun _ : Fin t => (den : ℂ))
  have h3 : (3 : ℂ) ^ h * (1 / 3 : ℂ) ^ h = 1 := by rw [← mul_pow]; norm_num
  have hrhs : (3 : ℂ) ^ h * ∑ K ∈ (Finset.univ : Finset (Finset (Fin t))).filter (inBinKer H),
      (∏ _j ∈ Kᶜ, (num : ℂ)) * (∏ _j ∈ K, (den : ℂ)) = (scaledZNat H num den : ℂ) := by
    unfold scaledZNat
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun K _ => by simp [Finset.card_compl, Fintype.card_fin]
  rw [← hrhs, ← havg]
  simp_rw [mul_comm (omega3 ^ _) (den : ℂ)]
  rw [← mul_assoc, h3, one_mul]

/-- Universal nonnegative upper bound `scaledZNat H num den ≤ 3^h · (num + den)^t`. -/
theorem scaledZNat_le {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (num den : ℕ) :
    scaledZNat H num den ≤ 3 ^ h * (num + den) ^ t := by
  unfold scaledZNat
  apply Nat.mul_le_mul_left
  calc ∑ K ∈ (Finset.univ : Finset (Finset (Fin t))).filter (inBinKer H),
          num ^ (t - K.card) * den ^ K.card
      ≤ ∑ K : Finset (Fin t), num ^ (t - K.card) * den ^ K.card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ K ∈ (Finset.univ : Finset (Fin t)).powerset,
          (∏ _j ∈ K, den) * (∏ _j ∈ Finset.univ \ K, num) := by
        simp only [Finset.powerset_univ, Finset.prod_const, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∏ _j : Fin t, (den + num) := (Finset.prod_add (fun _ => den) (fun _ => num) Finset.univ).symm
    _ = (num + den) ^ t := by simp [add_comm]

/-! ### 3. Cylindrical incidence matrix `A_{s, I, Sh, L}^{(r)}` and simplicity -/

/-- Specification of a cyclic `r`-layer cylinder on `ℤ_r × ℤ_s` with intra-layer pairs `I`,
    inter-layer forward shifts `Sh`, and `L` leaf unit columns per vertex. -/
structure CylSpec where
  s : ℕ
  r : ℕ
  I : List (Fin s × Fin s)
  Sh : List (Fin s)
  L : ℕ

namespace CylSpec

def dPerLayer (cfg : CylSpec) : ℕ :=
  cfg.I.length + cfg.s * cfg.Sh.length + cfg.s * cfg.L

abbrev LayerCol (cfg : CylSpec) : Type :=
  (Fin cfg.I.length ⊕ (Fin cfg.s × Fin cfg.Sh.length)) ⊕ (Fin cfg.s × Fin cfg.L)

def layerColEquiv (cfg : CylSpec) : LayerCol cfg ≃ Fin cfg.dPerLayer :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).sumCongr finProdFinEquiv
    |>.trans (finSumFinEquiv.sumCongr (Equiv.refl _))
    |>.trans finSumFinEquiv

def vertEquiv (cfg : CylSpec) : Fin cfg.r × Fin cfg.s ≃ Fin (cfg.r * cfg.s) :=
  finProdFinEquiv

def colEquiv (cfg : CylSpec) : Fin cfg.r × LayerCol cfg ≃ Fin (cfg.r * cfg.dPerLayer) :=
  ((Equiv.refl _).prodCongr (layerColEquiv cfg)).trans finProdFinEquiv

def nextLayer (cfg : CylSpec) (hr : 0 < cfg.r) (ℓ : Fin cfg.r) : Fin cfg.r :=
  ⟨(ℓ.val + 1) % cfg.r, Nat.mod_lt _ hr⟩

def shiftVert (cfg : CylSpec) (hs : 0 < cfg.s) (i sh : Fin cfg.s) : Fin cfg.s :=
  ⟨(i.val + sh.val) % cfg.s, Nat.mod_lt _ hs⟩

/-- Entry of the cylinder incidence matrix indexed by `(layer, vertex)` and `(layer, layerCol)`. -/
def incEntry (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r)
    (v : Fin cfg.r × Fin cfg.s) (c : Fin cfg.r × LayerCol cfg) : ZMod 3 :=
  match c.2 with
  | Sum.inl (Sum.inl e) =>
    let p := cfg.I.get e
    (if v = (c.1, p.1) then 1 else 0) + (if v = (c.1, p.2) then 1 else 0)
  | Sum.inl (Sum.inr (i, q)) =>
    (if v = (c.1, i) then 1 else 0) +
    (if v = (cfg.nextLayer hr c.1, cfg.shiftVert hs i (cfg.Sh.get q)) then 1 else 0)
  | Sum.inr (i, _) =>
    if v = (c.1, i) then 1 else 0

/-- All-`(+1)` cylindrical incidence matrix `A_{s, I, Sh, L}^{(r)} ∈ 𝔽₃^{(rs) × (d_pl · r)}`. -/
def cylMatrix (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r) :
    Matrix (Fin (cfg.r * cfg.s)) (Fin (cfg.r * cfg.dPerLayer)) (ZMod 3) :=
  fun rIdx cIdx => cfg.incEntry hs hr (cfg.vertEquiv.symm rIdx) (cfg.colEquiv.symm cIdx)

/-- Two-element vertex support set of a non-leaf (edge) column. -/
def edgeSupport (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r)
    (ℓ : Fin cfg.r) : (Fin cfg.I.length ⊕ (Fin cfg.s × Fin cfg.Sh.length)) →
      Finset (Fin cfg.r × Fin cfg.s)
  | Sum.inl e => {(ℓ, (cfg.I.get e).1), (ℓ, (cfg.I.get e).2)}
  | Sum.inr (i, q) => {(ℓ, i), (cfg.nextLayer hr ℓ, cfg.shiftVert hs i (cfg.Sh.get q))}

/-- Unordered-pair simplicity hypothesis on `I` and `Sh`. -/
def IsSimpleSpec (cfg : CylSpec) : Prop :=
  3 ≤ cfg.s ∧ 3 ≤ cfg.r ∧
  (∀ e : Fin cfg.I.length, (cfg.I.get e).1 ≠ (cfg.I.get e).2) ∧
  (∀ e₁ e₂ : Fin cfg.I.length,
    ({(cfg.I.get e₁).1, (cfg.I.get e₁).2} : Finset (Fin cfg.s)) =
    {(cfg.I.get e₂).1, (cfg.I.get e₂).2} → e₁ = e₂) ∧
  cfg.Sh.Nodup

/-- Simplicity lemma (UNIFIED-SPEC §2, Thm. 2): when `s, r ≥ 3`, `I` consists of distinct
    loopless unordered pairs, and `Sh` has no duplicate shifts, every entry of `cylMatrix` is in
    `{0, 1}`, every edge column has support cardinality `2` (no loops), distinct edge columns have
    distinct vertex pairs (no parallel edges), and every leaf column has support cardinality `1`. -/
theorem cylMatrix_simple (cfg : CylSpec) (hsim : cfg.IsSimpleSpec) :
    let hs : 0 < cfg.s := Nat.lt_of_lt_of_le (by decide) hsim.1
    let hr : 0 < cfg.r := Nat.lt_of_lt_of_le (by decide) hsim.2.1
    (∀ v c, cfg.incEntry hs hr v c = 0 ∨ cfg.incEntry hs hr v c = 1) ∧
    (∀ ℓ e, (cfg.edgeSupport hs hr ℓ e).card = 2 ∧
      ∀ v, cfg.incEntry hs hr v (ℓ, Sum.inl e) ≠ 0 ↔ v ∈ cfg.edgeSupport hs hr ℓ e) ∧
    (∀ ℓ₁ e₁ ℓ₂ e₂, cfg.edgeSupport hs hr ℓ₁ e₁ = cfg.edgeSupport hs hr ℓ₂ e₂ →
      ℓ₁ = ℓ₂ ∧ e₁ = e₂) := by
  obtain ⟨hs3, hr3, hloop, hIdist, hShnodup⟩ := hsim
  have hs : 0 < cfg.s := by omega
  have hr : 0 < cfg.r := by omega
  have hnext_ne : ∀ ℓ : Fin cfg.r, cfg.nextLayer hr ℓ ≠ ℓ := by
    intro ℓ h
    have hv := congrArg Fin.val h
    simp only [nextLayer] at hv
    by_cases hlt : ℓ.val + 1 < cfg.r
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : ℓ.val + 1 = cfg.r := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hnext_ne2 : ∀ ℓ : Fin cfg.r, cfg.nextLayer hr (cfg.nextLayer hr ℓ) ≠ ℓ := by
    intro ℓ h
    have hv := congrArg Fin.val h
    simp only [nextLayer] at hv
    rw [Nat.mod_add_mod, add_assoc] at hv
    have hlt := ℓ.isLt
    by_cases h1 : ℓ.val + 2 < cfg.r
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show ℓ.val + (1 + 1) = (ℓ.val + 2 - cfg.r) + cfg.r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  refine ⟨?_, ?_, ?_⟩
  · intro v ⟨ℓ, col⟩
    rcases col with (e | ⟨i, q⟩) | ⟨i, l⟩
    · simp only [incEntry]
      by_cases h1 : v = (ℓ, (cfg.I.get e).1)
      · have h2 : v ≠ (ℓ, (cfg.I.get e).2) := by
          rw [h1]; intro h; exact hloop e (congrArg Prod.snd h)
        right; rw [if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : v = (ℓ, (cfg.I.get e).2)
        · right; rw [if_neg h1, if_pos h2, zero_add]
        · left; rw [if_neg h1, if_neg h2, add_zero]
    · simp only [incEntry]
      by_cases h1 : v = (ℓ, i)
      · have h2 : v ≠ (cfg.nextLayer hr ℓ, cfg.shiftVert hs i (cfg.Sh.get q)) := by
          rw [h1]; intro h; exact (hnext_ne ℓ).symm (congrArg Prod.fst h)
        right; rw [if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : v = (cfg.nextLayer hr ℓ, cfg.shiftVert hs i (cfg.Sh.get q))
        · right; rw [if_neg h1, if_pos h2, zero_add]
        · left; rw [if_neg h1, if_neg h2, add_zero]
    · simp only [incEntry]; split_ifs <;> simp
  · intro ℓ e
    rcases e with e | ⟨i, q⟩
    · have hne : (ℓ, (cfg.I.get e).1) ≠ (ℓ, (cfg.I.get e).2) := fun h =>
        hloop e (congrArg Prod.snd h)
      refine ⟨Finset.card_pair hne, fun v => ?_⟩
      simp only [incEntry, edgeSupport, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : v = (ℓ, (cfg.I.get e).1)
      · have h2 : v ≠ (ℓ, (cfg.I.get e).2) := h1 ▸ hne
        rw [if_pos h1, if_neg h2, add_zero]; simp [h1]
      · by_cases h2 : v = (ℓ, (cfg.I.get e).2)
        · rw [if_neg h1, if_pos h2, zero_add]; simp [h2]
        · rw [if_neg h1, if_neg h2, add_zero]; exact ⟨fun h => absurd rfl h, fun h => absurd h (not_or.mpr ⟨h1, h2⟩)⟩
    · have hne : (ℓ, i) ≠ (cfg.nextLayer hr ℓ, cfg.shiftVert hs i (cfg.Sh.get q)) := fun h =>
        (hnext_ne ℓ).symm (congrArg Prod.fst h)
      refine ⟨Finset.card_pair hne, fun v => ?_⟩
      simp only [incEntry, edgeSupport, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : v = (ℓ, i)
      · have h2 : v ≠ (cfg.nextLayer hr ℓ, cfg.shiftVert hs i (cfg.Sh.get q)) := h1 ▸ hne
        rw [if_pos h1, if_neg h2, add_zero]; simp [h1]
      · by_cases h2 : v = (cfg.nextLayer hr ℓ, cfg.shiftVert hs i (cfg.Sh.get q))
        · rw [if_neg h1, if_pos h2, zero_add]; simp [h2]
        · rw [if_neg h1, if_neg h2, add_zero]; exact ⟨fun h => absurd rfl h, fun h => absurd h (not_or.mpr ⟨h1, h2⟩)⟩
  · intro ℓ₁ e₁ ℓ₂ e₂ heq
    rcases e₁ with e₁ | ⟨i₁, q₁⟩ <;> rcases e₂ with e₂ | ⟨i₂, q₂⟩
    · simp only [edgeSupport] at heq
      have hf := congrArg (Finset.image Prod.fst) heq
      simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_eq_of_mem,
        Finset.mem_singleton] at hf
      have hℓ : ℓ₁ = ℓ₂ := Finset.singleton_injective hf
      subst hℓ
      have hsnd := congrArg (Finset.image Prod.snd) heq
      simp only [Finset.image_insert, Finset.image_singleton] at hsnd
      exact ⟨rfl, congrArg Sum.inl (hIdist e₁ e₂ hsnd)⟩
    · simp only [edgeSupport] at heq
      have hf := congrArg (Finset.image Prod.fst) heq
      simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_eq_of_mem,
        Finset.mem_singleton] at hf
      have hmem1 : ℓ₂ ∈ ({ℓ₁} : Finset (Fin cfg.r)) := by rw [hf]; simp
      have hmem2 : cfg.nextLayer hr ℓ₂ ∈ ({ℓ₁} : Finset (Fin cfg.r)) := by rw [hf]; simp
      simp only [Finset.mem_singleton] at hmem1 hmem2
      exact absurd (hmem2.trans hmem1.symm) (hnext_ne ℓ₂)
    · simp only [edgeSupport] at heq
      have hf := congrArg (Finset.image Prod.fst) heq
      simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_eq_of_mem,
        Finset.mem_singleton] at hf
      have hmem1 : ℓ₁ ∈ ({ℓ₂} : Finset (Fin cfg.r)) := by rw [← hf]; simp
      have hmem2 : cfg.nextLayer hr ℓ₁ ∈ ({ℓ₂} : Finset (Fin cfg.r)) := by rw [← hf]; simp
      simp only [Finset.mem_singleton] at hmem1 hmem2
      exact absurd (hmem2.trans hmem1.symm) (hnext_ne ℓ₁)
    · simp only [edgeSupport] at heq
      have hpair : ∀ {a b c d : Fin cfg.r × Fin cfg.s},
          ({a, b} : Finset _) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
        intro a b c d h
        have ha : a = c ∨ a = d := by
          have : a ∈ ({c, d} : Finset _) := by rw [← h]; simp
          simpa using this
        have hb : b = c ∨ b = d := by
          have : b ∈ ({c, d} : Finset _) := by rw [← h]; simp
          simpa using this
        have hc : c = a ∨ c = b := by
          have : c ∈ ({a, b} : Finset _) := by rw [h]; simp
          simpa using this
        have hd : d = a ∨ d = b := by
          have : d ∈ ({a, b} : Finset _) := by rw [h]; simp
          simpa using this
        rcases ha with hac | had <;> rcases hb with hbc | hbd
        · subst hac; rcases hd with hda | hdb <;> subst hbc <;> [exact Or.inl ⟨rfl, hda.symm⟩; exact Or.inl ⟨rfl, hdb.symm⟩]
        · exact Or.inl ⟨hac, hbd⟩
        · exact Or.inr ⟨had, hbc⟩
        · subst had; rcases hc with hca | hcb <;> subst hbd <;> [exact Or.inr ⟨rfl, hca.symm⟩; exact Or.inr ⟨rfl, hcb.symm⟩]
      rcases hpair heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hℓ : ℓ₁ = ℓ₂ := congrArg Prod.fst h1
        have hi : i₁ = i₂ := congrArg Prod.snd h1
        subst hℓ; subst hi
        have hsh : cfg.shiftVert hs i₁ (cfg.Sh.get q₁) = cfg.shiftVert hs i₁ (cfg.Sh.get q₂) :=
          congrArg Prod.snd h2
        have hshv : cfg.Sh.get q₁ = cfg.Sh.get q₂ := by
          have hv : (i₁.val + (cfg.Sh.get q₁).val) % cfg.s = (i₁.val + (cfg.Sh.get q₂).val) % cfg.s :=
            congrArg Fin.val hsh
          have hsub : ∀ x y : ℕ, x < cfg.s → y < cfg.s →
              (i₁.val + x) % cfg.s = (i₁.val + y) % cfg.s → x = y := by
            intro x y hx hy hxy
            have h1 := congrArg (fun z => (z + (cfg.s - i₁.val)) % cfg.s) hxy
            simp only [Nat.mod_add_mod] at h1
            have hc : ∀ z, z < cfg.s → (i₁.val + z + (cfg.s - i₁.val)) % cfg.s = z := fun z hz => by
              rw [show i₁.val + z + (cfg.s - i₁.val) = z + cfg.s by have := i₁.isLt; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hz]
            rwa [hc x hx, hc y hy] at h1
          exact Fin.ext (hsub _ _ (cfg.Sh.get q₁).isLt (cfg.Sh.get q₂).isLt hv)
        exact ⟨rfl, congrArg (fun q => Sum.inr (i₁, q)) ((List.nodup_iff_injective_get.mp hShnodup) hshv)⟩
      · have ha : ℓ₁ = cfg.nextLayer hr ℓ₂ := congrArg Prod.fst h1
        have hb : cfg.nextLayer hr ℓ₁ = ℓ₂ := congrArg Prod.fst h2
        rw [ha] at hb
        exact absurd hb (hnext_ne2 ℓ₂)

/-- Layer diagonal weight over any commutative ring `R` with cube root `w`. -/
def cylDiag {R : Type*} [CommRing R] (w : R) (cfg : CylSpec)
    (num den : ℕ) (u : Fin cfg.s → ZMod 3) : R :=
  let fac : ZMod 3 → R := fun c => (num : R) + (den : R) * w ^ c.val
  (∏ e : Fin cfg.I.length, fac (u (cfg.I.get e).1 + u (cfg.I.get e).2)) *
  (∏ i : Fin cfg.s, fac (u i)) ^ cfg.L

/-- Single-layer cylindrical transfer matrix `T ∈ R^{(𝔽₃^s) × (𝔽₃^s)}`. -/
def cylTransfer {R : Type*} [CommRing R] (w : R) (cfg : CylSpec) (hs : 0 < cfg.s)
    (num den : ℕ) : Matrix (Fin cfg.s → ZMod 3) (Fin cfg.s → ZMod 3) R :=
  let fac : ZMod 3 → R := fun c => (num : R) + (den : R) * w ^ c.val
  fun u v =>
    cfg.cylDiag w num den u *
    ∏ i : Fin cfg.s, ∏ q : Fin cfg.Sh.length, fac (u i + v (cfg.shiftVert hs i (cfg.Sh.get q)))

theorem map_cylTransfer {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 + w + 1 = 0)
    (cfg : CylSpec) (hs : 0 < cfg.s) (num den : ℕ) :
    (cfg.cylTransfer Eis.omega hs num den).map (Eis.evalHom w hw) = cfg.cylTransfer w hs num den := by
  ext u v
  simp [cylTransfer, cylDiag]

theorem matrix_pow_succ_apply {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (M : Matrix α α R) : ∀ (k : ℕ) (a b : α),
    (M ^ (k + 1)) a b =
      ∑ f : Fin k → α,
        ∏ i : Fin (k + 1),
          M (if h0 : i.val = 0 then a else f ⟨i.val - 1, by omega⟩)
            (if hk : i.val = k then b else f ⟨i.val, by omega⟩)
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_succ_apply M k a, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun f => (f (Fin.last k), fun i => f i.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun f => Fin.snoc_init_self f
        right_inv := fun ⟨x, f⟩ => Prod.ext (by simp) (funext fun i => by simp) }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun f _ => ?_
    symm
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hne : i.val ≠ k + 1 := Nat.ne_of_lt i.isLt
      simp only [Fin.val_castSucc, hne, ↓reduceDIte]
      by_cases h0 : i.val = 0 <;> by_cases hk : i.val = k <;>
        simp [e, h0, hk, hne, Fin.last] <;>
        split_ifs <;>
        first | rfl | exact congrArg (M _) (congrArg f (Fin.ext (by omega))) | omega
    · simp [e, Fin.last]

theorem trace_matrix_pow {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (M : Matrix α α R) {r : ℕ} (hr : 0 < r) :
    (M ^ r).trace =
      ∑ g : Fin r → α, ∏ ℓ : Fin r, M (g ℓ) (g ⟨(ℓ.val + 1) % r, Nat.mod_lt _ hr⟩) := by
  cases r with
  | zero => omega
  | succ k =>
    unfold Matrix.trace Matrix.diag
    simp_rw [matrix_pow_succ_apply M k]
    rw [← Fintype.sum_prod_type']
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => Fin.cons_self_tail g
        right_inv := fun ⟨a, f⟩ => Prod.ext rfl rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    congr 1
    · by_cases h0 : ℓ.val = 0
      · simp only [h0, ↓reduceDIte, e]; exact congrArg g (Fin.ext (by simpa using h0.symm))
      · simp only [h0, ↓reduceDIte, e]; exact congrArg g (Fin.ext (by dsimp; omega))
    · by_cases hk : ℓ.val = k
      · simp only [hk, ↓reduceDIte, e]; exact congrArg g (Fin.ext (by dsimp; rw [Nat.mod_self]))
      · simp only [hk, ↓reduceDIte, e]; exact congrArg g (Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm))

private theorem trace_map_hom {α R S : Type*} [Fintype α] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix α α R) : (M.map f).trace = f M.trace := by
  simp [Matrix.trace, Matrix.diag]

private theorem map_pow_hom {α R S : Type*} [Fintype α] [DecidableEq α] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix α α R) : ∀ r : ℕ, (M ^ r).map f = M.map f ^ r
  | 0 => by ext i j; by_cases h : i = j <;> simp [h]
  | r + 1 => by rw [pow_succ, pow_succ, ← map_pow_hom f M r]; exact Matrix.map_mul

/-- Transfer-matrix trace identity in `ℤ[ω]`:
    `Tr(T_int^r) = den^{d₀} · Z_A(num / den)` (for all `s ≥ 1, r ≥ 1`). -/
theorem trace_cylTransfer_pow (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r) (num den : ℕ) :
    (cfg.cylTransfer Eis.omega hs num den ^ cfg.r).trace =
      (scaledZNat (cfg.cylMatrix hs hr) num den : Eis) := by
  apply Eis.toComplex_inj
  rw [map_natCast, scaledZNat_cast_complex, ← trace_map_hom, map_pow_hom]
  dsimp only [Eis.toComplex]
  rw [map_cylTransfer, trace_matrix_pow _ hr]
  let eU : (Fin cfg.r → Fin cfg.s → ZMod 3) ≃ (Fin (cfg.r * cfg.s) → ZMod 3) :=
    (Equiv.curry (Fin cfg.r) (Fin cfg.s) (ZMod 3)).symm.trans
      (Equiv.arrowCongr cfg.vertEquiv (Equiv.refl _))
  rw [← Equiv.sum_comp eU]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.prod_comp cfg.colEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  have hcol : ∀ c : LayerCol cfg,
      ∑ rIdx : Fin (cfg.r * cfg.s), eU g rIdx * cfg.cylMatrix hs hr rIdx (cfg.colEquiv (ℓ, c)) =
        match c with
        | Sum.inl (Sum.inl e) => g ℓ (cfg.I.get e).1 + g ℓ (cfg.I.get e).2
        | Sum.inl (Sum.inr (i, q)) => g ℓ i + g (cfg.nextLayer hr ℓ) (cfg.shiftVert hs i (cfg.Sh.get q))
        | Sum.inr (i, _) => g ℓ i := by
    intro c
    rw [← Equiv.sum_comp cfg.vertEquiv]
    simp only [cylMatrix, Equiv.symm_apply_apply, incEntry]
    have heU : ∀ p : Fin cfg.r × Fin cfg.s, eU g (cfg.vertEquiv p) = g p.1 p.2 := fun ⟨a, b⟩ => by
      simp [eU]
    simp_rw [heU]
    rcases c with (e | ⟨i, q⟩) | ⟨i, l⟩ <;> simp [mul_add, Finset.sum_add_distrib]
  simp_rw [hcol]
  simp only [cylTransfer, cylDiag, Fintype.prod_sum_type, Fintype.prod_prod_type, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, nextLayer, Finset.prod_pow]
  ring

/-- Image of `scaledZNat` under any Eisenstein specialization `ω ↦ w` (`w² + w + 1 = 0`). -/
theorem trace_cylTransfer_pow_ring {R : Type*} [CommRing R] (w : R) (hw : w ^ 2 + w + 1 = 0)
    (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r) (num den : ℕ) :
    (cfg.cylTransfer w hs num den ^ cfg.r).trace =
      (scaledZNat (cfg.cylMatrix hs hr) num den : R) := by
  have h := congrArg (Eis.evalHom w hw) (cfg.trace_cylTransfer_pow hs hr num den)
  rwa [map_natCast, ← trace_map_hom, map_pow_hom, map_cylTransfer] at h

end CylSpec

private theorem mod_add_cancel {s a k : ℕ} (ha : a < s) (hs : 0 < s) :
    (a + k + (s - k % s)) % s = a := by
  have hk := Nat.mod_lt k hs
  calc (a + k + (s - k % s)) % s
      = (a + (k % s) + (s - k % s)) % s := by simp [Nat.add_mod]
    _ = (a + s) % s := by congr 1; omega
    _ = a := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem mod_sub_add_cancel {s a k : ℕ} (ha : a < s) (hs : 0 < s) :
    (a + (s - k % s) + k) % s = a := by
  rw [show a + (s - k % s) + k = a + k + (s - k % s) by omega]
  exact mod_add_cancel ha hs

/-! ### 4. Minimal-orbit shift-Fourier decomposition over any admissible commutative ring -/

/-- Cyclic shift `rot(u)_i = u_{(i + 1) mod s}` on `Fin s → ZMod 3`. -/
def rotState {s : ℕ} (hs : 0 < s) : (Fin s → ZMod 3) ≃ (Fin s → ZMod 3) where
  toFun u i := u ⟨(i.val + 1) % s, Nat.mod_lt _ hs⟩
  invFun u i := u ⟨(i.val + (s - 1 % s)) % s, Nat.mod_lt _ hs⟩
  left_inv u := by funext i; exact congrArg u (Fin.ext (by dsimp only; rw [Nat.mod_add_mod]; exact mod_sub_add_cancel i.isLt hs))
  right_inv u := by funext i; exact congrArg u (Fin.ext (by dsimp only; rw [Nat.mod_add_mod]; exact mod_add_cancel i.isLt hs))

theorem rotState_iterate {s : ℕ} (hs : 0 < s) (k : ℕ) (u : Fin s → ZMod 3) (i : Fin s) :
    (rotState hs)^[k] u i = u ⟨(i.val + k) % s, Nat.mod_lt _ hs⟩ := by
  induction k generalizing u with
  | zero => exact congrArg u (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    exact congrArg u (Fin.ext (by dsimp [rotState]; rw [Nat.mod_add_mod]; congr 1))

theorem rotState_iterate_mod {s : ℕ} (hs : 0 < s) (k : ℕ) (u : Fin s → ZMod 3) :
    (rotState hs)^[k] u = (rotState hs)^[k % s] u := by
  funext i
  rw [rotState_iterate, rotState_iterate]
  congr 1; ext; simp [Nat.add_mod]

theorem rotState_pow_s {s : ℕ} (hs : 0 < s) (u : Fin s → ZMod 3) :
    (rotState hs)^[s] u = u := by
  rw [rotState_iterate_mod, Nat.mod_self]; rfl

/-- Orbit decomposition of a finite state space `S` under a bijection `rot : S ≃ S` of order
    dividing `s`. -/
structure OrbitDecomp (S : Type*) (s : ℕ) (rot : S ≃ S) where
  Orb : Type
  [fintypeOrb : Fintype Orb]
  [decEqOrb : DecidableEq Orb]
  rep : Orb → S
  per : Orb → ℕ
  per_pos : ∀ a, 0 < per a
  per_dvd : ∀ a, per a ∣ s
  rep_periodic : ∀ a, rot^[per a] (rep a) = rep a
  equiv : (Σ a : Orb, Fin (per a)) ≃ S
  equiv_apply : ∀ a j, equiv ⟨a, j⟩ = rot^[j.val] (rep a)

attribute [instance] OrbitDecomp.fintypeOrb OrbitDecomp.decEqOrb

theorem OrbitDecomp.iterate_mod {S : Type*} {s : ℕ} {rot : S ≃ S}
    (O : OrbitDecomp S s rot) (a : O.Orb) (k : ℕ) :
    rot^[k] (O.rep a) = rot^[k % O.per a] (O.rep a) := by
  have hdiv := Nat.div_add_mod k (O.per a)
  conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply]
  congr 1
  generalize k / O.per a = q
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, O.rep_periodic, ih]

/-- Active orbits at Fourier mode `m : Fin s`: those satisfying `s ∣ m * per(a)`. -/
abbrev OrbitDecomp.Act {S : Type*} {s : ℕ} {rot : S ≃ S}
    (O : OrbitDecomp S s rot) (m : Fin s) : Type :=
  { a : O.Orb // s ∣ m.val * O.per a }

/-- Minimal-orbit Fourier block matrix `M_m` (matches `verify_crt_indep.c`). -/
def OrbitDecomp.blockMatrix {S R : Type*} [CommRing R] {s : ℕ} {rot : S ≃ S}
    (O : OrbitDecomp S s rot) (zinv : R) (T : Matrix S S R) (m : Fin s) :
    Matrix (O.Act m) (O.Act m) R :=
  fun a b =>
    ∑ sh : Fin (O.per b.1), zinv ^ (m.val * sh.val) * T (O.rep a.1) (rot^[sh.val] (O.rep b.1))

/-- Orthogonality assumption on an `s`-th root of unity `ζ` (with inverse `zinv`) in a ring `R`. -/
structure HasShiftDFT {R : Type*} [CommRing R] (s : ℕ) (ζ zinv invs : R) : Prop where
  hs : 0 < s
  mul_inv : ζ * zinv = 1
  pow_s : ζ ^ s = 1
  s_mul_invs : (s : R) * invs = 1
  orthog : ∀ k : ℕ, ¬ (s ∣ k) → ∑ j : Fin s, ζ ^ (k * j.val) = 0

theorem HasShiftDFT.zinv_pow_s {R : Type*} [CommRing R] {s : ℕ} {ζ zinv invs : R}
    (h : HasShiftDFT s ζ zinv invs) : zinv ^ s = 1 := by
  have h1 : (ζ * zinv) ^ s = 1 := by rw [h.mul_inv, one_pow]
  rw [mul_pow, h.pow_s, one_mul] at h1
  exact h1

theorem pow_eq_of_mod_period {R : Type*} [CommRing R] {x : R} {s a b : ℕ}
    (hx : x ^ s = 1) (hab : a % s = b % s) : x ^ a = x ^ b := by
  rw [pow_eq_pow_mod a hx, pow_eq_pow_mod b hx, hab]

theorem HasShiftDFT.sum_sublattice {R : Type*} [CommRing R] {s d m : ℕ} {ζ zinv invs : R}
    (h : HasShiftDFT s ζ zinv invs) (hd_pos : 0 < d) (hd : d ∣ s) (hnd : ¬ (s ∣ m * d)) :
    ∑ t : Fin (s / d), ζ ^ (m * (t.val * d)) = 0 := by
  obtain ⟨q, hq⟩ := hd
  have hsd : s / d = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd_pos
  have horth := h.orthog (m * d) hnd
  let e : Fin d × Fin (s / d) ≃ Fin s :=
    finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' ⟨q, hq⟩))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type] at horth
  have hinner : ∀ (r : Fin d) (t : Fin (s / d)),
      ζ ^ (m * d * (e (r, t)).val) = ζ ^ (m * (t.val * d)) := by
    intro r t
    apply pow_eq_of_mod_period h.pow_s
    have hv : (e (r, t)).val = r.val * (s / d) + t.val := by simp [e]; ring
    rw [hv, mul_add]
    have hmul : m * d * (r.val * (s / d)) = s * (m * r.val) := by rw [hsd, hq]; ring
    rw [hmul, Nat.mul_add_mod]
    congr 1; ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at horth
  have := congrArg (fun x => (q : R) * invs * x) horth
  have hunit : (q : R) * invs * (d : R) = 1 := by
    have hqd : q * d = s := by rw [hq, mul_comm]
    have hqdR : ((q * d : ℕ) : R) = (s : R) := congrArg Nat.cast hqd
    rw [Nat.cast_mul] at hqdR
    linear_combination h.s_mul_invs + invs * hqdR
  linear_combination this - (∑ t : Fin (s / d), ζ ^ (m * (t.val * d))) * hunit

theorem HasShiftDFT.zinv_orthog {R : Type*} [CommRing R] {s k : ℕ} {ζ zinv invs : R}
    (h : HasShiftDFT s ζ zinv invs) (hk : ¬ (s ∣ k)) :
    ∑ j : Fin s, zinv ^ (k * j.val) = 0 := by
  have hnd : ¬ (s ∣ k * (s - 1)) := by
    rintro ⟨c, hc⟩
    have hks : k * s = k * (s - 1) + k := by
      conv_lhs => rw [show s = s - 1 + 1 from (Nat.sub_add_cancel h.hs).symm, Nat.mul_add, mul_one]
    have hle : c ≤ k := by
      have : s * c ≤ s * k := by rw [← hc, mul_comm s k, hks]; exact Nat.le_add_right _ _
      exact Nat.le_of_mul_le_mul_left this h.hs
    exact hk ⟨k - c, by rw [Nat.mul_sub, mul_comm s k, ← hc, hks, Nat.add_sub_cancel_left]⟩
  have hz : zinv = ζ ^ (s - 1) := by
    have hpow : ζ * ζ ^ (s - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel h.hs, h.pow_s]
    linear_combination ζ ^ (s - 1) * h.mul_inv - zinv * hpow
  have hterm : ∀ j : Fin s, zinv ^ (k * j.val) = ζ ^ (k * (s - 1) * j.val) := fun j => by
    rw [hz, ← pow_mul]
    congr 1; ring
  simp_rw [hterm]
  exact h.orthog (k * (s - 1)) hnd

theorem HasShiftDFT.zinv_sum_sublattice {R : Type*} [CommRing R] {s d m : ℕ} {ζ zinv invs : R}
    (h : HasShiftDFT s ζ zinv invs) (hd_pos : 0 < d) (hd : d ∣ s) (hnd : ¬ (s ∣ m * d)) :
    ∑ t : Fin (s / d), zinv ^ (m * (t.val * d)) = 0 := by
  have hdual : HasShiftDFT s zinv ζ invs :=
    ⟨h.hs, by rw [mul_comm]; exact h.mul_inv, h.zinv_pow_s, h.s_mul_invs, fun _ hk => h.zinv_orthog hk⟩
  exact hdual.sum_sublattice hd_pos hd hnd

/-- Canonical Fourier projector `Π_m(u, v) = s⁻¹ · ∑_{j : Fin s} ζ^{m j} · [rot^j u = v]`. -/
def shiftProj {S R : Type*} [CommRing R] [DecidableEq S] (s : ℕ) (rot : S ≃ S)
    (ζ invs : R) (m : Fin s) : Matrix S S R :=
  fun u v => invs * ∑ j : Fin s, if rot^[j.val] u = v then ζ ^ (m.val * j.val) else 0

/-- Trace of the `r`-th power of the `m`-th minimal-orbit Fourier block equals `Tr(T^r · Π_m)`. -/
theorem OrbitDecomp.trace_blockMatrix_pow {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    {s : ℕ} {rot : S ≃ S} (hrots : ∀ u : S, rot^[s] u = u)
    (O : OrbitDecomp S s rot) {ζ zinv invs : R} (hdft : HasShiftDFT s ζ zinv invs)
    (T : Matrix S S R) (hT : ∀ u v, T (rot u) (rot v) = T u v) (m : Fin s) (r : ℕ) :
    (O.blockMatrix zinv T m ^ r).trace = (T ^ r * shiftProj s rot ζ invs m).trace := by
  classical
  have hTiter : ∀ k u v, T (rot^[k] u) (rot^[k] v) = T u v := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro u v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT, ih]
  let W : Matrix S (O.Act m) R := fun u b =>
    let p := O.equiv.symm u
    if p.1 = b.1 then zinv ^ (m.val * p.2.val) else 0
  have hW_eq : ∀ (x : O.Orb) (sh : Fin (O.per x)) (b : O.Act m),
      W (O.equiv ⟨x, sh⟩) b = if x = b.1 then zinv ^ (m.val * sh.val) else 0 := fun x sh b => by
    dsimp only [W]
    generalize hp : O.equiv.symm (O.equiv ⟨x, sh⟩) = p
    rw [Equiv.symm_apply_apply] at hp
    subst hp
    rfl
  let U : Matrix (O.Act m) S R := fun a v =>
    invs * ∑ j : Fin s, if rot^[j.val] (O.rep a.1) = v then ζ ^ (m.val * j.val) else 0
  have hUW : U * W = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp O.equiv, Fintype.sum_sigma]
    simp_rw [hW_eq, U]
    rw [Finset.sum_eq_single b.1]
    · simp only [↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin s,
            ∑ sh : Fin (O.per a.1),
              invs * (if rot^[j.val] (O.rep a.1) = O.equiv ⟨a.1, sh⟩ then ζ ^ (m.val * j.val) else 0) *
                zinv ^ (m.val * sh.val) = invs := by
          intro j
          let sh₀ : Fin (O.per a.1) := ⟨j.val % O.per a.1, Nat.mod_lt _ (O.per_pos a.1)⟩
          rw [Finset.sum_eq_single sh₀]
          · have heq : rot^[j.val] (O.rep a.1) = O.equiv ⟨a.1, sh₀⟩ := by
              rw [O.equiv_apply]; exact O.iterate_mod a.1 j.val
            rw [if_pos heq]
            obtain ⟨q, hq⟩ := a.2
            have hdiv := Nat.div_add_mod j.val (O.per a.1)
            have hpow : ζ ^ (m.val * j.val) = ζ ^ (m.val * sh₀.val) := by
              apply pow_eq_of_mod_period hdft.pow_s
              have : m.val * j.val = s * (q * (j.val / O.per a.1)) + m.val * sh₀.val := by
                calc m.val * j.val = m.val * (O.per a.1 * (j.val / O.per a.1) + sh₀.val) := by rw [hdiv]
                  _ = (m.val * O.per a.1) * (j.val / O.per a.1) + m.val * sh₀.val := by ring
                  _ = s * (q * (j.val / O.per a.1)) + m.val * sh₀.val := by rw [hq]; ring
              rw [this, Nat.mul_add_mod]
            rw [hpow, mul_assoc, ← mul_pow, hdft.mul_inv, one_pow, mul_one]
          · intro sh _ hsh
            have hne : rot^[j.val] (O.rep a.1) ≠ O.equiv ⟨a.1, sh⟩ := by
              intro h
              rw [O.iterate_mod a.1 j.val, ← O.equiv_apply a.1 sh₀] at h
              exact hsh (eq_of_heq (Sigma.mk.inj (O.equiv.injective h)).2).symm
            rw [if_neg hne, mul_zero, zero_mul]
          · simp
        refine (Finset.sum_congr rfl fun j _ => hinner j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact hdft.s_mul_invs
      · rw [if_neg hab]
        refine Finset.sum_eq_zero fun sh _ => ?_
        have hzero : ∑ j : Fin s, (if rot^[j.val] (O.rep a.1) = O.equiv ⟨b.1, sh⟩
            then ζ ^ (m.val * j.val) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]; intro h
          let sh₀ : Fin (O.per a.1) := ⟨j.val % O.per a.1, Nat.mod_lt _ (O.per_pos a.1)⟩
          rw [O.iterate_mod a.1 j.val, ← O.equiv_apply a.1 sh₀] at h
          exact hab (Subtype.ext (Sigma.mk.inj (O.equiv.injective h)).1)
        simp only [hzero, mul_zero, zero_mul]
    · intro c _ hc
      refine Finset.sum_eq_zero fun sh _ => ?_
      simp only [if_neg (show c ≠ b.1 from hc), mul_zero]
    · simp
  have hTW : T * W = W * O.blockMatrix zinv T m := by
    ext u c
    obtain ⟨⟨a, j⟩, rfl⟩ := O.equiv.surjective u
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp O.equiv, Fintype.sum_sigma]
    simp_rw [hW_eq, O.equiv_apply]
    rw [Finset.sum_eq_single c.1]
    · simp only [↓reduceIte]
      have hshift : ∀ k : ℕ,
          ∑ sh : Fin (O.per c.1),
            T (rot^[k] (O.rep a)) (O.equiv ⟨c.1, sh⟩) * zinv ^ (m.val * sh.val) =
          zinv ^ (m.val * k) *
            ∑ sh : Fin (O.per c.1),
              zinv ^ (m.val * sh.val) * T (O.rep a) (rot^[sh.val] (O.rep c.1)) := by
        intro k
        rw [Finset.mul_sum]
        let e : Fin (O.per c.1) ≃ Fin (O.per c.1) :=
          { toFun := fun sh => ⟨(sh.val + k) % O.per c.1, Nat.mod_lt _ (O.per_pos c.1)⟩
            invFun := fun sh => ⟨(sh.val + (O.per c.1 - k % O.per c.1)) % O.per c.1,
              Nat.mod_lt _ (O.per_pos c.1)⟩
            left_inv := fun sh => Fin.ext (by dsimp; rw [Nat.mod_add_mod]; exact mod_add_cancel sh.isLt (O.per_pos c.1))
            right_inv := fun sh => Fin.ext (by dsimp; rw [Nat.mod_add_mod]; exact mod_sub_add_cancel sh.isLt (O.per_pos c.1)) }
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun sh _ => ?_
        rw [O.equiv_apply]
        have hrot : rot^[(e sh).val] (O.rep c.1) = rot^[k] (rot^[sh.val] (O.rep c.1)) := by
          simp only [e, Equiv.coe_fn_mk]
          rw [← O.iterate_mod c.1 (sh.val + k), add_comm, Function.iterate_add_apply]
        rw [hrot, hTiter]
        obtain ⟨q, hq⟩ := c.2
        have hpow : zinv ^ (m.val * (e sh).val) = zinv ^ (m.val * (sh.val + k)) := by
          apply pow_eq_of_mod_period hdft.zinv_pow_s
          have hd := Nat.div_add_mod (sh.val + k) (O.per c.1)
          have he : m.val * (sh.val + k) =
              s * (q * ((sh.val + k) / O.per c.1)) + m.val * (e sh).val := by
            simp only [e, Equiv.coe_fn_mk]
            calc m.val * (sh.val + k)
                = m.val * (O.per c.1 * ((sh.val + k) / O.per c.1) + (sh.val + k) % O.per c.1) := by rw [hd]
              _ = (m.val * O.per c.1) * ((sh.val + k) / O.per c.1) + m.val * ((sh.val + k) % O.per c.1) := by ring
              _ = _ := by rw [hq]; ring
          rw [he, Nat.mul_add_mod]
        rw [hpow, mul_add, pow_add]; ring
      simp_rw [← O.equiv_apply c.1]
      rw [hshift j.val]
      by_cases ha : s ∣ m.val * O.per a
      · symm
        rw [Finset.sum_eq_single (⟨a, ha⟩ : O.Act m)]
        · simp [OrbitDecomp.blockMatrix]
        · intro b _ hb; simp [show a ≠ b.1 from fun h => hb (Subtype.ext h.symm)]
        · simp
      · have hrhs0 : ∑ b : O.Act m, (if a = b.1 then zinv ^ (m.val * j.val) else 0) *
            O.blockMatrix zinv T m b c = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [show a ≠ b.1 from fun h => ha (h ▸ b.2)]
        rw [hrhs0]
        set F := ∑ sh : Fin (O.per c.1),
          zinv ^ (m.val * sh.val) * T (O.rep a) (rot^[sh.val] (O.rep c.1))
        have hinvF : ∀ t : ℕ, F = zinv ^ (m.val * (t * O.per a)) * F := by
          intro t
          have hp : rot^[t * O.per a] (O.rep a) = O.rep a := by
            induction t with
            | zero => simp
            | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, O.rep_periodic, ih]
          have hs0 := hshift (t * O.per a)
          rw [hp] at hs0
          calc F = ∑ sh : Fin (O.per c.1),
                T (O.rep a) (O.equiv ⟨c.1, sh⟩) * zinv ^ (m.val * sh.val) :=
                Finset.sum_congr rfl fun sh _ => by rw [O.equiv_apply, mul_comm]
            _ = zinv ^ (m.val * (t * O.per a)) * F := hs0
        have hqF : ((s / O.per a : ℕ) : R) * F = 0 := by
          calc ((s / O.per a : ℕ) : R) * F = ∑ _t : Fin (s / O.per a), F := by simp
            _ = ∑ t : Fin (s / O.per a), zinv ^ (m.val * (t.val * O.per a)) * F :=
                Finset.sum_congr rfl fun t _ => hinvF t.val
            _ = (∑ t : Fin (s / O.per a), zinv ^ (m.val * (t.val * O.per a))) * F :=
                (Finset.sum_mul _ _ _).symm
            _ = 0 := by rw [hdft.zinv_sum_sublattice (O.per_pos a) (O.per_dvd a) ha, zero_mul]
        have hF0 : F = 0 := by
          have := congrArg (fun x => (O.per a : R) * invs * x) hqF
          have hu : (O.per a : R) * invs * ((s / O.per a : ℕ) : R) = 1 := by
            have hm : (O.per a : R) * ((s / O.per a : ℕ) : R) = (s : R) := by
              rw [← Nat.cast_mul, Nat.mul_div_cancel' (O.per_dvd a)]
            linear_combination hdft.s_mul_invs + invs * hm
          linear_combination this - F * hu
        rw [hF0, mul_zero]
    · intro b _ hb; simp [hb]
    · simp
  have hWU : W * U = shiftProj s rot ζ invs m := by
    ext u v
    obtain ⟨⟨a, j₁⟩, rfl⟩ := O.equiv.surjective u
    have hw_eval : ∀ b : O.Act m, W (O.equiv ⟨a, j₁⟩) b =
        if a = b.1 then zinv ^ (m.val * j₁.val) else 0 := fun b => by
      dsimp only [W]
      generalize hp : O.equiv.symm (O.equiv ⟨a, j₁⟩) = p
      rw [Equiv.symm_apply_apply] at hp
      subst hp
      rfl
    simp only [Matrix.mul_apply, hw_eval, U, shiftProj]
    rw [O.equiv_apply]
    by_cases ha : s ∣ m.val * O.per a
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp only [↓reduceIte]
        rw [← mul_assoc, mul_comm (zinv ^ (m.val * j₁.val)) invs, mul_assoc, Finset.mul_sum]
        congr 1
        let e : Fin s ≃ Fin s :=
          { toFun := fun j => ⟨(j.val + j₁.val) % s, Nat.mod_lt _ hdft.hs⟩
            invFun := fun j => ⟨(j.val + (s - j₁.val % s)) % s, Nat.mod_lt _ hdft.hs⟩
            left_inv := fun j => Fin.ext (by dsimp; rw [Nat.mod_add_mod]; exact mod_add_cancel j.isLt hdft.hs)
            right_inv := fun j => Fin.ext (by dsimp; rw [Nat.mod_add_mod]; exact mod_sub_add_cancel j.isLt hdft.hs) }
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrot : rot^[(e j).val] (O.rep a) = rot^[j.val] (rot^[j₁.val] (O.rep a)) := by
          simp only [e, Equiv.coe_fn_mk]
          have hdiv := Nat.div_add_mod (j.val + j₁.val) s
          have hrk : ∀ n x, rot^[s * n] x = x := by
            intro n x; induction n with
            | zero => simp
            | succ n ih => rw [Nat.mul_succ, Function.iterate_add_apply, hrots, ih]
          rw [← Function.iterate_add_apply]
          conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hrk]
        rw [hrot]
        split_ifs
        · have hpow : ζ ^ (m.val * (e j).val) = ζ ^ (m.val * (j.val + j₁.val)) := by
            apply pow_eq_of_mod_period hdft.pow_s
            simp [e, Nat.mul_mod]
          rw [hpow, mul_add, pow_add]
          have hcan : zinv ^ (m.val * j₁.val) * ζ ^ (m.val * j₁.val) = 1 := by
            rw [← mul_pow, mul_comm, hdft.mul_inv, one_pow]
          linear_combination ζ ^ (m.val * j.val) * hcan
        · ring
      · intro b _ hb; simp [show a ≠ b.1 from fun h => hb (Subtype.ext h.symm)]
      · simp
    · have hlhs0 : ∑ b : O.Act m, (if a = b.1 then zinv ^ (m.val * j₁.val) else 0) *
          (invs * ∑ j : Fin s, if rot^[j.val] (O.rep b.1) = v then ζ ^ (m.val * j.val) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [show a ≠ b.1 from fun h => ha (h ▸ b.2)]
      rw [hlhs0]
      symm
      obtain ⟨⟨b, j₂⟩, rfl⟩ := O.equiv.surjective v
      rw [O.equiv_apply]
      by_cases hab : a = b
      · subst hab
        let e : Fin (s / O.per a) × Fin (O.per a) ≃ Fin s :=
          finProdFinEquiv.trans (finCongr (by rw [mul_comm]; exact Nat.mul_div_cancel' (O.per_dvd a)))
        refine mul_eq_zero_of_right _ ?_
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        let r₀ : Fin (O.per a) := ⟨(j₂.val + (O.per a - j₁.val)) % O.per a, Nat.mod_lt _ (O.per_pos a)⟩
        rw [Finset.sum_eq_single r₀]
        · have hterm : ∀ t : Fin (s / O.per a),
              (if rot^[(e (t, r₀)).val] (rot^[j₁.val] (O.rep a)) = rot^[j₂.val] (O.rep a)
               then ζ ^ (m.val * (e (t, r₀)).val) else 0) =
              ζ ^ (m.val * r₀.val) * ζ ^ (m.val * (t.val * O.per a)) := by
            intro t
            have hv : (e (t, r₀)).val = t.val * O.per a + r₀.val := by simp [e]; ring
            rw [if_pos]
            · rw [hv, mul_add, pow_add, mul_comm]
            · rw [hv, ← Function.iterate_add_apply, O.iterate_mod]
              congr 1
              have := j₁.isLt; have := j₂.isLt
              simp only [r₀]
              rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_add_mod,
                show j₂.val + (O.per a - j₁.val) + j₁.val = j₂.val + O.per a by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j₂.isLt]
          simp_rw [hterm, ← Finset.mul_sum, hdft.sum_sublattice (O.per_pos a) (O.per_dvd a) ha,
            mul_zero]
        · intro r _ hr
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [if_neg]; intro h
          have hv : (e (t, r)).val = t.val * O.per a + r.val := by simp [e]; ring
          rw [hv, ← Function.iterate_add_apply, O.iterate_mod,
            ← O.equiv_apply a ⟨_, Nat.mod_lt _ (O.per_pos a)⟩, ← O.equiv_apply a j₂] at h
          have hmod := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (O.equiv.injective h)).2)
          simp only at hmod
          rw [add_assoc, Nat.mul_add_mod_self_right] at hmod
          apply hr
          ext
          simp only [r₀]
          have hc := congrArg (fun z => (z + (O.per a - j₁.val)) % O.per a) hmod
          dsimp only at hc
          rw [Nat.mod_add_mod,
            show r.val + j₁.val + (O.per a - j₁.val) = r.val + O.per a by have := j₁.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt] at hc
          exact hc
        · simp
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
        rw [if_neg]; intro h
        rw [← Function.iterate_add_apply, O.iterate_mod, ← O.equiv_apply a ⟨_, Nat.mod_lt _ (O.per_pos a)⟩,
          ← O.equiv_apply b j₂] at h
        exact hab (Sigma.mk.inj (O.equiv.injective h)).1
  have hTW_pow : T ^ r * W = W * O.blockMatrix zinv T m ^ r := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hTW, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  calc (O.blockMatrix zinv T m ^ r).trace
      = (U * W * O.blockMatrix zinv T m ^ r).trace := by rw [hUW, Matrix.one_mul]
    _ = (U * (T ^ r * W)).trace := by rw [Matrix.mul_assoc, hTW_pow]
    _ = (T ^ r * W * U).trace := Matrix.trace_mul_comm _ _
    _ = (T ^ r * shiftProj s rot ζ invs m).trace := by rw [Matrix.mul_assoc, hWU]

theorem sum_shiftProj {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    {s : ℕ} {rot : S ≃ S} (hrot_ord : ∀ u (j : Fin s), rot^[j.val] u = u → j.val = 0 → True)
    {ζ zinv invs : R} (hdft : HasShiftDFT s ζ zinv invs) :
    ∑ m : Fin s, shiftProj s rot ζ invs m = 1 := by
  ext u v
  simp only [Matrix.sum_apply, shiftProj, Matrix.one_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin s,
      ∑ m : Fin s, (if rot^[j.val] u = v then ζ ^ (m.val * j.val) else 0) =
        if j.val = 0 then (if u = v then (s : R) else 0) else 0 := by
    intro j
    by_cases hj : j.val = 0
    · simp [hj]
    · rw [if_neg hj]
      by_cases huv : rot^[j.val] u = v
      · simp only [if_pos huv]
        have hnd : ¬ (s ∣ j.val) := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj) j.isLt
        simpa [mul_comm] using hdft.orthog j.val hnd
      · exact Finset.sum_eq_zero fun _ _ => if_neg huv
  simp_rw [hterm]
  rw [Finset.sum_eq_single ⟨0, hdft.hs⟩]
  · simp [mul_comm invs (s : R), hdft.s_mul_invs]
  · intro j _ hj; exact if_neg (fun h => hj (Fin.ext h))
  · simp

/-- **Minimal-orbit shift-Fourier trace decomposition:**
    `Tr(T^r) = ∑_{m=0}^{s-1} Tr(M_m^r)` for any `rot`-invariant matrix `T`. -/
theorem OrbitDecomp.trace_pow_eq_sum_blocks {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    {s : ℕ} {rot : S ≃ S} (hrots : ∀ u : S, rot^[s] u = u)
    (O : OrbitDecomp S s rot) {ζ zinv invs : R} (hdft : HasShiftDFT s ζ zinv invs)
    (T : Matrix S S R) (hT : ∀ u v, T (rot u) (rot v) = T u v) (r : ℕ) :
    (T ^ r).trace = ∑ m : Fin s, (O.blockMatrix zinv T m ^ r).trace := by
  simp_rw [O.trace_blockMatrix_pow hrots hdft T hT]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, sum_shiftProj (fun _ _ _ _ => trivial) hdft,
    Matrix.mul_one]

/-- Rotation-invariance of `cylTransfer` when `I` admits a shift-compatible permutation of edges. -/
theorem CylSpec.cylTransfer_rot_invariant {R : Type*} [CommRing R] (w : R)
    (cfg : CylSpec) (hs : 0 < cfg.s) (num den : ℕ)
    (hI : ∃ σ : Fin cfg.I.length ≃ Fin cfg.I.length, ∀ e : Fin cfg.I.length,
      let p := cfg.I.get e
      let q := cfg.I.get (σ e)
      (cfg.shiftVert hs p.1 ⟨1 % cfg.s, Nat.mod_lt _ hs⟩ = q.1 ∧
       cfg.shiftVert hs p.2 ⟨1 % cfg.s, Nat.mod_lt _ hs⟩ = q.2) ∨
      (cfg.shiftVert hs p.1 ⟨1 % cfg.s, Nat.mod_lt _ hs⟩ = q.2 ∧
       cfg.shiftVert hs p.2 ⟨1 % cfg.s, Nat.mod_lt _ hs⟩ = q.1))
    (u v : Fin cfg.s → ZMod 3) :
    cfg.cylTransfer w hs num den (rotState hs u) (rotState hs v) =
      cfg.cylTransfer w hs num den u v := by
  obtain ⟨σ, hσ⟩ := hI
  let rotI : Fin cfg.s ≃ Fin cfg.s :=
    { toFun := fun i => ⟨(i.val + 1) % cfg.s, Nat.mod_lt _ hs⟩
      invFun := fun i => ⟨(i.val + (cfg.s - 1 % cfg.s)) % cfg.s, Nat.mod_lt _ hs⟩
      left_inv := fun i => Fin.ext (by dsimp; rw [Nat.mod_add_mod]; exact mod_add_cancel i.isLt hs)
      right_inv := fun i => Fin.ext (by dsimp; rw [Nat.mod_add_mod]; exact mod_sub_add_cancel i.isLt hs) }
  simp only [cylTransfer, cylDiag]
  congr 1
  · congr 1
    · rw [← Equiv.prod_comp σ (fun e => (num : R) + (den : R) * w ^ (u (cfg.I.get e).1 + u (cfg.I.get e).2).val)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have h := hσ e
      simp only [rotState, Equiv.coe_fn_mk]
      have hs1 : ∀ x : Fin cfg.s,
          (⟨(x.val + 1) % cfg.s, Nat.mod_lt _ hs⟩ : Fin cfg.s) =
            cfg.shiftVert hs x ⟨1 % cfg.s, Nat.mod_lt _ hs⟩ := fun x =>
        Fin.ext (by simp [shiftVert, Nat.add_mod])
      rw [hs1 (cfg.I.get e).1, hs1 (cfg.I.get e).2]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm (u (cfg.I.get (σ e)).2)]
    · congr 1
      exact Equiv.prod_comp rotI (fun i => (num : R) + (den : R) * w ^ (u i).val)
  · rw [← Equiv.prod_comp rotI (fun i => ∏ q : Fin cfg.Sh.length,
      ((num : R) + (den : R) * w ^ (u i + v (cfg.shiftVert hs i (cfg.Sh.get q))).val))]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
    simp only [rotState, rotI, shiftVert, Equiv.coe_fn_mk]
    have hv : (⟨((i.val + (cfg.Sh.get q).val) % cfg.s + 1) % cfg.s, Nat.mod_lt _ hs⟩ : Fin cfg.s) =
        ⟨((i.val + 1) % cfg.s + (cfg.Sh.get q).val) % cfg.s, Nat.mod_lt _ hs⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega)
    rw [hv]

/-- Admissibility of `HasShiftDFT` inside a prime field `ZMod p` equipped with a primitive
    `s`-th root of unity `ζ` (since `ζ` has order `s`, `s ∣ p - 1`, so `p ∤ s`). -/
theorem hasShiftDFT_of_prime {p s : ℕ} [hp : Fact p.Prime] (hs : 0 < s)
    (ζ : ZMod p) (hζ : IsPrimitiveRoot ζ s) (hsp : ¬ (p ∣ s)) :
    HasShiftDFT s ζ ζ⁻¹ (s : ZMod p)⁻¹ where
  hs := hs
  mul_inv := mul_inv_cancel₀ (hζ.ne_zero hs.ne')
  pow_s := hζ.pow_eq_one
  s_mul_invs := mul_inv_cancel₀ (by
    intro h
    exact hsp ((ZMod.natCast_eq_zero_iff s p).mp h))
  orthog k hnd := by
    have hne : ζ ^ k ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one k h)
    have hgeom : (∑ j : Fin s, (ζ ^ k) ^ j.val) * (ζ ^ k - 1) = (ζ ^ k) ^ s - 1 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_mul]
    have hrhs : (ζ ^ k) ^ s - 1 = 0 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    rw [hrhs] at hgeom
    simpa [pow_mul] using (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- Specialization of the minimal-orbit shift-Fourier decomposition to prime fields `ZMod p`. -/
theorem trace_pow_eq_sum_blocks_zmod_prime {p s : ℕ} [Fact p.Prime] (hs : 0 < s)
    (O : OrbitDecomp (Fin s → ZMod 3) s (rotState hs))
    (ζ : ZMod p) (hζ : IsPrimitiveRoot ζ s) (hsp : ¬ (p ∣ s))
    (T : Matrix (Fin s → ZMod 3) (Fin s → ZMod 3) (ZMod p))
    (hT : ∀ u v, T (rotState hs u) (rotState hs v) = T u v) (r : ℕ) :
    (T ^ r).trace = ∑ m : Fin s, (O.blockMatrix ζ⁻¹ T m ^ r).trace :=
  O.trace_pow_eq_sum_blocks (rotState_pow_s hs) (hasShiftDFT_of_prime hs ζ hζ hsp) T hT r

/-! ### 5. `s = 7` Frobenius monomial similarity on `Sh = [0, 1, 2, 4]` -/

/-- Index-doubling permutation `π(u)_i = u_{2i mod 7}` on `Fin 7 → ZMod 3`. -/
def frob7Perm : (Fin 7 → ZMod 3) ≃ (Fin 7 → ZMod 3) where
  toFun u i := u ⟨(2 * i.val) % 7, by omega⟩
  invFun u i := u ⟨(4 * i.val) % 7, by omega⟩
  left_inv u := by funext i; exact congrArg u (Fin.ext (by dsimp; have := i.isLt; omega))
  right_inv u := by funext i; exact congrArg u (Fin.ext (by dsimp; have := i.isLt; omega))

theorem frob7Perm_conj_rot (j : ℕ) (u : Fin 7 → ZMod 3) :
    frob7Perm.symm ((rotState (by decide : 0 < 7))^[j] (frob7Perm u)) =
      (rotState (by decide : 0 < 7))^[2 * j] u := by
  funext i
  simp only [frob7Perm, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, rotState_iterate]
  exact congrArg u (Fin.ext (by dsimp; have := i.isLt; omega))

private theorem hs7 : (0 : ℕ) < 7 := by decide

/-- The `s = 7, I = [], Sh = [0, 1, 2, 4]` cylinder transfer matrix is `frob7Perm`-invariant. -/
theorem cylTransfer_frob7_invariant {R : Type*} [CommRing R] (w : R) (r L num den : ℕ)
    (u v : Fin 7 → ZMod 3) :
    let cfg : CylSpec := ⟨7, r, [], [0, 1, 2, 4], L⟩
    cfg.cylTransfer w hs7 num den (frob7Perm u) (frob7Perm v) =
      cfg.cylTransfer w hs7 num den u v := by
  intro cfg
  let mul2 : Fin 7 ≃ Fin 7 :=
    { toFun := fun i => ⟨(2 * i.val) % 7, by omega⟩
      invFun := fun i => ⟨(4 * i.val) % 7, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; have := i.isLt; omega)
      right_inv := fun i => Fin.ext (by dsimp; have := i.isLt; omega) }
  let shPerm : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := fun q => by fin_cases q <;> rfl
      right_inv := fun q => by fin_cases q <;> rfl }
  simp only [CylSpec.cylTransfer, CylSpec.cylDiag, cfg, List.length_nil, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul]
  congr 1
  · congr 1
    exact Equiv.prod_comp mul2 (fun i => (num : R) + (den : R) * w ^ (u i).val)
  · refine (Equiv.prod_comp mul2 (fun i => ∏ q : Fin 4,
      ((num : R) + (den : R) * w ^ (u i + v (CylSpec.shiftVert ⟨7, r, [], [0, 1, 2, 4], L⟩ hs7 i
        (([0, 1, 2, 4] : List (Fin 7)).get q))).val))).symm.trans ?_ |>.symm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Equiv.prod_comp shPerm (fun q =>
      (num : R) + (den : R) * w ^ (u (mul2 i) + v (CylSpec.shiftVert ⟨7, r, [], [0, 1, 2, 4], L⟩ hs7 (mul2 i)
        (([0, 1, 2, 4] : List (Fin 7)).get q))).val)]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [frob7Perm, mul2, shPerm, CylSpec.shiftVert, Equiv.coe_fn_mk]
    have hv : (⟨(2 * ((i.val + (([0, 1, 2, 4] : List (Fin 7)).get q).val) % 7)) % 7, by omega⟩ : Fin 7) =
        ⟨((2 * i.val) % 7 + (([0, 1, 2, 4] : List (Fin 7)).get ((![0, 2, 3, 1] : Fin 4 → Fin 4) q)).val) % 7, by omega⟩ := by
      apply Fin.ext; have := i.isLt; fin_cases q <;> simp <;> omega
    rw [hv]

/-- General monomial similarity trace collapse for `s = 7`: `Tr(M_{2m mod 7}^r) = Tr(M_m^r)`. -/
theorem frob7_block_trace_mul2 {R : Type*} [CommRing R]
    (O : OrbitDecomp (Fin 7 → ZMod 3) 7 (rotState hs7))
    {ζ zinv invs : R} (hdft : HasShiftDFT 7 ζ zinv invs)
    (T : Matrix (Fin 7 → ZMod 3) (Fin 7 → ZMod 3) R)
    (hTrot : ∀ u v, T (rotState hs7 u) (rotState hs7 v) = T u v)
    (hTfrob : ∀ u v, T (frob7Perm u) (frob7Perm v) = T u v)
    (r : ℕ) (m : Fin 7) :
    (O.blockMatrix zinv T ⟨(2 * m.val) % 7, by omega⟩ ^ r).trace =
      (O.blockMatrix zinv T m ^ r).trace := by
  classical
  rw [O.trace_blockMatrix_pow (rotState_pow_s hs7) hdft T hTrot,
      O.trace_blockMatrix_pow (rotState_pow_s hs7) hdft T hTrot]
  have hTrfrob : ∀ u v, (T ^ r) (frob7Perm u) (frob7Perm v) = (T ^ r) u v := by
    induction r with
    | zero => intro u v; simp [Matrix.one_apply]
    | succ r ih =>
      intro u v
      simp only [pow_succ, Matrix.mul_apply]
      rw [← Equiv.sum_comp frob7Perm]
      exact Finset.sum_congr rfl fun x _ => by rw [ih, hTfrob]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, shiftProj]
  rw [← Equiv.sum_comp frob7Perm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp frob7Perm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hTrfrob]
  congr 1; congr 1
  let mul4 : Fin 7 ≃ Fin 7 :=
    { toFun := fun j => ⟨(4 * j.val) % 7, by omega⟩
      invFun := fun j => ⟨(2 * j.val) % 7, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; have := j.isLt; omega)
      right_inv := fun j => Fin.ext (by dsimp; have := j.isLt; omega) }
  rw [← Equiv.sum_comp mul4]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconj : frob7Perm.symm ((rotState hs7)^[(mul4 j).val] (frob7Perm v)) =
      (rotState hs7)^[j.val] v := by
    rw [frob7Perm_conj_rot, rotState_iterate_mod]
    simp only [mul4, Equiv.coe_fn_mk]
    rw [show (2 * ((4 * j.val) % 7)) % 7 = j.val by have := j.isLt; omega]
  have hcond : (rotState hs7)^[(mul4 j).val] (frob7Perm v) = frob7Perm u ↔
      (rotState hs7)^[j.val] v = u := by
    constructor
    · intro h; rw [← hconj, h, Equiv.symm_apply_apply]
    · intro h; apply frob7Perm.symm.injective; rwa [hconj, Equiv.symm_apply_apply]
  rw [if_congr hcond _ rfl]
  apply pow_eq_of_mod_period hdft.pow_s
  exact (by decide : ∀ a b : Fin 7, (2 * a.val % 7) * (4 * b.val % 7) % 7 = a.val * b.val % 7) m j

/-- General monomial similarity trace collapse for `s = 7`: `Tr(M_{4m mod 7}^r) = Tr(M_m^r)`. -/
theorem frob7_block_trace_mul4 {R : Type*} [CommRing R]
    (O : OrbitDecomp (Fin 7 → ZMod 3) 7 (rotState hs7))
    {ζ zinv invs : R} (hdft : HasShiftDFT 7 ζ zinv invs)
    (T : Matrix (Fin 7 → ZMod 3) (Fin 7 → ZMod 3) R)
    (hTrot : ∀ u v, T (rotState hs7 u) (rotState hs7 v) = T u v)
    (hTfrob : ∀ u v, T (frob7Perm u) (frob7Perm v) = T u v)
    (r : ℕ) (m : Fin 7) :
    (O.blockMatrix zinv T ⟨(4 * m.val) % 7, by omega⟩ ^ r).trace =
      (O.blockMatrix zinv T m ^ r).trace := by
  have h1 := frob7_block_trace_mul2 O hdft T hTrot hTfrob r ⟨(2 * m.val) % 7, by omega⟩
  have h2 := frob7_block_trace_mul2 O hdft T hTrot hTfrob r m
  have heq : (⟨(2 * ((2 * m.val) % 7)) % 7, by omega⟩ : Fin 7) = ⟨(4 * m.val) % 7, by omega⟩ :=
    Fin.ext (by dsimp; have := m.isLt; omega)
  rw [heq] at h1
  exact h1.trans h2

/-- **`s = 7` Frobenius orbit collapse (UNIFIED-SPEC §2, Thm. 2):**
    For `Sh = [0, 1, 2, 4]`, `Tr(M_1^r) = Tr(M_2^r) = Tr(M_4^r)` and
    `Tr(M_3^r) = Tr(M_5^r) = Tr(M_6^r)`. -/
theorem frob7_coset_traces_eq {R : Type*} [CommRing R] (w : R)
    (O : OrbitDecomp (Fin 7 → ZMod 3) 7 (rotState hs7))
    {ζ zinv invs : R} (hdft : HasShiftDFT 7 ζ zinv invs)
    (r L num den : ℕ) :
    let cfg : CylSpec := ⟨7, r, [], [0, 1, 2, 4], L⟩
    let M := fun m : Fin 7 => O.blockMatrix zinv (cfg.cylTransfer w hs7 num den) m ^ r
    (M 1).trace = (M 2).trace ∧ (M 1).trace = (M 4).trace ∧
    (M 3).trace = (M 5).trace ∧ (M 3).trace = (M 6).trace ∧
    (cfg.cylTransfer w hs7 num den ^ r).trace =
      (M 0).trace + 3 * (M 1).trace + 3 * (M 3).trace := by
  intro cfg M
  have hrot : ∀ u v, cfg.cylTransfer w hs7 num den (rotState hs7 u)
      (rotState hs7 v) = cfg.cylTransfer w hs7 num den u v :=
    cfg.cylTransfer_rot_invariant w hs7 num den ⟨Equiv.refl _, fun e => e.elim0⟩
  have hfrob := cylTransfer_frob7_invariant w r L num den
  have h41 : (M 4).trace = (M 1).trace := frob7_block_trace_mul4 O hdft _ hrot hfrob r 1
  have h24 : (M 2).trace = (M 4).trace := frob7_block_trace_mul4 O hdft _ hrot hfrob r 4
  have h53 : (M 5).trace = (M 3).trace := frob7_block_trace_mul4 O hdft _ hrot hfrob r 3
  have h65 : (M 6).trace = (M 5).trace := frob7_block_trace_mul4 O hdft _ hrot hfrob r 5
  have hsum : (cfg.cylTransfer w hs7 num den ^ r).trace = ∑ m : Fin 7, (M m).trace :=
    O.trace_pow_eq_sum_blocks (rotState_pow_s hs7) hdft _ hrot r
  rw [Fin.sum_univ_seven] at hsum
  refine ⟨(h24.trans h41).symm, h41.symm, h53.symm, (h65.trans h53).symm, ?_⟩
  linear_combination hsum + h41 + h24 + h41 + h53 + h65 + h53

/-! ### 6. Nonnegative CRT uniqueness and single-modulus uniqueness -/

theorem dvd_list_prod_of_pairwise_coprime {a : ℤ} :
    ∀ {ms : List ℕ}, ms.Pairwise Nat.Coprime → (∀ m ∈ ms, (m : ℤ) ∣ a) → (ms.prod : ℤ) ∣ a
  | [], _, _ => one_dvd a
  | m :: ms, hpair, hdvd => by
    rw [List.prod_cons, Int.natCast_mul]
    rw [List.pairwise_cons] at hpair
    have hcop_nat : Nat.Coprime m ms.prod := Nat.coprime_list_prod_right_iff.mpr hpair.1
    have hcop : IsCoprime (m : ℤ) (ms.prod : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
    exact hcop.mul_dvd (hdvd m (List.mem_cons_self ..))
      (dvd_list_prod_of_pairwise_coprime hpair.2 fun x hx => hdvd x (List.mem_cons_of_mem _ hx))

/-- Nonnegative CRT uniqueness: two natural numbers strictly below `∏ m_i` (for pairwise coprime
    moduli `m_i`) that agree in every `ZMod m_i` are equal. -/
theorem crt_unique_nat {ms : List ℕ} (hcop : ms.Pairwise Nat.Coprime) {a b : ℕ}
    (ha : a < ms.prod) (hb : b < ms.prod)
    (hmod : ∀ m ∈ ms, (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hdvd : (ms.prod : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    apply dvd_list_prod_of_pairwise_coprime hcop
    intro m hm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp (by simpa using (hmod m hm).symm)
  obtain ⟨k, hk⟩ := hdvd
  have haZ : (a : ℤ) < (ms.prod : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (ms.prod : ℤ) := by exact_mod_cast hb
  have hk0 : k = 0 := by nlinarith
  have hab : (a : ℤ) = (b : ℤ) := by rw [hk0, mul_zero] at hk; exact sub_eq_zero.mp hk
  exact_mod_cast hab

/-- Corollary of `crt_unique_nat` for a duplicate-free list of primes. -/
theorem crt_unique_nat_primes {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    {a b : ℕ} (ha : a < ps.prod) (hb : b < ps.prod)
    (hmod : ∀ p ∈ ps, (a : ZMod p) = (b : ZMod p)) : a = b := by
  apply crt_unique_nat _ ha hb hmod
  exact hnodup.imp_of_mem fun {p q} hp hq hne => (hprime p hp).coprime_iff_not_dvd.mpr
    fun hd => hne (((Nat.prime_dvd_prime_iff_eq (hprime p hp) (hprime q hq)).mp hd))

/-- Single-modulus nonnegative uniqueness. -/
theorem nat_eq_of_zmod_eq {N a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : ZMod N) = (b : ZMod N)) :
    a = b :=
  crt_unique_nat (ms := [N]) (List.pairwise_singleton _ _) (by simpa using ha) (by simpa using hb)
    (by simpa using h)

/-- Cylindrical partition-function CRT uniqueness lemma. -/
theorem scaledZNat_cyl_eq_of_crt (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r)
    (num den V : ℕ) {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (hbound : 3 ^ (cfg.r * cfg.s) * (num + den) ^ (cfg.r * cfg.dPerLayer) < ps.prod)
    (hV : V < ps.prod)
    (hmod : ∀ p ∈ ps,
      ∃ (w : ZMod p) (hw : w ^ 2 + w + 1 = 0),
        (cfg.cylTransfer w hs num den ^ cfg.r).trace = (V : ZMod p)) :
    scaledZNat (cfg.cylMatrix hs hr) num den = V := by
  apply crt_unique_nat_primes hprime hnodup
    (lt_of_le_of_lt (scaledZNat_le _ _ _) hbound) hV
  intro p hp
  obtain ⟨w, hw, htr⟩ := hmod p hp
  rw [← cfg.trace_cylTransfer_pow_ring w hw hs hr num den, htr]

/-- Single-modulus ring certificate lemma for `scaledZNat (cfg.cylMatrix hs hr) num den = V`. -/
theorem scaledZNat_cyl_eq_of_ring_mod (cfg : CylSpec) (hs : 0 < cfg.s) (hr : 0 < cfg.r)
    (num den V N : ℕ)
    (hbound : 3 ^ (cfg.r * cfg.s) * (num + den) ^ (cfg.r * cfg.dPerLayer) < N)
    (hV : V < N)
    (w : ZMod N) (hw : w ^ 2 + w + 1 = 0)
    (htr : (cfg.cylTransfer w hs num den ^ cfg.r).trace = (V : ZMod N)) :
    scaledZNat (cfg.cylMatrix hs hr) num den = V := by
  apply nat_eq_of_zmod_eq (lt_of_le_of_lt (scaledZNat_le _ _ _) hbound) hV
  rw [← cfg.trace_cylTransfer_pow_ring w hw hs hr num den, htr]

end NorrellR2
