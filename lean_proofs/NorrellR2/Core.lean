/-
NorrellR2.Core
==============
Tier 1 (pure-kernel, zero `sorry`, zero `native_decide`) foundation for the unified
PNP-C006 + PNP-C007 development on the qutrit Norrell magic state.

Alignment note with Round-1 `StabRank`:
The definitions `omega3`, `stabPeriod`, `zeta`, `digitsP`, `affinePtP`, `quadPhaseP`,
`stabVecP`, `IsStabP`, `DecompCards`, `stabRank`, `stabRankP`, `IsProdStab3`,
`norScalar`, `norA`, `norB`, `norP`, `norrellAmp1`, `norrellVec`, `coordEquiv`, and
`norrellProdBound` reproduce verbatim the signatures in
`unitaryfoundation/stabrank` commit `f8b92ba730`
(`phase2_audit/stabrank/lean_proofs/LeanProofs/NorrellProductFamily.lean`,
SHA-256 prefix `9847007bd1a8`), kept standalone here so `phase2_audit/` stays
strictly untouched.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

namespace NorrellR2

open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Primitive cube root of unity `ω₃ = exp(2πi / 3)` -/

/-- The primitive third root of unity `ω = exp(2πi / 3) ∈ ℂ`. -/
noncomputable def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  decide +revert

theorem omega3_pow_three : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega3_ne_one : omega3 ≠ 1 := by
  unfold omega3
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨n, hn⟩ := hexp
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : (1 : ℂ) = 3 * (n : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI)
    linear_combination (3 : ℂ) * hn
  have h2 : (1 : ℤ) = 3 * n := by exact_mod_cast h1
  omega

theorem omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hfact : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    linear_combination omega3_pow_three
  exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr omega3_ne_one)

theorem omega3_ne_zero : omega3 ≠ 0 := Complex.exp_ne_zero _

theorem one_sub_omega3_ne_zero : (1 : ℂ) - omega3 ≠ 0 :=
  sub_ne_zero.mpr omega3_ne_one.symm

theorem one_sub_omega3_sq_ne_zero : (1 : ℂ) - omega3 ^ 2 ≠ 0 := by
  intro h
  have hsq : omega3 ^ 2 = 1 := by linear_combination -h
  have h1 : omega3 = 1 := by linear_combination omega3_pow_three - omega3 * hsq
  exact omega3_ne_one h1

theorem omega3_pow_eq_of_mod {a b : ℕ} (h : a % 3 = b % 3) : omega3 ^ a = omega3 ^ b := by
  rw [pow_eq_pow_mod a omega3_pow_three, pow_eq_pow_mod b omega3_pow_three, h]

theorem omega3_pow_mod (a : ℕ) : omega3 ^ a = omega3 ^ (a % 3) :=
  pow_eq_pow_mod a omega3_pow_three

theorem omega3_pow_zmod_add (a b : ZMod 3) :
    omega3 ^ (a + b).val = omega3 ^ a.val * omega3 ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  exact (omega3_pow_mod _).symm

theorem omega3_pow_zmod_mul (a b : ZMod 3) :
    omega3 ^ (a * b).val = (omega3 ^ a.val) ^ b.val := by
  rw [← pow_mul, ZMod.val_mul]
  exact (omega3_pow_mod _).symm

theorem omega3_pow_zmod_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    omega3 ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, omega3 ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, omega3_pow_zmod_add, ih]

theorem star_omega3 : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  unfold omega3
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  have h : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / 3) =
      (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) - 2 * Real.pi * Complex.I := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem omega3_pow_zmod_ne_one {a : ZMod 3} (ha : a ≠ 0) : omega3 ^ a.val ≠ 1 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · exact absurd rfl ha
  · simpa [ZMod.val_one] using omega3_ne_one
  · intro h
    rw [show (2 : ZMod 3).val = 2 from rfl] at h
    exact one_sub_omega3_sq_ne_zero (by linear_combination -h)

theorem omega3_pow_zmod_inj : Function.Injective (fun a : ZMod 3 => omega3 ^ a.val) := by
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  intro a b hab
  dsimp only at hab
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp only [hv0, hv1, hv2, pow_zero, pow_one] at hab
  · rfl
  · exact absurd hab.symm omega3_ne_one
  · exact absurd (by linear_combination hab) one_sub_omega3_sq_ne_zero
  · exact absurd hab omega3_ne_one
  · rfl
  · have h2 : omega3 * (omega3 - 1) = 0 := by linear_combination -hab
    exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left omega3_ne_zero)) omega3_ne_one
  · exact absurd (by linear_combination -hab) one_sub_omega3_sq_ne_zero
  · have h2 : omega3 * (omega3 - 1) = 0 := by linear_combination hab
    exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left omega3_ne_zero)) omega3_ne_one
  · rfl

theorem sum_zmod3 (f : ZMod 3 → ℂ) : ∑ u : ZMod 3, f u = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem third_sum_omega3_zmod (v : ZMod 3) :
    (1 / 3 : ℂ) * ∑ u : ZMod 3, omega3 ^ (u * v).val = if v = 0 then 1 else 0 := by
  rw [sum_zmod3]
  rcases zmod3_cases v with rfl | rfl | rfl
  · simp; norm_num
  · rw [if_neg (by decide)]
    have h1 : ((1 : ZMod 3) * 1).val = 1 := rfl
    have h2 : ((2 : ZMod 3) * 1).val = 2 := rfl
    simp only [zero_mul, ZMod.val_zero, pow_zero, h1, pow_one, h2]
    linear_combination (1 / 3 : ℂ) * omega3_sq_add_omega3_add_one
  · rw [if_neg (by decide)]
    have h1 : ((1 : ZMod 3) * 2).val = 2 := rfl
    have h2 : ((2 : ZMod 3) * 2).val = 1 := rfl
    simp only [zero_mul, ZMod.val_zero, pow_zero, h1, h2, pow_one]
    linear_combination (1 / 3 : ℂ) * omega3_sq_add_omega3_add_one

theorem sum_omega3_zmod_vec {h : ℕ} (v : Fin h → ZMod 3) :
    ∑ u : Fin h → ZMod 3, omega3 ^ (∑ r : Fin h, u r * v r).val =
      if v = 0 then (3 : ℂ) ^ h else 0 := by
  simp_rw [omega3_pow_zmod_sum]
  rw [← Fintype.prod_sum (fun r u => omega3 ^ (u * v r).val)]
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [if_neg hv]
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, v r₀ ≠ 0 := Function.ne_iff.mp hv
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    have h := third_sum_omega3_zmod (v r₀)
    rw [if_neg hr₀] at h
    linear_combination 3 * h

theorem char_orthog_zmod3 {h : ℕ} (v : Fin h → ZMod 3) :
    (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3, omega3 ^ (∑ r : Fin h, u r * v r).val =
      if v = 0 then 1 else 0 := by
  rw [sum_omega3_zmod_vec]
  split_ifs
  · rw [← mul_pow]; norm_num
  · simp

/-! ### 2. Stabilizer predicates and rank (aligned with `StabRank`) -/

/-- Phase period: `4` for qubits (`p = 2`), `p` for odd primes. -/
def stabPeriod : ℕ → ℕ
  | 2 => 4
  | p => p

theorem stabPeriod_three : stabPeriod 3 = 3 := rfl

/-- `ζ_D = exp(2πi / D)` with `D = stabPeriod p`. -/
noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (stabPeriod p : ℂ))

theorem zeta_three : zeta 3 = omega3 := by
  simp [zeta, omega3, stabPeriod]

/-- Computational-basis index to base-`p` digit string (exact `StabRank.digitsP`). -/
def digitsP (p n : ℕ) [NeZero p] : Fin (p ^ n) ≃ (Fin n → ZMod p) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)

/-- Affine support parameterization `y ↦ x₀ + Wᵀ y` over `ZMod p`. -/
def affinePtP {p n k : ℕ} (x0 : Fin n → ZMod p) (W : Fin k → Fin n → ZMod p)
    (y : Fin k → ZMod p) : Fin n → ZMod p :=
  fun i => x0 i + ∑ j, y j * W j i

/-- Quadratic phase exponent `Q(y) · (D / p) + l · y`. -/
def quadPhaseP {p k : ℕ} (Q : Fin k → Fin k → ZMod p) (l : Fin k → ZMod (stabPeriod p))
    (y : Fin k → ZMod p) : ℕ :=
  (stabPeriod p / p) * ∑ i, ∑ j, (Q i j).val * (y i).val * (y j).val
    + ∑ i, (l i).val * (y i).val

/-- Stabilizer state amplitude function on base-`p` digit strings. -/
noncomputable def stabVecP (p : ℕ) [NeZero p] (n k : ℕ) (x0 : Fin n → ZMod p)
    (W : Fin k → Fin n → ZMod p) (Q : Fin k → Fin k → ZMod p)
    (l : Fin k → ZMod (stabPeriod p)) : (Fin n → ZMod p) → ℂ :=
  fun x => ∑ y : Fin k → ZMod p,
    if x = affinePtP x0 W y then zeta p ^ quadPhaseP Q l y else 0

/-- `p`-dimensional qudit stabilizer-state predicate (exact `StabRank.IsStabP`). -/
def IsStabP (p : ℕ) [Fact p.Prime] {n : ℕ} (v : Fin (p ^ n) → ℂ) : Prop :=
  ∃ (c : ℂ) (k : ℕ) (x0 : Fin n → ZMod p) (W : Fin k → Fin n → ZMod p)
    (Q : Fin k → Fin k → ZMod p) (l : Fin k → ZMod (stabPeriod p)),
    c ≠ 0 ∧ Function.Injective (affinePtP x0 W) ∧
    v = fun idx => c * stabVecP p n k x0 W Q l (digitsP p n idx)

/-- Cardinalities of finite `IsStab`-spanning sets for `ψ`. -/
def DecompCards {ι : Type*} (IsStab : (ι → ℂ) → Prop) (ψ : ι → ℂ) : Set ℕ :=
  { k | ∃ S : Finset (ι → ℂ),
          S.card = k ∧ (∀ σ ∈ S, IsStab σ) ∧
          ψ ∈ Submodule.span ℂ (↑S : Set (ι → ℂ)) }

/-- Stabilizer rank relative to an arbitrary state predicate (exact `StabRank.Stabilizer.stabRank`). -/
noncomputable def stabRank {ι : Type*} (IsStab : (ι → ℂ) → Prop) (ψ : ι → ℂ) : ℕ :=
  sInf (DecompCards IsStab ψ)

/-- Qudit stabilizer rank `χ_p(ψ)` (exact `StabRank.stabRankP`). -/
noncomputable def stabRankP (p : ℕ) [Fact p.Prime] {n : ℕ} (v : Fin (p ^ n) → ℂ) : ℕ :=
  stabRank (IsStabP p) v

/-- Pure tensor product of `n` nonzero single-qutrit stabilizer states
    (exact `StabRank.IsProdStab3`). -/
def IsProdStab3 {n : ℕ} (v : Fin (3 ^ n) → ℂ) : Prop :=
  ∃ f : Fin n → (ZMod 3 → ℂ),
    (∀ i, IsStabP 3 (fun idx : Fin (3 ^ 1) => f i (digitsP 3 1 idx 0))) ∧
    v = fun idx => ∏ i, f i (digitsP 3 n idx i)

/-- Pure-product qutrit stabilizer rank `χ_prod(ψ)`. -/
noncomputable def prodStabRank {n : ℕ} (v : Fin (3 ^ n) → ℂ) : ℕ :=
  stabRank (IsProdStab3 (n := n)) v

theorem stabRank_le_of_decomp {ι : Type*} {IsStab : (ι → ℂ) → Prop} {ψ : ι → ℂ}
    {S : Finset (ι → ℂ)} (hstab : ∀ σ ∈ S, IsStab σ)
    (hspan : ψ ∈ Submodule.span ℂ (↑S : Set (ι → ℂ))) :
    stabRank IsStab ψ ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hstab, hspan⟩

theorem stabRank_le_of_family {ι κ : Type*} [Fintype κ]
    {IsStab : (ι → ℂ) → Prop}
    (σ : κ → (ι → ℂ)) (α : κ → ℂ) (hσ : ∀ j, IsStab (σ j))
    {ψ : ι → ℂ} (h : ψ = ∑ j, α j • σ j) :
    stabRank IsStab ψ ≤ Fintype.card κ := by
  classical
  refine le_trans (stabRank_le_of_decomp (S := Finset.univ.image σ) ?_ ?_)
    (le_trans Finset.card_image_le (by simp))
  · intro τ hτ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hτ
    exact hσ j
  · rw [h]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Every pure-product qutrit stabilizer state is an `n`-qutrit stabilizer state (`IsStabP 3`). -/
theorem IsProdStab3.toIsStabP {n : ℕ} {v : Fin (3 ^ n) → ℂ} (hv : IsProdStab3 v) :
    IsStabP 3 v := by
  classical
  obtain ⟨f, hf, rfl⟩ := hv
  choose c k x0 W Q l hc hinj hfeq using hf
  let e : (Σ i : Fin n, Fin (k i)) ≃ Fin (∑ i : Fin n, k i) :=
    (Fintype.equivFin (Σ i : Fin n, Fin (k i))).trans (finCongr (by rw [Fintype.card_sigma]; simp))
  let cTot : ℂ := ∏ i : Fin n, c i
  let kTot : ℕ := ∑ i : Fin n, k i
  let x0Tot : Fin n → ZMod 3 := fun i => x0 i 0
  let WTot : Fin kTot → Fin n → ZMod 3 := fun j i =>
    let p := e.symm j
    if h : p.1 = i then W p.1 p.2 0 else 0
  let QTot : Fin kTot → Fin kTot → ZMod 3 := fun j₁ j₂ =>
    let p₁ := e.symm j₁
    let p₂ := e.symm j₂
    if h : p₁.1 = p₂.1 then Q p₁.1 p₁.2 (h.symm ▸ p₂.2) else 0
  let lTot : Fin kTot → ZMod (stabPeriod 3) := fun j =>
    let p := e.symm j
    l p.1 p.2
  have hcTot : cTot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  let splitY : (Fin kTot → ZMod 3) ≃ (∀ i : Fin n, Fin (k i) → ZMod 3) :=
    { toFun := fun y i j => y (e ⟨i, j⟩)
      invFun := fun g idx => g (e.symm idx).1 (e.symm idx).2
      left_inv := fun y => funext fun idx => by simp
      right_inv := fun g => funext fun i => funext fun j => by
        dsimp only; generalize h : e.symm (e ⟨i, j⟩) = p
        rw [e.symm_apply_apply] at h; subst h; rfl }
  have haff : ∀ (y : Fin kTot → ZMod 3) (i : Fin n),
      affinePtP x0Tot WTot y i = affinePtP (x0 i) (W i) (splitY y i) 0 := by
    intro y i
    simp only [affinePtP, x0Tot, WTot, splitY, Equiv.coe_fn_mk]
    congr 1
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only; generalize h : e.symm (e ⟨i, j⟩) = p
      rw [e.symm_apply_apply] at h; subst h; simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi']
    · simp
  have hinjTot : Function.Injective (affinePtP x0Tot WTot) := by
    intro y₁ y₂ heq
    apply splitY.injective
    funext i
    apply hinj i
    funext z
    fin_cases z
    have hi := congrFun heq i
    rwa [haff, haff] at hi
  have hphase : ∀ y : Fin kTot → ZMod 3,
      quadPhaseP QTot lTot y = ∑ i : Fin n, quadPhaseP (Q i) (l i) (splitY y i) := by
    intro y
    simp only [quadPhaseP, stabPeriod_three, Nat.div_self (by decide : 0 < 3), one_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [← Equiv.sum_comp e, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j₂ _ => ?_
        dsimp only [QTot, splitY, Equiv.coe_fn_mk]
        generalize h1 : e.symm (e ⟨i, j₁⟩) = p₁
        generalize h2 : e.symm (e ⟨i, j₂⟩) = p₂
        rw [e.symm_apply_apply] at h1 h2; subst h1; subst h2
        simp
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j₂ _ => ?_
        simp [QTot, hi'.symm]
      · simp
    · rw [← Equiv.sum_comp e, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [lTot, splitY, Equiv.coe_fn_mk]
      generalize h : e.symm (e ⟨i, j⟩) = p
      rw [e.symm_apply_apply] at h; subst h; rfl
  refine ⟨cTot, kTot, x0Tot, WTot, QTot, lTot, hcTot, hinjTot, ?_⟩
  funext idx
  have hfval : ∀ i (z : ZMod 3),
      f i z = c i * stabVecP 3 1 (k i) (x0 i) (W i) (Q i) (l i) (fun _ => z) := by
    intro i z
    let idx1 : Fin (3 ^ 1) := (digitsP 3 1).symm (fun _ => z)
    have h1 := congrFun (hfeq i) idx1
    simpa [idx1] using h1
  simp_rw [hfval, Finset.prod_mul_distrib]
  congr 1
  simp only [stabVecP]
  rw [Fintype.prod_sum, ← Equiv.sum_comp splitY.symm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcond : (digitsP 3 n idx = affinePtP x0Tot WTot (splitY.symm y)) ↔
      ∀ i : Fin n, (fun _ : Fin 1 => digitsP 3 n idx i) = affinePtP (x0 i) (W i) (y i) := by
    constructor
    · intro h i
      funext z; fin_cases z
      have hi := congrFun h i
      simpa [haff] using hi
    · intro h
      funext i
      rw [haff]
      simpa using congrFun (h i) 0
  by_cases hcnd : digitsP 3 n idx = affinePtP x0Tot WTot (splitY.symm y)
  · rw [if_pos hcnd, hphase, ← Finset.prod_pow_eq_pow_sum]
    have hall := hcond.mp hcnd
    symm
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hall i]
  · rw [if_neg hcnd]
    have hex : ∃ i, (fun _ : Fin 1 => digitsP 3 n idx i) ≠ affinePtP (x0 i) (W i) (y i) :=
      Classical.not_forall.mp (mt hcond.mpr hcnd)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.prod_eq_zero_iff]; exact ⟨i₀, Finset.mem_univ i₀, if_neg hi₀⟩

theorem IsProdStab3.decompCards_nonempty {n : ℕ} (ψ : Fin (3 ^ n) → ℂ) :
    (DecompCards (IsProdStab3 (n := n)) ψ).Nonempty := by
  classical
  let basis : Fin (3 ^ n) → (Fin (3 ^ n) → ℂ) := fun a idx => if idx = a then 1 else 0
  have hbasis : ∀ a, IsProdStab3 (basis a) := by
    intro a
    refine ⟨fun i z => if z = digitsP 3 n a i then 1 else 0, fun i => ?_, ?_⟩
    · refine ⟨1, 0, fun _ => digitsP 3 n a i, Fin.elim0, fun j _ => Fin.elim0 j, Fin.elim0,
        one_ne_zero, Function.injective_of_subsingleton _, ?_⟩
      funext idx
      have haff0 : ∀ y, affinePtP (p := 3) (fun _ : Fin 1 => digitsP 3 n a i) Fin.elim0 y =
          fun _ => digitsP 3 n a i := by
        intro y; funext z; fin_cases z; simp [affinePtP]
      simp only [one_mul, stabVecP, Fintype.sum_unique, haff0, quadPhaseP, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, add_zero, pow_zero]
      have hiff : digitsP 3 1 idx = (fun _ => digitsP 3 n a i) ↔
          digitsP 3 1 idx 0 = digitsP 3 n a i :=
        ⟨fun h => congrFun h 0, fun h => funext fun z => by fin_cases z; exact h⟩
      by_cases h2 : digitsP 3 1 idx 0 = digitsP 3 n a i
      · rw [if_pos h2, if_pos (hiff.mpr h2)]
      · rw [if_neg h2, if_neg (mt hiff.mp h2)]
    · funext idx
      by_cases h : idx = a
      · subst h; simp [basis]
      · simp only [basis, if_neg h]
        have hd : digitsP 3 n idx ≠ digitsP 3 n a := fun he => h ((digitsP 3 n).injective he)
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)).symm
  have hspan : ψ = ∑ a : Fin (3 ^ n), ψ a • basis a := by
    funext idx
    simp [basis]
  exact ⟨(Finset.univ.image basis).card, Finset.univ.image basis, rfl,
    fun τ hτ => by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hτ; exact hbasis a,
    hspan ▸ Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩

theorem stabRankP_le_prodStabRank {n : ℕ} (ψ : Fin (3 ^ n) → ℂ) :
    stabRankP 3 ψ ≤ prodStabRank ψ := by
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ)
  rw [prodStabRank, stabRank, ← hcard]
  exact stabRank_le_of_decomp (fun σ hσ => (hstab σ hσ).toIsStabP) hspan

theorem prodStabRank_smul_le {n : ℕ} (c : ℂ) (ψ : Fin (3 ^ n) → ℂ) :
    prodStabRank (c • ψ) ≤ prodStabRank ψ := by
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ)
  change stabRank IsProdStab3 (c • ψ) ≤ sInf (DecompCards IsProdStab3 ψ)
  rw [← hcard]
  exact stabRank_le_of_decomp hstab (Submodule.smul_mem _ c hspan)

theorem prodStabRank_smul_eq {n : ℕ} {c : ℂ} (hc : c ≠ 0) (ψ : Fin (3 ^ n) → ℂ) :
    prodStabRank (c • ψ) = prodStabRank ψ := by
  apply le_antisymm (prodStabRank_smul_le c ψ)
  have h := prodStabRank_smul_le c⁻¹ (c • ψ)
  simpa [smul_smul, inv_mul_cancel₀ hc] using h

theorem prodStabRank_add_le {n : ℕ} (ψ₁ ψ₂ : Fin (3 ^ n) → ℂ) :
    prodStabRank (ψ₁ + ψ₂) ≤ prodStabRank ψ₁ + prodStabRank ψ₂ := by
  classical
  obtain ⟨S₁, hc₁, hs₁, hsp₁⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ₁)
  obtain ⟨S₂, hc₂, hs₂, hsp₂⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ₂)
  refine le_trans (stabRank_le_of_decomp (S := S₁ ∪ S₂) ?_ ?_) (by
    change (S₁ ∪ S₂).card ≤ sInf _ + sInf _
    rw [← hc₁, ← hc₂]; exact Finset.card_union_le S₁ S₂)
  · intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact hs₁ σ h
    · exact hs₂ σ h
  · exact Submodule.add_mem _
      (Submodule.span_mono (by simp) hsp₁)
      (Submodule.span_mono (by simp) hsp₂)

theorem prodStabRank_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin (3 ^ n) → ℂ)) :
    prodStabRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, prodStabRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero]
    exact Nat.eq_zero_of_le_zero (stabRank_le_of_decomp (S := ∅) (by simp) (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (prodStabRank_add_le _ _) (Nat.add_le_add_left ih _)

theorem prodStabRank_zero_qutrit (ψ : Fin (3 ^ 0) → ℂ) : prodStabRank ψ ≤ 1 := by
  let oneVec : Fin (3 ^ 0) → ℂ := fun _ => 1
  have hone : IsProdStab3 oneVec := ⟨Fin.elim0, fun i => Fin.elim0 i, by funext idx; simp [oneVec]⟩
  have h : ψ = ψ 0 • oneVec := by funext idx; fin_cases idx; simp [oneVec]
  simpa using stabRank_le_of_decomp (S := {oneVec}) (by simpa using hone)
    (h ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Coordinate permutation preserves `IsProdStab3`. -/
theorem IsProdStab3.comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) {v : Fin (3 ^ n) → ℂ}
    (hv : IsProdStab3 v) :
    IsProdStab3 (fun idx => v ((digitsP 3 n).symm (digitsP 3 n idx ∘ e))) := by
  obtain ⟨f, hf, rfl⟩ := hv
  refine ⟨fun i => f (e.symm i), fun i => hf (e.symm i), ?_⟩
  funext idx
  simp only [Equiv.apply_symm_apply, Function.comp_apply]
  exact (Equiv.prod_comp e.symm (fun j => f j (digitsP 3 n idx (e j)))).symm.trans (by simp)

/-- Coordinate permutation preserves `prodStabRank`. -/
theorem prodStabRank_comp_equiv_le {n : ℕ} (e : Fin n ≃ Fin n) (ψ : Fin (3 ^ n) → ℂ) :
    prodStabRank (fun idx => ψ ((digitsP 3 n).symm (digitsP 3 n idx ∘ e))) ≤ prodStabRank ψ := by
  classical
  let perm : (Fin (3 ^ n) → ℂ) →ₗ[ℂ] (Fin (3 ^ n) → ℂ) :=
    { toFun := fun v idx => v ((digitsP 3 n).symm (digitsP 3 n idx ∘ e))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ)
  refine le_trans (stabRank_le_of_decomp (S := S.image perm) ?_ ?_) (by
    change (S.image perm).card ≤ sInf _; rw [← hcard]; exact Finset.card_image_le)
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    exact (hstab σ hσ).comp_equiv e
  · have hm := Submodule.apply_mem_span_image_of_mem_span perm hspan
    simpa [Finset.coe_image] using hm

/-- Tensor product of pure-product vectors along `Fin (a + b)`. -/
def prodVecAppend {a b : ℕ} (v : Fin (3 ^ a) → ℂ) (w : Fin (3 ^ b) → ℂ) :
    Fin (3 ^ (a + b)) → ℂ :=
  fun idx =>
    v ((digitsP 3 a).symm (fun i => digitsP 3 (a + b) idx (Fin.castAdd b i))) *
    w ((digitsP 3 b).symm (fun j => digitsP 3 (a + b) idx (Fin.natAdd a j)))

theorem IsProdStab3.append {a b : ℕ} {v : Fin (3 ^ a) → ℂ} {w : Fin (3 ^ b) → ℂ}
    (hv : IsProdStab3 v) (hw : IsProdStab3 w) :
    IsProdStab3 (prodVecAppend v w) := by
  obtain ⟨fv, hfv, rfl⟩ := hv
  obtain ⟨fw, hfw, rfl⟩ := hw
  refine ⟨Fin.addCases fv fw, fun i => Fin.addCases (motive := fun x =>
    IsStabP 3 (fun idx : Fin (3 ^ 1) => Fin.addCases fv fw x (digitsP 3 1 idx 0)))
    (fun j => by simpa using hfv j) (fun j => by simpa using hfw j) i, ?_⟩
  funext idx
  simp only [prodVecAppend, Equiv.apply_symm_apply, Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right]

theorem prodStabRank_append_le {a b : ℕ} (ψ₁ : Fin (3 ^ a) → ℂ) (ψ₂ : Fin (3 ^ b) → ℂ) :
    prodStabRank (prodVecAppend ψ₁ ψ₂) ≤ prodStabRank ψ₁ * prodStabRank ψ₂ := by
  classical
  obtain ⟨S₁, hc₁, hs₁, hsp₁⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ₁)
  obtain ⟨S₂, hc₂, hs₂, hsp₂⟩ := Nat.sInf_mem (IsProdStab3.decompCards_nonempty ψ₂)
  change stabRank IsProdStab3 (prodVecAppend ψ₁ ψ₂) ≤ sInf _ * sInf _
  rw [← hc₁, ← hc₂]
  let S := (S₁ ×ˢ S₂).image (fun p => prodVecAppend p.1 p.2)
  refine le_trans (stabRank_le_of_decomp (S := S) ?_ ?_)
    (le_trans Finset.card_image_le (by simp))
  · intro τ hτ
    obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.mp hτ
    exact (hs₁ σ₁ (Finset.mem_product.mp hp).1).append (hs₂ σ₂ (Finset.mem_product.mp hp).2)
  · rw [Finsupp.mem_span_iff_linearCombination] at hsp₁ hsp₂
    obtain ⟨c₁, rfl⟩ := hsp₁
    obtain ⟨c₂, rfl⟩ := hsp₂
    have heq : prodVecAppend (Finsupp.linearCombination ℂ (fun x : (↑S₁ : Set (Fin (3 ^ a) → ℂ)) => (x : Fin (3 ^ a) → ℂ)) c₁)
        (Finsupp.linearCombination ℂ (fun y : (↑S₂ : Set (Fin (3 ^ b) → ℂ)) => (y : Fin (3 ^ b) → ℂ)) c₂) =
        ∑ x ∈ c₁.support, ∑ y ∈ c₂.support, (c₁ x * c₂ y) • prodVecAppend x.1 y.1 := by
      funext idx
      simp only [prodVecAppend, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq]
    refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x.1, y.1), Finset.mem_product.mpr ⟨x.2, y.2⟩, rfl⟩)

/-- Tensoring a vector on `a` qutrits with any pure-product stabilizer state on `b` qutrits
    does not increase `prodStabRank`. -/
theorem prodStabRank_append_stab_le {a b : ℕ} (ψ : Fin (3 ^ a) → ℂ) {σ : Fin (3 ^ b) → ℂ}
    (hσ : IsProdStab3 σ) :
    prodStabRank (prodVecAppend ψ σ) ≤ prodStabRank ψ := by
  have h1 : prodStabRank σ ≤ 1 :=
    stabRank_le_of_decomp (S := {σ}) (by simpa using hσ) (Submodule.subset_span (by simp))
  exact le_trans (prodStabRank_append_le ψ σ) (by simpa using Nat.mul_le_mul_left _ h1)

/-! ### 3. Single-qutrit Norrell frame (aligned with `StabRank.NorrellProduct`) -/

/-- Normalization factor `√2 · √3 / 6 = 1 / √6`. -/
noncomputable def norScalar : ℂ :=
  (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) / 6

theorem norScalar_ne_zero : norScalar ≠ 0 := by
  unfold norScalar
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact div_ne_zero (mul_ne_zero h2 h3) (by norm_num)

/-- Integer coordinates `(1, 1, -2)` of the unnormalized `stabrank` Norrell vector. -/
def norZ : ZMod 3 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -2

/-- Unnormalized `stabrank` Norrell vector `A = (1, 1, -2)`. -/
def norA (v : ZMod 3) : ℂ := ((norZ v : ℤ) : ℂ)

/-- Unnormalized negated `|+⟩` vector `B = (-1, -1, -1)`. -/
def norB (_ : ZMod 3) : ℂ := -1

/-- The three phase-twisted atoms `P(k) = A + ω₃^k · B`. -/
noncomputable def norP (k : ZMod 3) (v : ZMod 3) : ℂ :=
  norA v + omega3 ^ k.val * norB v

/-- Normalized 1-qutrit Norrell state `|N_stab⟩ = (|0⟩ + |1⟩ - 2|2⟩) / √6`. -/
noncomputable def norrellAmp1 (v : ZMod 3) : ℂ :=
  norScalar * norA v

/-- Normalized `m`-copy Norrell tensor power `|N_stab⟩^{⊗m}`. -/
noncomputable def norrellVec (m : ℕ) : Fin (3 ^ m) → ℂ :=
  fun idx => ∏ i, norrellAmp1 (digitsP 3 m idx i)

/-- Unnormalized `m`-copy Norrell tensor power `A^{⊗m}`. -/
def norAPowVec (m : ℕ) : Fin (3 ^ m) → ℂ :=
  fun idx => ∏ i, norA (digitsP 3 m idx i)

theorem norrellVec_eq_smul_norAPowVec (m : ℕ) :
    norrellVec m = (norScalar ^ m) • norAPowVec m := by
  funext idx
  simp [norrellVec, norrellAmp1, norAPowVec, Finset.prod_mul_distrib]

theorem prodStabRank_norrellVec (m : ℕ) :
    prodStabRank (norrellVec m) = prodStabRank (norAPowVec m) := by
  rw [norrellVec_eq_smul_norAPowVec]
  exact prodStabRank_smul_eq (pow_ne_zero m norScalar_ne_zero) _

private theorem affinePtP_id1_inj :
    Function.Injective (affinePtP (p := 3) (n := 1) (k := 1) 0 ![![1]]) := by
  intro y₁ y₂ h
  funext i; fin_cases i
  simpa [affinePtP] using congrFun h 0

private theorem stabVecP_1_1 (q : ZMod 3) (l : ZMod (stabPeriod 3)) (x : Fin 1 → ZMod 3) :
    stabVecP 3 1 1 0 ![![1]] ![![q]] ![l] x =
      omega3 ^ (q.val * (x 0).val * (x 0).val + l.val * (x 0).val) := by
  have hpt : ∀ y : Fin 1 → ZMod 3, affinePtP (p := 3) 0 ![![1]] y = y := by
    intro y; funext i; fin_cases i; simp [affinePtP]
  unfold stabVecP
  simp only [hpt]
  rw [Finset.sum_eq_single x]
  · simp [quadPhaseP, zeta_three, stabPeriod_three]
  · intro y _ hyx; rw [if_neg (Ne.symm hyx)]
  · simp

theorem norB_isStabP :
    IsStabP 3 (fun idx : Fin (3 ^ 1) => norB (digitsP 3 1 idx 0)) := by
  refine ⟨-1, 1, 0, ![![1]], ![![0]], ![0], by norm_num, affinePtP_id1_inj, ?_⟩
  funext idx
  rw [stabVecP_1_1]
  simp [norB]

theorem norP_isStabP (k : ZMod 3) :
    IsStabP 3 (fun idx : Fin (3 ^ 1) => norP k (digitsP 3 1 idx 0)) := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · refine ⟨-3, 0, ![2], Fin.elim0, fun i _ => Fin.elim0 i, Fin.elim0,
      by norm_num, Function.injective_of_subsingleton _, ?_⟩
    funext idx
    have haff0 : ∀ y, affinePtP (p := 3) ![2] Fin.elim0 y = ![2] := by
      intro y; funext i; fin_cases i; simp [affinePtP]
    simp only [stabVecP, Fintype.sum_unique, haff0, quadPhaseP, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, add_zero, pow_zero]
    have hiff : digitsP 3 1 idx = ![2] ↔ digitsP 3 1 idx 0 = 2 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    by_cases h2 : digitsP 3 1 idx 0 = 2
    · rw [if_pos (hiff.mpr h2), h2]; simp [norP, norA, norZ, norB]; norm_num
    · rw [if_neg (mt hiff.mp h2)]
      generalize digitsP 3 1 idx 0 = v at h2
      rcases zmod3_cases v with rfl | rfl | rfl
      · simp [norP, norA, norZ, norB]
      · simp [norP, norA, norZ, norB]
      · exact absurd rfl h2
  · refine ⟨1 - omega3, 1, 0, ![![1]], ![![1]], ![2],
      one_sub_omega3_ne_zero, affinePtP_id1_inj, ?_⟩
    funext idx
    rw [stabVecP_1_1]
    generalize digitsP 3 1 idx 0 = v
    rcases zmod3_cases v with rfl | rfl | rfl
    · simp [norP, norA, norZ, norB, ZMod.val_one]; ring
    · rw [omega3_pow_eq_of_mod (b := 0) (by decide)]
      simp [norP, norA, norZ, norB, ZMod.val_one]; ring
    · rw [omega3_pow_eq_of_mod (b := 2) (by decide)]
      simp only [norP, norA, norZ, norB, Int.cast_neg, Int.cast_ofNat, ZMod.val_one, pow_one]
      linear_combination omega3_pow_three - omega3_sq_add_omega3_add_one
  · refine ⟨1 - omega3 ^ 2, 1, 0, ![![1]], ![![2]], ![1],
      one_sub_omega3_sq_ne_zero, affinePtP_id1_inj, ?_⟩
    funext idx
    rw [stabVecP_1_1]
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    generalize digitsP 3 1 idx 0 = v
    rcases zmod3_cases v with rfl | rfl | rfl
    · simp [norP, norA, norZ, norB, hv2]; ring
    · rw [omega3_pow_eq_of_mod (a := (2 : ZMod 3).val * (1 : ZMod 3).val * (1 : ZMod 3).val
        + (1 : ZMod (stabPeriod 3)).val * (1 : ZMod 3).val) (b := 0) (by decide)]
      simp [norP, norA, norZ, norB, hv2]; ring
    · rw [omega3_pow_eq_of_mod (a := (2 : ZMod 3).val * (2 : ZMod 3).val * (2 : ZMod 3).val
        + (1 : ZMod (stabPeriod 3)).val * (2 : ZMod 3).val) (b := 1) (by decide)]
      simp only [norP, norA, norZ, norB, Int.cast_neg, Int.cast_ofNat, hv2, pow_one]
      linear_combination omega3_pow_three - omega3_sq_add_omega3_add_one

/-- Exact 1-qutrit expansion `norA = norP 0 - norB`. -/
theorem norA_eq_norP_zero_sub_norB (v : ZMod 3) : norA v = norP 0 v - norB v := by
  simp [norP]

theorem norP_sum_eq_three_norA (v : ZMod 3) :
    norP 0 v + norP 1 v + norP 2 v = 3 * norA v := by
  simp only [norP, ZMod.val_zero, pow_zero, ZMod.val_one, pow_one,
    show (2 : ZMod 3).val = 2 from rfl]
  linear_combination norB v * omega3_sq_add_omega3_add_one

theorem norP_weighted_sum_eq_three_norB (v : ZMod 3) :
    norP 0 v + omega3 ^ 2 * norP 1 v + omega3 * norP 2 v = 3 * norB v := by
  simp only [norP, ZMod.val_zero, pow_zero, ZMod.val_one, pow_one,
    show (2 : ZMod 3).val = 2 from rfl]
  linear_combination norA v * omega3_sq_add_omega3_add_one + 2 * norB v * omega3_pow_three

/-! ### 4. Computational frame and local-Clifford equivalence `-X₃² F₃` -/

/-- Computational-frame unnormalized Norrell state `A_std = (0, 1, 1)ᵀ`. -/
def norAStd : ZMod 3 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => 1

/-- Computational-frame `B_std = (1, 0, 0)ᵀ = |0⟩`. -/
def norBStd : ZMod 3 → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Computational-frame twisted atoms `P_std(c) = A_std + ω₃^c B_std = (ω₃^c, 1, 1)ᵀ`. -/
noncomputable def norPStd (c z : ZMod 3) : ℂ :=
  norAStd z + omega3 ^ c.val * norBStd z

/-- Quadratic-phase formula `P_std(c)[z] = ω₃^(2 c z² + c)`. -/
theorem norPStd_quad_phase (c z : ZMod 3) :
    norPStd c z = omega3 ^ (2 * c * z ^ 2 + c).val := by
  rcases zmod3_cases c with rfl | rfl | rfl <;> rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp [norPStd, norAStd, norBStd, show (2 : ZMod 3) + 1 = 0 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) * 2 = 1 by decide, show (2 : ZMod 3) ^ 2 = 1 by decide,
      show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) + 2 = 1 by decide]

/-- Single-qutrit Pauli shift `X₃ |k⟩ = |k + 1⟩`. -/
def X3Mat : Matrix (ZMod 3) (ZMod 3) ℂ :=
  fun j k => if j = k + 1 then 1 else 0

/-- Single-qutrit Fourier gate `F₃ = 3^{-1/2} (ω₃^{jk})_{j,k}`. -/
noncomputable def F3Mat : Matrix (ZMod 3) (ZMod 3) ℂ :=
  fun j k => (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (j * k).val

/-- Local-Clifford unitary `U = -X₃² F₃` mapping computational to `stabrank` frame. -/
noncomputable def cliffordU : Matrix (ZMod 3) (ZMod 3) ℂ :=
  -(X3Mat * X3Mat * F3Mat)

private theorem sqrt3_c_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private theorem sqrt3_c_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

theorem X3Mat_unitary : X3Mat.conjTranspose * X3Mat = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X3Mat, Matrix.one_apply, sum_zmod3]
  rcases zmod3_cases j with rfl | rfl | rfl <;> rcases zmod3_cases k with rfl | rfl | rfl <;>
    simp [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

theorem F3Mat_unitary : F3Mat.conjTranspose * F3Mat = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F3Mat, Matrix.one_apply,
    map_mul, map_inv₀, Complex.conj_ofReal, map_pow, star_omega3]
  have hterm : ∀ u : ZMod 3,
      (Real.sqrt 3 : ℂ)⁻¹ * (omega3 ^ 2) ^ (u * j).val * ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (u * k).val) =
        (1 / 3 : ℂ) * omega3 ^ (u * (k - j)).val := by
    intro u
    have hs : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = 1 / 3 := by
      rw [← mul_inv, ← sq, sqrt3_c_sq, one_div]
    have hp : (omega3 ^ 2) ^ (u * j).val * omega3 ^ (u * k).val = omega3 ^ (u * (k - j)).val := by
      rw [← pow_mul, ← pow_add]
      apply omega3_pow_eq_of_mod
      rcases zmod3_cases u with rfl | rfl | rfl <;>
        rcases zmod3_cases j with rfl | rfl | rfl <;>
        rcases zmod3_cases k with rfl | rfl | rfl <;> decide
    calc (Real.sqrt 3 : ℂ)⁻¹ * (omega3 ^ 2) ^ (u * j).val *
            ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (u * k).val)
        = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
            ((omega3 ^ 2) ^ (u * j).val * omega3 ^ (u * k).val) := by ring
      _ = (1 / 3 : ℂ) * omega3 ^ (u * (k - j)).val := by rw [hs, hp]
  trans ∑ u : ZMod 3, (1 / 3 : ℂ) * omega3 ^ (u * (k - j)).val
  · refine Finset.sum_congr rfl fun u _ => ?_
    simpa [F3Mat, Matrix.conjTranspose_apply, star_omega3, mul_comm j u] using hterm u
  · rw [← Finset.mul_sum, third_sum_omega3_zmod]
    by_cases h : j = k
    · subst h; simp
    · simp [h, sub_eq_zero, Ne.symm h]

/-- `-X₃² F₃` is unitary. -/
theorem cliffordU_unitary : cliffordU.conjTranspose * cliffordU = 1 := by
  have hnn : ∀ M : Matrix (ZMod 3) (ZMod 3) ℂ, - -M = M := neg_neg
  unfold cliffordU
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, hnn, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul]
  have hx : X3Matᴴ * X3Mat = 1 := X3Mat_unitary
  have hf : F3Matᴴ * F3Mat = 1 := F3Mat_unitary
  have h1 : X3Matᴴ * (X3Matᴴ * X3Mat) = X3Matᴴ := by rw [hx, Matrix.mul_one]
  have h2 : X3Matᴴ * X3Matᴴ * (X3Mat * X3Mat) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc X3Matᴴ, hx, Matrix.mul_one, hx]
  calc F3Matᴴ * (X3Matᴴ * X3Matᴴ) * (X3Mat * X3Mat * F3Mat)
      = F3Matᴴ * ((X3Matᴴ * X3Matᴴ) * (X3Mat * X3Mat)) * F3Mat := by simp only [Matrix.mul_assoc]
    _ = F3Matᴴ * 1 * F3Mat := by rw [h2]
    _ = F3Matᴴ * F3Mat := by rw [Matrix.mul_one]
    _ = 1 := hf

theorem cliffordU_apply (j k : ZMod 3) :
    cliffordU j k = -(Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ ((j + 1) * k).val := by
  simp only [cliffordU, Matrix.neg_apply, Matrix.mul_apply, X3Mat, F3Mat, sum_zmod3]
  rcases zmod3_cases j with rfl | rfl | rfl <;>
    simp only [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul]

/-- `-√3 · X₃² F₃` sends computational `A_std = (0, 1, 1)` to `stabrank` `norA = (1, 1, -2)`. -/
theorem cliffordU_mulVec_norAStd :
    ((Real.sqrt 3 : ℂ) • cliffordU).mulVec norAStd = norA := by
  funext j
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_zmod3, cliffordU_apply]
  have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ sqrt3_c_ne_zero
  rcases zmod3_cases j with rfl | rfl | rfl
  · simp only [norAStd, norA, norZ, Int.cast_one, mul_zero, zero_add, mul_one, one_mul,
      ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl, pow_one]
    linear_combination -(omega3 + omega3 ^ 2) * hs - omega3_sq_add_omega3_add_one
  · simp only [norAStd, norA, norZ, Int.cast_one, mul_zero, zero_add, mul_one,
      show (1 + 1 : ZMod 3) = 2 by decide, show (2 * 2 : ZMod 3) = 1 by decide,
      ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl, pow_one]
    linear_combination -(omega3 + omega3 ^ 2) * hs - omega3_sq_add_omega3_add_one
  · simp only [norAStd, norA, norZ, Int.cast_neg, Int.cast_ofNat, mul_zero, zero_add, mul_one,
      show (2 + 1 : ZMod 3) = 0 by decide, zero_mul, ZMod.val_zero, pow_zero]
    linear_combination -2 * hs

/-- `-√3 · X₃² F₃` sends computational `B_std = (1, 0, 0)` to `stabrank` `norB = (-1, -1, -1)`. -/
theorem cliffordU_mulVec_norBStd :
    ((Real.sqrt 3 : ℂ) • cliffordU).mulVec norBStd = norB := by
  funext j
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, sum_zmod3, cliffordU_apply,
    norBStd, norB, mul_zero, add_zero, mul_one, ZMod.val_zero, pow_zero]
  have hs : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ sqrt3_c_ne_zero
  linear_combination -hs

/-- `-√3 · X₃² F₃` sends `P_std(c)` to `norP c` for every `c ∈ ZMod 3`. -/
theorem cliffordU_mulVec_norPStd (c : ZMod 3) :
    ((Real.sqrt 3 : ℂ) • cliffordU).mulVec (norPStd c) = norP c := by
  have h : norPStd c = norAStd + omega3 ^ c.val • norBStd := by
    funext z; simp [norPStd]
  rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, cliffordU_mulVec_norAStd, cliffordU_mulVec_norBStd]
  funext z; simp [norP]

/-- Unitary `-X₃² F₃` sends normalized `|N_std⟩ = (1/√2) A_std` to `|N_stab⟩ = norrellAmp1`. -/
theorem cliffordU_mulVec_norrellStd :
    cliffordU.mulVec ((Real.sqrt 2 : ℂ)⁻¹ • norAStd) = norrellAmp1 := by
  have hA := cliffordU_mulVec_norAStd
  funext j
  have hj : (Real.sqrt 3 : ℂ) * cliffordU.mulVec norAStd j = norA j := by
    have := congrFun hA j
    simpa [Matrix.smul_mulVec] using this
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norrellAmp1, norScalar]
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp [h2ne]
  linear_combination 2 * (Real.sqrt 3 : ℂ) * hj - (Real.sqrt 3 : ℂ) * norA j * h2
    - 2 * cliffordU.mulVec norAStd j * sqrt3_c_sq

/-! ### 5. Overcomplete projective dictionary `D_m` and pairwise non-proportionality -/

/-- The 4 single-qutrit projective stabilizer atoms `D₁ = {B, P(0), P(1), P(2)}`. -/
inductive DictAtom : Type
  | B : DictAtom
  | P : ZMod 3 → DictAtom
  deriving DecidableEq

instance : Fintype DictAtom where
  elems := {DictAtom.B, DictAtom.P 0, DictAtom.P 1, DictAtom.P 2}
  complete a := by
    cases a with
    | B => simp
    | P c => rcases zmod3_cases c with rfl | rfl | rfl <;> simp

theorem card_dictAtom : Fintype.card DictAtom = 4 := by decide

/-- Equivalence `DictAtom ≃ Fin 4`. -/
def dictAtomEquivFin4 : DictAtom ≃ Fin 4 where
  toFun
    | .B => 0
    | .P c => ⟨c.val + 1, Nat.succ_lt_succ c.val_lt⟩
  invFun
    | 0 => .B
    | 1 => .P 0
    | 2 => .P 1
    | 3 => .P 2
  left_inv a := by
    cases a with
    | B => rfl
    | P c => rcases zmod3_cases c with rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Single-qutrit vector for an atom in `D₁` (in the `stabrank` frame). -/
noncomputable def dict1 : DictAtom → ZMod 3 → ℂ
  | .B => norB
  | .P c => norP c

/-- Single-qutrit vector for an atom in `D₁` (in the computational frame). -/
noncomputable def dict1Std : DictAtom → ZMod 3 → ℂ
  | .B => norBStd
  | .P c => norPStd c

theorem cliffordU_dict1Std (a : DictAtom) :
    ((Real.sqrt 3 : ℂ) • cliffordU).mulVec (dict1Std a) = dict1 a := by
  cases a with
  | B => exact cliffordU_mulVec_norBStd
  | P c => exact cliffordU_mulVec_norPStd c

/-- Every atom in `D₁` is a nonzero vector in `ℂ³`. -/
theorem dict1_ne_zero (a : DictAtom) : ∃ z : ZMod 3, dict1 a z ≠ 0 := by
  cases a with
  | B => exact ⟨0, by simp [dict1, norB]⟩
  | P c =>
    rcases zmod3_cases c with rfl | rfl | rfl
    · exact ⟨2, by simp [dict1, norP, norA, norZ, norB]; norm_num⟩
    · exact ⟨0, by
        simpa [dict1, norP, norA, norZ, norB, ZMod.val_one, sub_eq_add_neg]
          using one_sub_omega3_ne_zero⟩
    · refine ⟨0, ?_⟩
      simpa [dict1, norP, norA, norZ, norB, show (2 : ZMod 3).val = 2 from rfl, sub_eq_add_neg]
        using one_sub_omega3_sq_ne_zero

theorem dict1Std_not_proportional {a b : DictAtom} (hab : a ≠ b) (c : ℂ) :
    dict1Std a ≠ c • dict1Std b := by
  intro heq
  cases a <;> cases b
  · exact hab rfl
  · have h1 := congrFun heq 1
    simp [dict1Std, norBStd, norPStd, norAStd] at h1
    have h0 := congrFun heq 0
    simp [dict1Std, norBStd, norPStd, norAStd, ← h1] at h0
  · have h1 := congrFun heq 1
    simp [dict1Std, norBStd, norPStd, norAStd] at h1
  · rename_i c₁ c₂
    have h1 := congrFun heq 1
    simp [dict1Std, norPStd, norAStd, norBStd] at h1
    have h0 := congrFun heq 0
    simp [dict1Std, norPStd, norAStd, norBStd, h1.symm] at h0
    exact hab (congrArg DictAtom.P (omega3_pow_zmod_inj h0))

/-- Elements of `D₁` are pairwise non-proportional in `ℂ³`. -/
theorem dict1_not_proportional {a b : DictAtom} (hab : a ≠ b) (c : ℂ) :
    dict1 a ≠ c • dict1 b := by
  intro heq
  apply dict1Std_not_proportional hab c
  have h1 : ((Real.sqrt 3 : ℂ) • cliffordU).mulVec (dict1Std a) =
      ((Real.sqrt 3 : ℂ) • cliffordU).mulVec (c • dict1Std b) := by
    rw [Matrix.mulVec_smul, cliffordU_dict1Std, cliffordU_dict1Std, heq]
  have h2 := congrArg (fun v => ((Real.sqrt 3 : ℂ)⁻¹ • cliffordU.conjTranspose).mulVec v) h1
  simp only [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ sqrt3_c_ne_zero, one_smul, cliffordU_unitary, Matrix.one_mulVec] at h2
  exact h2

/-- The `m`-qutrit projective dictionary map `D_m = D₁^{⊗m} ⊂ (ℂ³)^{⊗m}`. -/
noncomputable def dictVec {m : ℕ} (d : Fin m → DictAtom) : Fin (3 ^ m) → ℂ :=
  fun idx => ∏ i : Fin m, dict1 (d i) (digitsP 3 m idx i)

theorem dictVec_isProdStab3 {m : ℕ} (d : Fin m → DictAtom) : IsProdStab3 (dictVec d) := by
  refine ⟨fun i => dict1 (d i), fun i => ?_, rfl⟩
  dsimp only
  rw [show d i = d i from rfl]
  cases hdi : d i
  · exact norB_isStabP
  · rename_i c; exact norP_isStabP c

/-- The `4^m` vectors in `D_m` are pairwise non-proportional in `(ℂ³)^{⊗m}` for every `m`. -/
theorem dictVec_not_proportional {m : ℕ} {d₁ d₂ : Fin m → DictAtom} (hne : d₁ ≠ d₂) (c : ℂ) :
    dictVec d₁ ≠ c • dictVec d₂ := by
  classical
  intro heq
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hne
  choose z₀ hz₀ using fun i : Fin m => dict1_ne_zero (d₁ i)
  let c₁ : ℂ := ∏ i ∈ (Finset.univ.erase r₀), dict1 (d₁ i) (z₀ i)
  let c₂ : ℂ := ∏ i ∈ (Finset.univ.erase r₀), dict1 (d₂ i) (z₀ i)
  have hc₁ : c₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz₀ i
  apply dict1_not_proportional hr₀ (c * c₂ * c₁⁻¹)
  funext z
  let dig : Fin m → ZMod 3 := Function.update z₀ r₀ z
  have hval := congrFun heq ((digitsP 3 m).symm dig)
  simp only [dictVec, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at hval
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)] at hval
  have hp₁ : ∏ i ∈ Finset.univ.erase r₀, dict1 (d₁ i) (dig i) = c₁ :=
    Finset.prod_congr rfl fun i hi => by simp [dig, (Finset.mem_erase.mp hi).1]
  have hp₂ : ∏ i ∈ Finset.univ.erase r₀, dict1 (d₂ i) (dig i) = c₂ :=
    Finset.prod_congr rfl fun i hi => by simp [dig, (Finset.mem_erase.mp hi).1]
  rw [hp₁, hp₂] at hval
  simp only [dig, Function.update_self] at hval
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hc₁]
  linear_combination hval

/-! ### 6. Triple-copy atom `Ψ₃(c) = X + ω₃^c Y` and general matrix Poisson identity `(P)` -/

/-- Triple-copy Norrell factor `X = A^{⊗3}`. -/
def norX (x0 x1 x2 : ZMod 3) : ℂ := norA x0 * norA x1 * norA x2

/-- Triple-copy `Y = B^{⊗3}`. -/
def norY (x0 x1 x2 : ZMod 3) : ℂ := norB x0 * norB x1 * norB x2

/-- Triple-copy phase-averaged atom `Ψ₃(c) = (1/3) ∑_{a ∈ 𝔽₃} P(a) ⊗ P(a) ⊗ P(a + c)`. -/
noncomputable def psi3 (c x0 x1 x2 : ZMod 3) : ℂ :=
  (1 / 3 : ℂ) * ∑ a : ZMod 3, norP a x0 * norP a x1 * norP (a + c) x2

/-- `Ψ₃(c) = X + ω₃^c Y`. -/
theorem psi3_eq (c x0 x1 x2 : ZMod 3) :
    psi3 c x0 x1 x2 = norX x0 x1 x2 + omega3 ^ c.val * norY x0 x1 x2 := by
  unfold psi3 norX norY
  have h2 := omega3_sq_add_omega3_add_one
  have h3 := omega3_pow_three
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rw [sum_zmod3]
  rcases zmod3_cases c with rfl | rfl | rfl <;>
    simp only [norP, add_zero, zero_add,
      show (1 : ZMod 3) + 1 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide,
      hv0, hv1, hv2, pow_zero, pow_one]
  · linear_combination
      (1 / 3 : ℂ) * (norA x0 * norA x1 * norB x2 + norA x0 * norB x1 * norA x2
        + norB x0 * norA x1 * norA x2 + norA x0 * norB x1 * norB x2
        + norB x0 * norA x1 * norB x2 + norB x0 * norB x1 * norA x2) * h2
      + (1 / 3 : ℂ) * (norA x0 * norB x1 * norB x2 + norB x0 * norA x1 * norB x2
        + norB x0 * norB x1 * norA x2) * omega3 * h3
      + (1 / 3 : ℂ) * (norB x0 * norB x1 * norB x2) * (2 + omega3 ^ 3) * h3
  · linear_combination
      (1 / 3 : ℂ) * (norA x0 * norA x1 * norB x2 + norA x0 * norB x1 * norA x2
        + norB x0 * norA x1 * norA x2 + norA x0 * norB x1 * norB x2
        + norB x0 * norA x1 * norB x2 + norB x0 * norB x1 * norA x2) * h2
      + (1 / 3 : ℂ) * (norA x0 * norB x1 * norB x2 + norB x0 * norA x1 * norB x2) * h3
      + (1 / 3 : ℂ) * (norB x0 * norB x1 * norA x2) * omega3 * h3
      + (2 / 3 : ℂ) * (norB x0 * norB x1 * norB x2) * omega3 * h3
  · linear_combination
      (1 / 3 : ℂ) * (norA x0 * norA x1 * norB x2 + norA x0 * norB x1 * norA x2
        + norB x0 * norA x1 * norA x2 + norA x0 * norB x1 * norB x2
        + norB x0 * norA x1 * norB x2 + norB x0 * norB x1 * norA x2) * h2
      + (1 / 3 : ℂ) * (norA x0 * norB x1 * norB x2 + norB x0 * norA x1 * norB x2) * h3
      + (1 / 3 : ℂ) * (norB x0 * norB x1 * norA x2) * omega3 * h3
      + (1 / 3 : ℂ) * (norB x0 * norB x1 * norB x2) * omega3 ^ 2 * h3

/-- 3-qutrit state vector `Ψ₃(c)`. -/
noncomputable def psi3Vec (c : ZMod 3) : Fin (3 ^ 3) → ℂ :=
  fun idx => psi3 c (digitsP 3 3 idx 0) (digitsP 3 3 idx 1) (digitsP 3 3 idx 2)

theorem prodStabRank_psi3Vec_le (c : ZMod 3) : prodStabRank (psi3Vec c) ≤ 3 := by
  let σ : ZMod 3 → Fin (3 ^ 3) → ℂ := fun a =>
    dictVec (fun b : Fin 3 => if b = 2 then DictAtom.P (a + c) else DictAtom.P a)
  have h := stabRank_le_of_family (IsStab := IsProdStab3) σ (fun _ => (1 / 3 : ℂ))
    (fun a => dictVec_isProdStab3 _) (ψ := psi3Vec c) (by
      funext idx
      simp only [psi3Vec, psi3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, σ, dictVec,
        Fin.prod_univ_three, dict1, Finset.mul_sum]
      simp)
  simpa using h

/-- Binary-indicator kernel predicate `H · 1_K = 0 (mod 3)`. -/
def inBinKer {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (K : Finset (Fin n)) : Prop :=
  ∀ r : Fin h, ∑ j ∈ K, H r j = 0

instance instDecidableInBinKer {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3))
    (K : Finset (Fin n)) : Decidable (inBinKer H K) :=
  Fintype.decidableForallFintype

/-- Indicator vector `1_K ∈ 𝔽₃^n`. -/
def indVec {n : ℕ} (K : Finset (Fin n)) : Fin n → ZMod 3 :=
  fun j => if j ∈ K then 1 else 0

theorem inBinKer_iff_mulVec {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3))
    (K : Finset (Fin n)) : inBinKer H K ↔ H.mulVec (indVec K) = 0 := by
  simp [inBinKer, funext_iff, Matrix.mulVec, dotProduct, indVec]

theorem inBinKer_empty {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) : inBinKer H ∅ := by
  intro r; simp

/-- Matrix character-averaging identity over arbitrary `H ∈ 𝔽₃^{h × n}` (no rank assumption). -/
theorem matrix_phase_avg {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3)) (X Y : Fin n → ℂ) :
    (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
        ∏ j : Fin n, (X j + omega3 ^ (∑ r : Fin h, u r * H r j).val * Y j) =
      ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (inBinKer H),
        (∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j) := by
  have hexp : ∀ u : Fin h → ZMod 3,
      ∏ j : Fin n, (X j + omega3 ^ (∑ r : Fin h, u r * H r j).val * Y j) =
        ∑ K : Finset (Fin n),
          omega3 ^ (∑ r : Fin h, u r * ∑ j ∈ K, H r j).val *
            ((∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j)) := by
    intro u
    simp_rw [add_comm (X _) (omega3 ^ _ * Y _)]
    rw [Finset.prod_add]
    simp only [Finset.powerset_univ, Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hpow : ∏ j ∈ K, omega3 ^ (∑ r : Fin h, u r * H r j).val =
        omega3 ^ (∑ r : Fin h, u r * ∑ j ∈ K, H r j).val := by
      rw [← omega3_pow_zmod_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum K _ _).symm
    rw [hpow, show (Finset.univ \ K : Finset (Fin n)) = Kᶜ from rfl]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ K : Finset (Fin n),
          (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
            omega3 ^ (∑ r : Fin h, u r * ∑ j ∈ K, H r j).val *
              ((∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j))
      = ∑ K : Finset (Fin n),
          ((1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
              omega3 ^ (∑ r : Fin h, u r * ∑ j ∈ K, H r j).val) *
            ((∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j)) := by
        refine Finset.sum_congr rfl fun K _ => by rw [← Finset.sum_mul, mul_assoc]
    _ = ∑ K : Finset (Fin n),
          (if (fun r => ∑ j ∈ K, H r j) = 0 then (1 : ℂ) else 0) *
            ((∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j)) := by
        refine Finset.sum_congr rfl fun K _ => by rw [char_orthog_zmod3]
    _ = ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (inBinKer H),
          (∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun K _ => ?_
        have hiff : (fun r => ∑ j ∈ K, H r j) = 0 ↔ inBinKer H K := funext_iff
        simp [hiff]

/-- Abstract general matrix Poisson identity `(P)` over arbitrary `H ∈ 𝔽₃^{h × n}`. -/
theorem matrix_poisson_abstract {h n : ℕ} (H : Matrix (Fin h) (Fin n) (ZMod 3))
    (X Y : Fin n → ℂ) :
    ∏ j : Fin n, X j =
      (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
          ∏ j : Fin n, (X j + omega3 ^ (∑ r : Fin h, u r * H r j).val * Y j)
        - ∑ K ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun K => K.Nonempty ∧ inBinKer H K),
            (∏ j ∈ Kᶜ, X j) * (∏ j ∈ K, Y j) := by
  have hsplit : (Finset.univ : Finset (Finset (Fin n))).filter (inBinKer H) =
      insert ∅ ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun K => K.Nonempty ∧ inBinKer H K)) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.nonempty_iff_ne_empty]
    by_cases hK : K = ∅
    · subst hK; simp [inBinKer_empty]
    · simp [hK]
  have havg := matrix_phase_avg H X Y
  rw [hsplit, Finset.sum_insert (by simp)] at havg
  simp only [Finset.compl_empty, Finset.prod_empty, mul_one] at havg
  linear_combination -havg

/-- Indexing equivalence splitting `Fin (3 * t + s)` into `t` triples and `s` singletons
    (exact `StabRank.NorrellProduct.coordEquiv`). -/
def coordEquiv (t s : ℕ) : (Fin t × Fin 3) ⊕ Fin s ≃ Fin (3 * t + s) :=
  ((finProdFinEquiv (m := t) (n := 3)).trans (finCongr (Nat.mul_comm t 3))).sumCongr
    (Equiv.refl (Fin s)) |>.trans finSumFinEquiv

theorem prod_coordEquiv {t s : ℕ} (g : Fin (3 * t + s) → ℂ) :
    ∏ p : Fin (3 * t + s), g p =
      (∏ i : Fin t,
          g (coordEquiv t s (Sum.inl (i, 0))) *
          g (coordEquiv t s (Sum.inl (i, 1))) *
          g (coordEquiv t s (Sum.inl (i, 2)))) *
        (∏ j : Fin s, g (coordEquiv t s (Sum.inr j))) := by
  rw [← Equiv.prod_comp (coordEquiv t s) g, Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_three]

/-- Exact single-stage ternary-code Poisson identity `(P)` on `(ℂ³)^{⊗(3t+s)}` for an
    arbitrary parity-check matrix `H : Matrix (Fin h) (Fin (t + s)) (ZMod 3)` (UNIFIED-SPEC §1). -/
theorem matrix_poisson_tensor {t s h : ℕ} (H : Matrix (Fin h) (Fin (t + s)) (ZMod 3))
    (idx : Fin (3 ^ (3 * t + s))) :
    let d : Fin (3 * t + s) → ZMod 3 := digitsP 3 (3 * t + s) idx
    let dT : Fin t → Fin 3 → ZMod 3 := fun i b => d (coordEquiv t s (Sum.inl (i, b)))
    let dS : Fin s → ZMod 3 := fun j => d (coordEquiv t s (Sum.inr j))
    norAPowVec (3 * t + s) idx =
      (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3,
          (∏ i : Fin t, psi3 (∑ r : Fin h, u r * H r (Fin.castAdd s i)) (dT i 0) (dT i 1) (dT i 2)) *
          (∏ j : Fin s, norP (∑ r : Fin h, u r * H r (Fin.natAdd t j)) (dS j))
        - ∑ K ∈ (Finset.univ : Finset (Finset (Fin (t + s)))).filter
              (fun K => K.Nonempty ∧ inBinKer H K),
            (∏ i ∈ Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∉ K),
                norX (dT i 0) (dT i 1) (dT i 2)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∈ K),
                norY (dT i 0) (dT i 1) (dT i 2)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd t j ∉ K), norA (dS j)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd t j ∈ K), norB (dS j)) := by
  intro d dT dS
  let X : Fin (t + s) → ℂ := Fin.addCases
    (fun i => norX (dT i 0) (dT i 1) (dT i 2))
    (fun j => norA (dS j))
  let Y : Fin (t + s) → ℂ := Fin.addCases
    (fun i => norY (dT i 0) (dT i 1) (dT i 2))
    (fun j => norB (dS j))
  have hlhs : norAPowVec (3 * t + s) idx = ∏ p : Fin (t + s), X p := by
    unfold norAPowVec
    rw [prod_coordEquiv, Fin.prod_univ_add]
    simp [X, norX, dT, dS, d]
  rw [hlhs, matrix_poisson_abstract H X Y]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [X, Y, psi3_eq]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [X, Y, norP]
  · refine Finset.sum_congr rfl fun K _ => ?_
    have hc : ∏ p ∈ Kᶜ, X p =
        (∏ i ∈ Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∉ K),
            norX (dT i 0) (dT i 1) (dT i 2)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd t j ∉ K), norA (dS j)) := by
      trans ∏ p : Fin (t + s), if p ∉ K then X p else 1
      · rw [← Finset.prod_filter]; congr 1; ext; simp
      · rw [Fin.prod_univ_add]; simp [X, Finset.prod_filter]
    have hm : ∏ p ∈ K, Y p =
        (∏ i ∈ Finset.univ.filter (fun i : Fin t => Fin.castAdd s i ∈ K),
            norY (dT i 0) (dT i 1) (dT i 2)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin s => Fin.natAdd t j ∈ K), norB (dS j)) := by
      trans ∏ p : Fin (t + s), if p ∈ K then Y p else 1
      · rw [← Finset.prod_filter]; congr 1; ext; simp
      · rw [Fin.prod_univ_add]; simp [Y, Finset.prod_filter]
    rw [hc, hm]
    ring

/-- The Round-1 `(t, s)` product stabilizer rank bound `R(t, s)`
    (exact `StabRank.NorrellProduct.norrellProdBound`). -/
def norrellProdBound (t s : ℕ) : ℕ :=
  3 ^ (t + 1) +
    ∑ j ∈ Finset.range (t + 1),
      ∑ l ∈ Finset.range (s + 1),
        if 3 ≤ (t - j) + (s - l) then t.choose j * s.choose l * 3 ^ j else 0

end NorrellR2
