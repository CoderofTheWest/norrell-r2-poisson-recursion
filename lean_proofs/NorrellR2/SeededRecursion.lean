/-
NorrellR2.SeededRecursion
=========================
Tier 1 (pure-kernel, zero `sorry`, zero `native_decide`) formalization of
`PNP-C006` Theorem 1(a) (UNIFIED-SPEC.md §2): Graph-Seeded Ternary-Code Poisson Recursion.

Proves:
- Binary-support weight enumerator `W_H`, partition function `Z_H`, and MacWilliams identity
  `Z_H H β = 3^h * W_H H β`.
- Implied seed hypotheses: `3 < β₀ < (3 + √21) / 2` and `(I2) : Z_H_re A β₀ < (β₀^2 / 3)^d₀`
  automatically entail `n₀ ≥ 1`, `d₀ ≥ 1`, `(I1) : 3^(n₀ + d₀) < β₀^d₀`, and `d₀ ≥ 4 * n₀ + 1`.
- Bounds and strict monotonicity of `sRandNat` and `D(u) = u + s₀(u) + s_rand(u)`.
- Block-diagonal `H₀ = [I_k ⊗ A | 0_q]` factorization of `W_{H₀}`.
- First-moment averaging over `B : Matrix (Fin s_rand) (Fin u) (ZMod 3)` via
  `Finset.exists_le_of_sum_le`.
- Strong induction giving `(prodStabRank (norrellVec (3 * t)) : ℝ) < C_exist * β₀^t` for all `t`.
- All-`m` remainder lift and `Filter.limsup` theorem
  `gammaNorrell ≤ gammaNorrellProd ≤ Real.log β₀ / (3 * Real.log 3)`.
-/
import NorrellR2.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.LiminfLimsup

namespace NorrellR2

open scoped BigOperators Matrix

/-! ### 1. Weight enumerator `W_H`, partition function `Z_H`, and MacWilliams identity -/

/-- Binary-support weight enumerator `W_H(β) = ∑_{K ⊆ [t], H 1_K = 0} β^{t - |K|}`. -/
def W_H {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) : ℝ :=
  ∑ K ∈ (Finset.univ : Finset (Finset (Fin t))).filter (inBinKer H), β ^ (t - K.card)

/-- MacWilliams character partition function `Z_H(β) = ∑_{u ∈ 𝔽₃^h} ∏_{i=1}^t (β + ω^{u·h_i})`. -/
noncomputable def Z_H {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) : ℂ :=
  ∑ u : Fin h → ZMod 3, ∏ i : Fin t, ((β : ℂ) + omega3 ^ (∑ r : Fin h, u r * H r i).val)

/-- Real part of `Z_H(β)` (equals `Z_H(β)` itself by MacWilliams). -/
noncomputable def Z_H_re {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) : ℝ :=
  (Z_H H β).re

/-- Finite-field MacWilliams identity: `Z_H(β) = 3^h · W_H(β)`. -/
theorem macWilliams {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) :
    Z_H H β = (3 : ℂ) ^ h * (W_H H β : ℂ) := by
  have havg := matrix_phase_avg H (fun _ : Fin t => (β : ℂ)) (fun _ : Fin t => (1 : ℂ))
  have hrhs :
      ∑ K ∈ (Finset.univ : Finset (Finset (Fin t))).filter (inBinKer H),
          (∏ _j ∈ Kᶜ, (β : ℂ)) * (∏ _j ∈ K, (1 : ℂ)) = (W_H H β : ℂ) := by
    unfold W_H
    push_cast
    refine Finset.sum_congr rfl fun K _ => ?_
    simp [Finset.card_compl, Fintype.card_fin]
  rw [hrhs] at havg
  have hZ : Z_H H β = ∑ u : Fin h → ZMod 3,
      ∏ j : Fin t, ((β : ℂ) + omega3 ^ (∑ r : Fin h, u r * H r j).val * 1) := by
    simp [Z_H]
  rw [hZ]
  have h3 : (3 : ℂ) ^ h * (1 / 3 : ℂ) ^ h = 1 := by rw [← mul_pow]; norm_num
  calc _ = ((3 : ℂ) ^ h * (1 / 3 : ℂ) ^ h) * _ := by rw [h3, one_mul]
    _ = (3 : ℂ) ^ h * ((1 / 3 : ℂ) ^ h * _) := by ring
    _ = (3 : ℂ) ^ h * (W_H H β : ℂ) := by rw [havg]

theorem Z_H_re_eq {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) :
    Z_H_re H β = 3 ^ h * W_H H β := by
  unfold Z_H_re
  rw [macWilliams]
  norm_cast

theorem Z_H_eq_ofReal {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) :
    Z_H H β = (Z_H_re H β : ℂ) := by
  rw [macWilliams, Z_H_re_eq]
  push_cast
  rfl

theorem W_H_sub_pow_eq {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) (β : ℝ) :
    W_H H β - β ^ t =
      ∑ K ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun K => K.Nonempty ∧ inBinKer H K),
        β ^ (t - K.card) := by
  unfold W_H
  have hsplit : (Finset.univ : Finset (Finset (Fin t))).filter (inBinKer H) =
      insert ∅ ((Finset.univ : Finset (Finset (Fin t))).filter
        (fun K => K.Nonempty ∧ inBinKer H K)) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.nonempty_iff_ne_empty]
    by_cases hK : K = ∅
    · subst hK; simp [inBinKer_empty]
    · simp [hK]
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

theorem W_H_ge_pow {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) {β : ℝ} (hβ : 0 ≤ β) :
    β ^ t ≤ W_H H β := by
  have hsub := W_H_sub_pow_eq H β
  have hnn : 0 ≤ W_H H β - β ^ t := by
    rw [hsub]
    exact Finset.sum_nonneg fun K _ => pow_nonneg hβ _
  linarith

theorem W_H_pos {h t : ℕ} (H : Matrix (Fin h) (Fin t) (ZMod 3)) {β : ℝ} (hβ : 0 < β) :
    0 < W_H H β :=
  lt_of_lt_of_le (pow_pos hβ t) (W_H_ge_pow H hβ.le)

theorem W_H_zero_rows {t : ℕ} (H : Matrix (Fin 0) (Fin t) (ZMod 3)) (β : ℝ) :
    W_H H β = (β + 1) ^ t := by
  have h := Z_H_re_eq H β
  have hz : Z_H_re H β = (β + 1) ^ t := by
    unfold Z_H_re Z_H
    have : (∑ u : Fin 0 → ZMod 3, ∏ _i : Fin t, ((β : ℂ) + omega3 ^ (∑ r : Fin 0, u r * H r _i).val)) =
        (((β + 1) ^ t : ℝ) : ℂ) := by
      simp
    rw [this, Complex.ofReal_re]
  linarith [pow_zero (3 : ℝ)]

/-! ### 2. Mean-field constant `β_mf` and automatic seed hypotheses -/

/-- Mean-field barrier constant `β_mf = (3 + √21) / 2`. -/
noncomputable def betaMF : ℝ := (3 + Real.sqrt 21) / 2

theorem betaMF_sq : betaMF ^ 2 = 3 * betaMF + 3 := by
  unfold betaMF
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]

theorem betaMF_lt_four : betaMF < 4 := by
  unfold betaMF
  have h : Real.sqrt 21 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem ratio_gt_one_of_lt_betaMF {β₀ : ℝ} (hlo : 3 < β₀) (hhi : β₀ < betaMF) :
    1 < 3 * (β₀ + 1) / β₀ ^ 2 := by
  have hpoly : β₀ ^ 2 < 3 * β₀ + 3 := by
    have hpos : 0 < betaMF - β₀ := sub_pos.mpr hhi
    have hsum : 3 < β₀ + betaMF := by linarith
    nlinarith [betaMF_sq]
  rw [one_lt_div (by positivity)]
  linarith

theorem div_three_pow_four_lt_three {β₀ : ℝ} (hlo : 3 < β₀) (hhi : β₀ < betaMF) :
    (β₀ / 3) ^ 4 < 3 := by
  have hsqrt : 360 * Real.sqrt 21 < 2232 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21), Real.sqrt_nonneg 21]
  have hmf4 : betaMF ^ 4 < 243 := by
    have h2 : betaMF ^ 2 = (15 + 3 * Real.sqrt 21) / 2 := by
      unfold betaMF; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
    have h4 : betaMF ^ 4 = (1656 + 360 * Real.sqrt 21) / 16 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
    linarith
  have hb4 : β₀ ^ 4 < 243 := lt_trans (pow_lt_pow_left₀ hhi (by linarith) (by decide)) hmf4
  rw [div_pow]
  linarith

/-- `(I2)` together with `3 < β₀ < β_mf` automatically implies `n₀ ≥ 1`, `d₀ ≥ 1`,
    `(I1) : 3^(n₀ + d₀) < β₀^d₀`, and `d₀ ≥ 4 * n₀ + 1`. -/
theorem seed_implied_hypotheses {n₀ d₀ : ℕ} (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    {β₀ : ℝ} (hlo : 3 < β₀) (hhi : β₀ < betaMF)
    (hI2 : Z_H_re A β₀ < (β₀ ^ 2 / 3) ^ d₀) :
    1 ≤ n₀ ∧ 1 ≤ d₀ ∧ (3 : ℝ) ^ (n₀ + d₀) < β₀ ^ d₀ ∧ 4 * n₀ + 1 ≤ d₀ := by
  have hβpos : 0 < β₀ := by linarith
  have hI1 : (3 : ℝ) ^ (n₀ + d₀) < β₀ ^ d₀ := by
    have hlb : (3 : ℝ) ^ n₀ * β₀ ^ d₀ ≤ Z_H_re A β₀ := by
      rw [Z_H_re_eq]
      exact mul_le_mul_of_nonneg_left (W_H_ge_pow A hβpos.le) (by positivity)
    have hlt : (3 : ℝ) ^ n₀ * β₀ ^ d₀ < (β₀ ^ 2 / 3) ^ d₀ := lt_of_le_of_lt hlb hI2
    rw [div_pow, lt_div_iff₀ (by positivity)] at hlt
    have h1 : (3 : ℝ) ^ (n₀ + d₀) * β₀ ^ d₀ < β₀ ^ d₀ * β₀ ^ d₀ := by
      calc (3 : ℝ) ^ (n₀ + d₀) * β₀ ^ d₀ = (3 : ℝ) ^ n₀ * β₀ ^ d₀ * (3 : ℝ) ^ d₀ := by
            rw [pow_add]; ring
        _ < (β₀ ^ 2) ^ d₀ := hlt
        _ = β₀ ^ d₀ * β₀ ^ d₀ := by rw [sq, mul_pow]
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hd0 : 1 ≤ d₀ := by
    by_contra h
    push_neg at h
    have hd : d₀ = 0 := by omega
    subst hd
    simp only [add_zero, pow_zero] at hI1
    have : (1 : ℝ) ≤ (3 : ℝ) ^ n₀ := one_le_pow₀ (by norm_num)
    linarith
  have hn0 : 1 ≤ n₀ := by
    by_contra h
    push_neg at h
    have hn : n₀ = 0 := by omega
    subst hn
    rw [Z_H_re_eq, pow_zero, one_mul, W_H_zero_rows] at hI2
    have hr := ratio_gt_one_of_lt_betaMF hlo hhi
    have hlt1 : β₀ ^ 2 / 3 < β₀ + 1 := by
      rw [one_lt_div (by positivity)] at hr; linarith
    have hle : (β₀ ^ 2 / 3) ^ d₀ < (β₀ + 1) ^ d₀ :=
      pow_lt_pow_left₀ hlt1 (by positivity) (by omega)
    linarith
  have hdens : 4 * n₀ + 1 ≤ d₀ := by
    by_contra h
    push_neg at h
    have hdle : d₀ ≤ 4 * n₀ := by omega
    have hb3gt : 1 < β₀ / 3 := by linarith
    have h1 : (β₀ / 3) ^ d₀ ≤ (β₀ / 3) ^ (4 * n₀) := pow_le_pow_right₀ hb3gt.le hdle
    have h2 : (β₀ / 3) ^ (4 * n₀) < (3 : ℝ) ^ n₀ := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ (div_three_pow_four_lt_three hlo hhi) (by positivity) (by omega)
    have h3 : (β₀ / 3) ^ d₀ < (3 : ℝ) ^ n₀ := lt_of_le_of_lt h1 h2
    rw [div_pow, div_lt_iff₀ (by positivity)] at h3
    rw [pow_add] at hI1
    linarith
  exact ⟨hn0, hd0, hI1, hdens⟩

/-! ### 3. Constants `M₀`, `C_exist`, `C_det`, and random-row schedule `sRandNat` -/

/-- Overhead factor `M₀ = (3 (β₀ + 1) / β₀²)^{d₀ - 1}`. -/
noncomputable def M0 (d₀ : ℕ) (β₀ : ℝ) : ℝ :=
  (3 * (β₀ + 1) / β₀ ^ 2) ^ (d₀ - 1)

theorem M0_ge_one (d₀ : ℕ) {β₀ : ℝ} (hlo : 3 < β₀) (hhi : β₀ < betaMF) :
    1 ≤ M0 d₀ β₀ :=
  one_le_pow₀ (ratio_gt_one_of_lt_betaMF hlo hhi).le

/-- Existential recursion prefactor `C_exist = ⌈12 M₀⌉`. -/
noncomputable def C_exist (d₀ : ℕ) (β₀ : ℝ) : ℕ :=
  Nat.ceil (12 * M0 d₀ β₀)

/-- Deterministic dual-potential recursion prefactor `C_det = ⌈24 M₀⌉`. -/
noncomputable def C_det (d₀ : ℕ) (β₀ : ℝ) : ℕ :=
  Nat.ceil (24 * M0 d₀ β₀)

theorem twelve_M0_le_C_exist (d₀ : ℕ) (β₀ : ℝ) : 12 * M0 d₀ β₀ ≤ (C_exist d₀ β₀ : ℝ) :=
  Nat.le_ceil _

theorem C_exist_ge_twelve (d₀ : ℕ) {β₀ : ℝ} (hlo : 3 < β₀) (hhi : β₀ < betaMF) :
    12 ≤ C_exist d₀ β₀ := by
  have h1 := M0_ge_one d₀ hlo hhi
  have h2 := twelve_M0_le_C_exist d₀ β₀
  exact_mod_cast (show (12 : ℝ) ≤ (C_exist d₀ β₀ : ℝ) by linarith)

theorem C_det_ge_twentyfour (d₀ : ℕ) {β₀ : ℝ} (hlo : 3 < β₀) (hhi : β₀ < betaMF) :
    24 ≤ C_det d₀ β₀ := by
  have h1 := M0_ge_one d₀ hlo hhi
  have h2 : 24 * M0 d₀ β₀ ≤ (C_det d₀ β₀ : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (24 : ℝ) ≤ (C_det d₀ β₀ : ℝ) by linarith)

/-- Unique random-row count `s_rand^{(C)}(u)` satisfying
    `2 (3 · den)^u · 3^{s₀(u) + s_rand} ≤ C · num^u < 2 (3 · den)^u · 3^{s₀(u) + s_rand + 1}`. -/
def sRandNat (n₀ d₀ num den C u : ℕ) : ℕ :=
  Nat.log 3 ((C * num ^ u) / (2 * (3 * den) ^ u * 3 ^ ((u / d₀) * n₀)))

/-- Total denominator exponent `D^{(C)}(u) = u + s₀(u) + s_rand^{(C)}(u)`. -/
def D_sched (n₀ d₀ num den C u : ℕ) : ℕ :=
  u + (u / d₀) * n₀ + sRandNat n₀ d₀ num den C u

private theorem sched_quot_ge {n₀ d₀ num den C u a : ℕ}
    (hd0 : 1 ≤ d₀) (hden : 1 ≤ den)
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hI1 : (3 : ℝ) ^ (n₀ + d₀) < ((num : ℝ) / (den : ℝ)) ^ d₀)
    (hC : 2 * a ≤ C) :
    a ≤ (C * num ^ u) / (2 * (3 * den) ^ u * 3 ^ ((u / d₀) * n₀)) := by
  set k := u / d₀
  set q := u % d₀
  have hu : u = k * d₀ + q := (Nat.div_add_mod' u d₀).symm
  have hbase_pos : 0 < 2 * (3 * den) ^ u * 3 ^ (k * n₀) := by positivity
  rw [Nat.le_div_iff_mul_le hbase_pos]
  suffices hR : ((a * (2 * (3 * den) ^ u * 3 ^ (k * n₀)) : ℕ) : ℝ) ≤ ((C * num ^ u : ℕ) : ℝ) by
    exact_mod_cast hR
  push_cast
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  set β₀ : ℝ := (num : ℝ) / (den : ℝ)
  have hnum : (num : ℝ) = β₀ * (den : ℝ) := by simp [β₀, hden_pos.ne']
  have hkd : (3 : ℝ) ^ (k * n₀) ≤ (β₀ / 3) ^ (k * d₀) := by
    rw [mul_comm k n₀, mul_comm k d₀, pow_mul, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_pow, le_div_iff₀ (by positivity), ← pow_add]
    exact hI1.le
  have hq : (1 : ℝ) ≤ (β₀ / 3) ^ q := one_le_pow₀ (by linarith)
  have hprod : (3 : ℝ) ^ (k * n₀) ≤ (β₀ / 3) ^ u := by
    rw [hu, pow_add]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ β₀ / 3) (k * d₀)]
  rw [div_pow, le_div_iff₀ (by positivity)] at hprod
  have hCR : (a : ℝ) * 2 ≤ (C : ℝ) := by exact_mod_cast (by omega : a * 2 ≤ C)
  rw [hnum, mul_pow, mul_pow]
  have hd_nn : (0 : ℝ) ≤ (den : ℝ) ^ u := by positivity
  have hstep1 : (a : ℝ) * (2 * ((3 : ℝ) ^ u * (den : ℝ) ^ u) * (3 : ℝ) ^ (k * n₀)) ≤
      (C : ℝ) * ((3 : ℝ) ^ u * (3 : ℝ) ^ (k * n₀) * (den : ℝ) ^ u) := by
    have : (a : ℝ) * 2 * ((3 : ℝ) ^ u * (3 : ℝ) ^ (k * n₀) * (den : ℝ) ^ u) ≤
        (C : ℝ) * ((3 : ℝ) ^ u * (3 : ℝ) ^ (k * n₀) * (den : ℝ) ^ u) := by gcongr
    linarith
  have hstep2 : (C : ℝ) * ((3 : ℝ) ^ u * (3 : ℝ) ^ (k * n₀) * (den : ℝ) ^ u) ≤
      (C : ℝ) * (β₀ ^ u * (den : ℝ) ^ u) := by
    gcongr; linarith
  linarith

theorem sRandNat_spec {n₀ d₀ num den C u : ℕ}
    (hd0 : 1 ≤ d₀) (hden : 1 ≤ den)
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hI1 : (3 : ℝ) ^ (n₀ + d₀) < ((num : ℝ) / (den : ℝ)) ^ d₀)
    (hC : 6 ≤ C) :
    let s0 := (u / d₀) * n₀
    let sr := sRandNat n₀ d₀ num den C u
    1 ≤ sr ∧
    2 * (3 * den) ^ u * 3 ^ (s0 + sr) ≤ C * num ^ u ∧
    C * num ^ u < 2 * (3 * den) ^ u * 3 ^ (s0 + sr + 1) := by
  intro s0 sr
  set base := 2 * (3 * den) ^ u * 3 ^ s0
  have hbase_pos : 0 < base := by positivity
  have hge3 : 3 ≤ (C * num ^ u) / base :=
    sched_quot_ge hd0 hden hlo hI1 (a := 3) (by omega)
  have hne : (C * num ^ u) / base ≠ 0 := by omega
  have hsr1 : 1 ≤ sr := by
    change 1 ≤ Nat.log 3 ((C * num ^ u) / base)
    exact (Nat.le_log_iff_pow_le (by decide) hne).mpr (by simpa using hge3)
  have hpow_le : 3 ^ sr ≤ (C * num ^ u) / base := Nat.pow_log_le_self 3 hne
  have hpow_lt : (C * num ^ u) / base < 3 ^ (sr + 1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨hsr1, ?_, ?_⟩
  · have := (Nat.le_div_iff_mul_le hbase_pos).mp hpow_le
    rw [show 2 * (3 * den) ^ u * 3 ^ (s0 + sr) = 3 ^ sr * base by simp [base, pow_add]; ring]
    exact this
  · have := (Nat.div_lt_iff_lt_mul hbase_pos).mp hpow_lt
    rw [show 2 * (3 * den) ^ u * 3 ^ (s0 + sr + 1) = 3 ^ (sr + 1) * base by
      simp [base, pow_add]; ring]
    exact this

theorem sRandNat_ge_two_det {n₀ d₀ num den C u : ℕ}
    (hd0 : 1 ≤ d₀) (hden : 1 ≤ den)
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hI1 : (3 : ℝ) ^ (n₀ + d₀) < ((num : ℝ) / (den : ℝ)) ^ d₀)
    (hC : 18 ≤ C) :
    2 ≤ sRandNat n₀ d₀ num den C u := by
  have hge9 := sched_quot_ge (u := u) hd0 hden hlo hI1 (a := 9) (by omega)
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num; exact hge9)

theorem D_sched_strictMono {n₀ d₀ num den C : ℕ}
    (hd0 : 1 ≤ d₀) (hden : 1 ≤ den)
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hI1 : (3 : ℝ) ^ (n₀ + d₀) < ((num : ℝ) / (den : ℝ)) ^ d₀)
    (hC : 6 ≤ C) :
    StrictMono (D_sched n₀ d₀ num den C) := by
  refine strictMono_nat_of_lt_succ fun u => ?_
  have h1 := sRandNat_spec (u := u) hd0 hden hlo hI1 hC
  have h2 := sRandNat_spec (u := u + 1) hd0 hden hlo hI1 hC
  have h3d : 3 * den < num := by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    have := (lt_div_iff₀ hden_pos).mp hlo
    exact_mod_cast this
  have hlt : 2 * den ^ (u + 1) * 3 ^ (D_sched n₀ d₀ num den C u + 1) <
      2 * den ^ (u + 1) * 3 ^ (D_sched n₀ d₀ num den C (u + 1) + 1) := by
    have ha : 2 * den ^ u * 3 ^ (D_sched n₀ d₀ num den C u) ≤ C * num ^ u := by
      convert h1.2.1 using 1
      simp only [D_sched, mul_pow, pow_add]; ring
    have hb : C * num ^ (u + 1) < 2 * den ^ (u + 1) * 3 ^ (D_sched n₀ d₀ num den C (u + 1) + 1) := by
      convert h2.2.2 using 1
      simp only [D_sched, mul_pow, pow_add]; ring
    calc 2 * den ^ (u + 1) * 3 ^ (D_sched n₀ d₀ num den C u + 1)
        = (3 * den) * (2 * den ^ u * 3 ^ (D_sched n₀ d₀ num den C u)) := by simp [pow_succ]; ring
      _ ≤ (3 * den) * (C * num ^ u) := Nat.mul_le_mul_left _ ha
      _ < num * (C * num ^ u) := Nat.mul_lt_mul_of_pos_right h3d (Nat.mul_pos (by omega) (pow_pos (by omega) u))
      _ = C * num ^ (u + 1) := by simp [pow_succ]; ring
      _ < _ := hb
  have hpow : 3 ^ (D_sched n₀ d₀ num den C u + 1) < 3 ^ (D_sched n₀ d₀ num den C (u + 1) + 1) :=
    Nat.lt_of_mul_lt_mul_left hlt
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow
  omega

theorem sRandNat_real_spec {n₀ d₀ num den C u : ℕ}
    (hd0 : 1 ≤ d₀) (hden : 1 ≤ den)
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hI1 : (3 : ℝ) ^ (n₀ + d₀) < ((num : ℝ) / (den : ℝ)) ^ d₀)
    (hC : 6 ≤ C) :
    let β₀ : ℝ := (num : ℝ) / (den : ℝ)
    let s0 := (u / d₀) * n₀
    let sr := sRandNat n₀ d₀ num den C u
    2 * (3 : ℝ) ^ (u + s0 + sr) ≤ (C : ℝ) * β₀ ^ u ∧
    (C : ℝ) * β₀ ^ u < 6 * (3 : ℝ) ^ (u + s0 + sr) := by
  intro β₀ s0 sr
  obtain ⟨_, h1, h2⟩ := sRandNat_spec (u := u) hd0 hden hlo hI1 hC
  have hden_pos : (0 : ℝ) < (den : ℝ) ^ u := by positivity
  have h1R : (2 : ℝ) * (3 * (den : ℝ)) ^ u * (3 : ℝ) ^ (s0 + sr) ≤ (C : ℝ) * (num : ℝ) ^ u := by
    exact_mod_cast h1
  have h2R : (C : ℝ) * (num : ℝ) ^ u < (2 : ℝ) * (3 * (den : ℝ)) ^ u * (3 : ℝ) ^ (s0 + sr + 1) := by
    exact_mod_cast h2
  constructor
  · rw [show (C : ℝ) * β₀ ^ u = ((C : ℝ) * (num : ℝ) ^ u) / (den : ℝ) ^ u by simp [β₀, div_pow]; ring]
    rw [le_div_iff₀ hden_pos]
    calc 2 * (3 : ℝ) ^ (u + s0 + sr) * (den : ℝ) ^ u
        = 2 * (3 * (den : ℝ)) ^ u * (3 : ℝ) ^ (s0 + sr) := by rw [mul_pow, pow_add, pow_add]; ring
      _ ≤ _ := h1R
  · rw [show (C : ℝ) * β₀ ^ u = ((C : ℝ) * (num : ℝ) ^ u) / (den : ℝ) ^ u by simp [β₀, div_pow]; ring]
    rw [div_lt_iff₀ hden_pos]
    calc (C : ℝ) * (num : ℝ) ^ u
        < 2 * (3 * (den : ℝ)) ^ u * (3 : ℝ) ^ (s0 + sr + 1) := h2R
      _ = 6 * (3 : ℝ) ^ (u + s0 + sr) * (den : ℝ) ^ u := by
          rw [mul_pow, pow_succ, pow_add, pow_add]; ring

/-! ### 4. Block-diagonal seed matrix `H₀ = [I_k ⊗ A | 0_q]` and vertical stacking -/

/-- Block-diagonal concatenation of `k` copies of `A ∈ 𝔽₃^{n₀ × d₀}` padded with `q` zero columns. -/
def blockSeed {n₀ d₀ : ℕ} (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3)) (k u : ℕ)
    (hd0 : 1 ≤ d₀) : Matrix (Fin (k * n₀)) (Fin u) (ZMod 3) :=
  fun r j =>
    let br := r.val / n₀
    let rr := r.val % n₀
    let bj := j.val / d₀
    let rj := j.val % d₀
    if h : br = bj ∧ rr < n₀ then A ⟨rr, h.2⟩ ⟨rj, Nat.mod_lt _ hd0⟩ else 0

/-- Partition function factorization `Z_{H₀}(β) = Z_A(β)^k · (β + 1)^q` for `u = k * d₀ + q`. -/
theorem Z_H_blockSeed {n₀ d₀ k u : ℕ} (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    (hd0 : 1 ≤ d₀) (hk : k = u / d₀) (β : ℝ) :
    Z_H (blockSeed A k u hd0) β = Z_H A β ^ k * ((β : ℂ) + 1) ^ (u % d₀) := by
  classical
  set q := u % d₀
  have hu : k * d₀ + q = u := by rw [hk]; exact Nat.div_add_mod' u d₀
  let eRow : Fin (k * n₀) ≃ Fin k × Fin n₀ := finProdFinEquiv.symm
  let eCol : (Fin k × Fin d₀) ⊕ Fin q ≃ Fin u :=
    (finProdFinEquiv.sumCongr (Equiv.refl (Fin q))).trans (finSumFinEquiv.trans (finCongr hu))
  let eU : (Fin (k * n₀) → ZMod 3) ≃ (Fin k → Fin n₀ → ZMod 3) :=
    { toFun := fun f b rr => f (eRow.symm (b, rr))
      invFun := fun U r => U (eRow r).1 (eRow r).2
      left_inv := fun f => funext fun r => by simp
      right_inv := fun U => funext fun b => funext fun rr => by simp }
  unfold Z_H
  rw [← Equiv.sum_comp eU.symm]
  have hterm : ∀ U : Fin k → Fin n₀ → ZMod 3,
      ∏ j : Fin u, ((β : ℂ) + omega3 ^ (∑ r : Fin (k * n₀), eU.symm U r * blockSeed A k u hd0 r j).val) =
        (∏ b : Fin k, ∏ rj : Fin d₀, ((β : ℂ) + omega3 ^ (∑ rr : Fin n₀, U b rr * A rr rj).val)) *
          ((β : ℂ) + 1) ^ q := by
    intro U
    rw [← Equiv.prod_comp eCol, Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun rj _ => ?_
      congr 3
      rw [← Equiv.sum_comp eRow.symm, Fintype.sum_prod_type]
      have hcol_val : (eCol (Sum.inl (b, rj))).val = b.val * d₀ + rj.val := by
        simp [eCol]; ring
      have hdiv : (eCol (Sum.inl (b, rj))).val / d₀ = b.val := by
        rw [hcol_val, Nat.mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt rj.isLt, add_zero]
      have hmod : (eCol (Sum.inl (b, rj))).val % d₀ = rj.val := by
        rw [hcol_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt rj.isLt]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun rr _ => ?_
        have hrpos : 0 < n₀ := Nat.pos_of_ne_zero (by rintro rfl; exact rr.elim0)
        have hrv : (eRow.symm (b, rr)).val = b.val * n₀ + rr.val := by simp [eRow]; ring
        have hrdiv : (eRow.symm (b, rr)).val / n₀ = b.val := by
          rw [hrv, Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt rr.isLt, add_zero]
        have hrmod : (eRow.symm (b, rr)).val % n₀ = rr.val := by
          rw [hrv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt rr.isLt]
        simp [blockSeed, eU, hrdiv, hrmod, hdiv, hmod, rr.isLt]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun rr _ => ?_
        have hrpos : 0 < n₀ := Nat.pos_of_ne_zero (by rintro rfl; exact rr.elim0)
        have hrv : (eRow.symm (b', rr)).val = b'.val * n₀ + rr.val := by simp [eRow]; ring
        have hrdiv : (eRow.symm (b', rr)).val / n₀ = b'.val := by
          rw [hrv, Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt rr.isLt, add_zero]
        have hne : b'.val ≠ b.val := fun h => hb' (Fin.ext h)
        simp [blockSeed, hrdiv, hdiv, hne]
      · simp
    · trans ∏ _j : Fin q, ((β : ℂ) + 1)
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hsum0 : ∑ r : Fin (k * n₀), eU.symm U r * blockSeed A k u hd0 r (eCol (Sum.inr j)) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hn0 : n₀ = 0
          · subst hn0; exact (show False from by have := r.isLt; simp at this).elim
          · have hrpos : 0 < n₀ := Nat.pos_of_ne_zero hn0
            have hrlt : r.val / n₀ < k := Nat.div_lt_of_lt_mul (by linarith [r.isLt, mul_comm k n₀])
            have hjv : (eCol (Sum.inr j)).val = k * d₀ + j.val := by simp [eCol]
            have hjge : k ≤ (eCol (Sum.inr j)).val / d₀ := by
              rw [hjv, Nat.mul_comm, Nat.mul_add_div hd0]
              exact Nat.le_add_right _ _
            have hne : r.val / n₀ ≠ (eCol (Sum.inr j)).val / d₀ := by omega
            simp [blockSeed, hne]
        rw [hsum0, ZMod.val_zero, pow_zero]
      · simp
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin k) (u : Fin n₀ → ZMod 3) =>
    ∏ rj : Fin d₀, ((β : ℂ) + omega3 ^ (∑ rr : Fin n₀, u rr * A rr rj).val)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem W_H_blockSeed {n₀ d₀ k u : ℕ} (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    (hd0 : 1 ≤ d₀) (hk : k = u / d₀) (β : ℝ) :
    3 ^ (k * n₀) * W_H (blockSeed A k u hd0) β = Z_H_re A β ^ k * (β + 1) ^ (u % d₀) := by
  have h1 := congrArg Complex.re (Z_H_blockSeed A hd0 hk β)
  rw [show (Z_H (blockSeed A k u hd0) β).re = 3 ^ (k * n₀) * W_H (blockSeed A k u hd0) β from
    Z_H_re_eq _ _, Z_H_eq_ofReal A β] at h1
  simpa only [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] using h1

/-- Vertical stacking `[H₀; B]` of two matrices over `ZMod 3`. -/
def vstack {h₁ h₂ u : ℕ} (H₁ : Matrix (Fin h₁) (Fin u) (ZMod 3))
    (H₂ : Matrix (Fin h₂) (Fin u) (ZMod 3)) : Matrix (Fin (h₁ + h₂)) (Fin u) (ZMod 3) :=
  Fin.addCases H₁ H₂

theorem inBinKer_vstack {h₁ h₂ u : ℕ} (H₁ : Matrix (Fin h₁) (Fin u) (ZMod 3))
    (H₂ : Matrix (Fin h₂) (Fin u) (ZMod 3)) (K : Finset (Fin u)) :
    inBinKer (vstack H₁ H₂) K ↔ inBinKer H₁ K ∧ inBinKer H₂ K := by
  constructor
  · intro h
    exact ⟨fun r => by simpa [vstack] using h (Fin.castAdd h₂ r),
           fun r => by simpa [vstack] using h (Fin.natAdd h₁ r)⟩
  · rintro ⟨h₁', h₂'⟩ r
    refine Fin.addCases ?_ ?_ r
    · intro r₁; simpa [vstack] using h₁' r₁
    · intro r₂; simpa [vstack] using h₂' r₂

/-! ### 5. First-moment averaging over random parity checks `B` -/

private theorem card_row_sum_zero {u : ℕ} {K : Finset (Fin u)} (hK : K.Nonempty) :
    3 * ((Finset.univ : Finset (Fin u → ZMod 3)).filter (fun row => ∑ j ∈ K, row j = 0)).card =
      Fintype.card (Fin u → ZMod 3) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hK
  let e : { row : Fin u → ZMod 3 // ∑ j ∈ K, row j = 0 } ≃ ({ j : Fin u // j ≠ j₀ } → ZMod 3) :=
    { toFun := fun row j => row.1 j.1
      invFun := fun g =>
        ⟨fun j => if h : j = j₀ then - ∑ i : { j : Fin u // j ≠ j₀ }, if i.1 ∈ K then g i else 0
                  else g ⟨j, h⟩, by
          rw [← Finset.add_sum_erase K _ hj₀, dif_pos rfl]
          have hrest : ∑ i ∈ K.erase j₀,
              (if h : i = j₀ then - ∑ i' : { j : Fin u // j ≠ j₀ }, if i'.1 ∈ K then g i' else 0
               else g ⟨i, h⟩) =
              ∑ i : { j : Fin u // j ≠ j₀ }, if i.1 ∈ K then g i else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hi).2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨i, hne⟩ hi => ⟨i, Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
              (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
          rw [hrest, neg_add_cancel]⟩
      left_inv := fun ⟨row, hrow⟩ => by
        ext j
        by_cases h : j = j₀
        · subst h
          rw [← Finset.add_sum_erase K row hj₀] at hrow
          have hrest : ∑ i : { x : Fin u // x ≠ j }, (if i.1 ∈ K then row i.1 else 0) =
              ∑ i ∈ K.erase j, row i := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun i _ => i.1)
              (fun i hi => Finset.mem_erase.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, (Finset.mem_erase.mp hi).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hi).2⟩, rfl⟩)
              (fun _ _ => rfl)
          simp only [↓reduceDIte, hrest]
          exact (eq_neg_of_add_eq_zero_left hrow).symm
        · simp [h]
      right_inv := fun g => by
        funext ⟨j, hj⟩
        simp [hj] }
  have hcard1 : ((Finset.univ : Finset (Fin u → ZMod 3)).filter
      (fun row => ∑ j ∈ K, row j = 0)).card =
      Fintype.card ({ j : Fin u // j ≠ j₀ } → ZMod 3) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hcsub : Fintype.card { j : Fin u // j ≠ j₀ } = u - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card { j : Fin u // j = j₀ } = 1 := Fintype.card_unique
    omega
  rw [hcard1, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcsub, ← pow_succ']
  have hu : 1 ≤ u := Fin.pos j₀
  congr 1; omega

private theorem card_matrix_inBinKer {s_rand u : ℕ} {K : Finset (Fin u)} (hK : K.Nonempty) :
    3 ^ s_rand * ((Finset.univ : Finset (Matrix (Fin s_rand) (Fin u) (ZMod 3))).filter
      (fun B => inBinKer B K)).card =
      Fintype.card (Matrix (Fin s_rand) (Fin u) (ZMod 3)) := by
  classical
  let e : { B : Matrix (Fin s_rand) (Fin u) (ZMod 3) // inBinKer B K } ≃
      (Fin s_rand → { row : Fin u → ZMod 3 // ∑ j ∈ K, row j = 0 }) :=
    { toFun := fun B r => ⟨B.1 r, B.2 r⟩
      invFun := fun f => ⟨fun r => (f r).1, fun r => (f r).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ((Finset.univ : Finset (Matrix (Fin s_rand) (Fin u) (ZMod 3))).filter
      (fun B => inBinKer B K)).card =
      (((Finset.univ : Finset (Fin u → ZMod 3)).filter
        (fun row => ∑ j ∈ K, row j = 0)).card) ^ s_rand := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype]
  rw [h1, ← mul_pow, card_row_sum_zero hK]
  change (Fintype.card (Fin u → ZMod 3)) ^ s_rand = Fintype.card (Fin s_rand → Fin u → ZMod 3)
  simp [Fintype.card_fun]

/-- Averaging existence lemma: there exists `B ∈ 𝔽₃^{s_rand × u}` reducing the non-empty weight
    enumerator `W_{H₀}(β) - β^u` by at least a factor of `3^{-s_rand}`. -/
theorem exists_random_rows_le {s0 s_rand u : ℕ} (H0 : Matrix (Fin s0) (Fin u) (ZMod 3))
    {β : ℝ} (_hβ : 0 ≤ β) :
    ∃ B : Matrix (Fin s_rand) (Fin u) (ZMod 3),
      3 ^ s_rand * (W_H (vstack H0 B) β - β ^ u) ≤ W_H H0 β - β ^ u := by
  classical
  set S : Finset (Matrix (Fin s_rand) (Fin u) (ZMod 3)) := Finset.univ
  have hsum : ∑ B ∈ S, (3 : ℝ) ^ s_rand * (W_H (vstack H0 B) β - β ^ u) =
      (S.card : ℝ) * (W_H H0 β - β ^ u) := by
    simp_rw [W_H_sub_pow_eq, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hK : K.Nonempty ∧ inBinKer H0 K
    · simp only [inBinKer_vstack, hK.1, hK.2, true_and, ↓reduceIte, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have hc := card_matrix_inBinKer (s_rand := s_rand) hK.1
      have hcR : (3 : ℝ) ^ s_rand * (((S.filter (fun B => inBinKer B K)).card : ℕ) : ℝ) =
          (S.card : ℝ) := by exact_mod_cast hc
      linear_combination β ^ (u - K.card) * hcR
    · have hfalse : ∀ B : Matrix (Fin s_rand) (Fin u) (ZMod 3),
          ¬ (K.Nonempty ∧ inBinKer (vstack H0 B) K) := by
        intro B ⟨hne, hker⟩
        exact hK ⟨hne, (inBinKer_vstack H0 B K).mp hker |>.1⟩
      simp [hK, hfalse]
  obtain ⟨B, _, hB⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty (α := Matrix (Fin s_rand) (Fin u) (ZMod 3)))
    (show ∑ B ∈ S, (3 : ℝ) ^ s_rand * (W_H (vstack H0 B) β - β ^ u) ≤
        ∑ _B ∈ S, (W_H H0 β - β ^ u) by rw [hsum, Finset.sum_const, nsmul_eq_mul])
  exact ⟨B, hB⟩

/-! ### 6. Strong induction on `t` (`prodStabRank (norrellVec (3 * t)) < C_exist * β₀^t`) -/

private theorem prodStabRank_correction_term {u : ℕ} (K : Finset (Fin u)) :
    let v : Fin (3 ^ (3 * u)) → ℂ := fun idx =>
      let d := digitsP 3 (3 * u) idx
      let dT : Fin u → Fin 3 → ZMod 3 := fun i b => d (coordEquiv u 0 (Sum.inl (i, b)))
      (∏ i ∈ Finset.univ.filter (fun i : Fin u => i ∉ K),
          norX (dT i 0) (dT i 1) (dT i 2)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin u => i ∈ K),
          norY (dT i 0) (dT i 1) (dT i 2))
    prodStabRank v ≤ prodStabRank (norAPowVec (3 * (u - K.card))) := by
  classical
  intro v
  let eCompl : { i : Fin u // i ∉ K } ≃ Fin (u - K.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  let eMem : { i : Fin u // i ∈ K } ≃ Fin K.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let eSet : Fin (u - K.card) ⊕ Fin K.card ≃ Fin u :=
    { toFun := Sum.elim (fun a => (eCompl.symm a).1) (fun b => (eMem.symm b).1)
      invFun := fun i => if h : i ∈ K then Sum.inr (eMem ⟨i, h⟩) else Sum.inl (eCompl ⟨i, h⟩)
      left_inv := fun x => by
        rcases x with a | b
        · simp [(eCompl.symm a).2]
        · simp [(eMem.symm b).2]
      right_inv := fun i => by by_cases h : i ∈ K <;> simp [h] }
  have hdim : 3 * (u - K.card) + 3 * K.card = 3 * u := by
    have := K.card_le_univ; simp at this; omega
  let eBig : Fin (3 * (u - K.card) + 3 * K.card) ≃ Fin (3 * u) :=
    finSumFinEquiv.symm.trans
      (((coordEquiv (u - K.card) 0).symm.trans (Equiv.sumEmpty _ _)).sumCongr
        ((coordEquiv K.card 0).symm.trans (Equiv.sumEmpty _ _))) |>.trans
      (Equiv.sumProdDistrib _ _ _).symm |>.trans
      (eSet.prodCongr (Equiv.refl (Fin 3))) |>.trans
      (Equiv.sumEmpty _ _).symm |>.trans
      (coordEquiv u 0)
  let ePerm : Fin (3 * u) ≃ Fin (3 * u) := (finCongr hdim).symm.trans eBig
  let norBPow : Fin (3 ^ (3 * K.card)) → ℂ := fun idx =>
    ∏ p : Fin (3 * K.card), norB (digitsP 3 (3 * K.card) idx p)
  have hBstab : IsProdStab3 norBPow := ⟨fun _ => norB, fun _ => norB_isStabP, rfl⟩
  let base : Fin (3 ^ (3 * u)) → ℂ := fun idx =>
    prodVecAppend (norAPowVec (3 * (u - K.card))) norBPow
      ((digitsP 3 _).symm (digitsP 3 (3 * u) idx ∘ finCongr hdim))
  have hv_eq : v = fun idx => base ((digitsP 3 (3 * u)).symm (digitsP 3 (3 * u) idx ∘ ePerm)) := by
    funext idx
    simp only [v, base, prodVecAppend, norAPowVec, norBPow, Equiv.apply_symm_apply,
      Function.comp_apply]
    have hsplit : ∀ (f : Fin u → ℂ),
        (∏ i ∈ Finset.univ.filter (· ∉ K), f i) = ∏ a : Fin (u - K.card), f (eSet (Sum.inl a)) := by
      intro f
      refine Finset.prod_bij (fun i hi => eCompl ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val (eCompl.injective h))
        (fun a _ => ⟨(eCompl.symm a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eCompl.symm a).2⟩, by simp⟩)
        (fun i hi => by simp [eSet])
    have hsplit2 : ∀ (f : Fin u → ℂ),
        (∏ i ∈ Finset.univ.filter (· ∈ K), f i) = ∏ b : Fin K.card, f (eSet (Sum.inr b)) := by
      intro f
      refine Finset.prod_bij (fun i hi => eMem ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val (eMem.injective h))
        (fun b _ => ⟨(eMem.symm b).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eMem.symm b).2⟩, by simp⟩)
        (fun i hi => by simp [eSet])
    rw [hsplit, hsplit2]
    congr 1
    · symm
      change ∏ p : Fin (3 * (u - K.card) + 0), _ = _
      rw [prod_coordEquiv (t := u - K.card) (s := 0)]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, norX]
      refine Finset.prod_congr rfl fun a _ => by simp [ePerm, eBig]
    · symm
      change ∏ p : Fin (3 * K.card + 0), _ = _
      rw [prod_coordEquiv (t := K.card) (s := 0)]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, norY]
      refine Finset.prod_congr rfl fun b _ => by simp [ePerm, eBig]
  rw [hv_eq]
  refine le_trans (prodStabRank_comp_equiv_le ePerm base) ?_
  have hcast : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (w : Fin (3 ^ n₁) → ℂ),
      prodStabRank (fun idx : Fin (3 ^ n₂) => w ((digitsP 3 n₁).symm (digitsP 3 n₂ idx ∘ finCongr heq))) ≤
        prodStabRank w := by
    rintro n₁ _ rfl w; simpa using le_rfl
  exact le_trans (hcast hdim _) (prodStabRank_append_stab_le _ hBstab)

/-- One-step Poisson rank bound for any `u ≥ 0` and parity-check matrix `H ∈ 𝔽₃^{h × u}`:
    `χ_prod(A^{⊗3u}) ≤ 3^{u + h} + ∑_{∅ ≠ K ∈ ker_2(H)} χ_prod(A^{⊗3(u - |K|)})`. -/
theorem prodStabRank_poisson_step {h u : ℕ} (H : Matrix (Fin h) (Fin u) (ZMod 3)) :
    prodStabRank (norAPowVec (3 * u)) ≤
      3 ^ (u + h) +
        ∑ K ∈ (Finset.univ : Finset (Finset (Fin u))).filter (fun K => K.Nonempty ∧ inBinKer H K),
          prodStabRank (norAPowVec (3 * (u - K.card))) := by
  classical
  let outerVec : (Fin h → ZMod 3) × (Fin u → ZMod 3) → Fin (3 ^ (3 * u)) → ℂ := fun ⟨w, a⟩ =>
    dictVec (fun p : Fin (3 * u) =>
      match (coordEquiv u 0).symm p with
      | Sum.inl (i, b) =>
        if b = 2 then DictAtom.P (a i + ∑ r : Fin h, w r * H r i) else DictAtom.P (a i)
      | Sum.inr j => j.elim0)
  let outerSum : Fin (3 ^ (3 * u)) → ℂ :=
    ∑ p : (Fin h → ZMod 3) × (Fin u → ZMod 3),
      ((1 / 3 : ℂ) ^ (u + h)) • outerVec p
  let corrVec : Finset (Fin u) → Fin (3 ^ (3 * u)) → ℂ := fun K idx =>
    let d := digitsP 3 (3 * u) idx
    let dT : Fin u → Fin 3 → ZMod 3 := fun i b => d (coordEquiv u 0 (Sum.inl (i, b)))
    (∏ i ∈ Finset.univ.filter (fun i : Fin u => i ∉ K), norX (dT i 0) (dT i 1) (dT i 2)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin u => i ∈ K), norY (dT i 0) (dT i 1) (dT i 2))
  set kerNE := (Finset.univ : Finset (Finset (Fin u))).filter (fun K => K.Nonempty ∧ inBinKer H K)
  have hdecomp : norAPowVec (3 * u) = outerSum + ∑ K ∈ kerNE, (-1 : ℂ) • corrVec K := by
    funext idx
    have hp := matrix_poisson_tensor (t := u) (s := 0) (H := H) idx
    simp only [Nat.add_zero, Fin.castAdd_zero, Fin.cast_refl, id_eq, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.prod_empty, mul_one] at hp
    rw [hp]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    simp only [outerSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hov : ∀ a : Fin u → ZMod 3,
        outerVec (w, a) idx = ∏ i : Fin u,
          norP (a i) (digitsP 3 (3 * u) idx (coordEquiv u 0 (Sum.inl (i, 0)))) *
          norP (a i) (digitsP 3 (3 * u) idx (coordEquiv u 0 (Sum.inl (i, 1)))) *
          norP (a i + ∑ r : Fin h, w r * H r i)
            (digitsP 3 (3 * u) idx (coordEquiv u 0 (Sum.inl (i, 2)))) := by
      intro a
      change ∏ p : Fin (3 * u + 0), _ = _
      rw [prod_coordEquiv (t := u) (s := 0)]
      simp [dict1]
    simp_rw [hov]
    rw [← Finset.mul_sum]
    simp only [psi3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.prod_sum (fun i a =>
      norP a (digitsP 3 (3 * u) idx (coordEquiv u 0 (Sum.inl (i, 0)))) *
      norP a (digitsP 3 (3 * u) idx (coordEquiv u 0 (Sum.inl (i, 1)))) *
      norP (a + ∑ r : Fin h, w r * H r i)
        (digitsP 3 (3 * u) idx (coordEquiv u 0 (Sum.inl (i, 2))))), pow_add]
    simp only [Finset.prod_mul_distrib]
    ring
  have houter_rk : prodStabRank outerSum ≤ 3 ^ (u + h) := by
    have h := stabRank_le_of_family (IsStab := IsProdStab3) outerVec
      (fun _ => (1 / 3 : ℂ) ^ (u + h)) (fun p => dictVec_isProdStab3 _) rfl
    refine le_trans h (le_of_eq ?_)
    simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_add, mul_comm]
  have hcorr_rk : prodStabRank (∑ K ∈ kerNE, (-1 : ℂ) • corrVec K) ≤
      ∑ K ∈ kerNE, prodStabRank (norAPowVec (3 * (u - K.card))) := by
    refine le_trans (prodStabRank_sum_le _ _) (Finset.sum_le_sum fun K _ => ?_)
    exact le_trans (prodStabRank_smul_le _ _) (prodStabRank_correction_term K)
  rw [hdecomp]
  exact le_trans (prodStabRank_add_le _ _) (Nat.add_le_add houter_rk hcorr_rk)

/-- **Theorem 1(a) (triple copies):** Under `(I2)` with `β₀ = num / den ∈ (3, β_mf)`,
    `χ_prod(|N⟩^{⊗3t}) < C_exist · β₀^t` for every `t : ℕ`. -/
theorem prodStabRank_triple_lt_of_seed {n₀ d₀ num den : ℕ}
    (hden : 1 ≤ den) (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hhi : (num : ℝ) / (den : ℝ) < betaMF)
    (hI2 : Z_H_re A ((num : ℝ) / (den : ℝ)) < (((num : ℝ) / (den : ℝ)) ^ 2 / 3) ^ d₀)
    (t : ℕ) :
    (prodStabRank (norrellVec (3 * t)) : ℝ) <
      (C_exist d₀ ((num : ℝ) / (den : ℝ)) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ t := by
  rw [prodStabRank_norrellVec]
  set β₀ : ℝ := (num : ℝ) / (den : ℝ)
  set C : ℕ := C_exist d₀ β₀
  obtain ⟨hn0, hd0, hI1, _⟩ := seed_implied_hypotheses A hlo hhi hI2
  have hC12 : 12 ≤ C := C_exist_ge_twelve d₀ hlo hhi
  have hCM : 12 * M0 d₀ β₀ ≤ (C : ℝ) := twelve_M0_le_C_exist d₀ β₀
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hβpos : 0 < β₀ := by linarith
  induction t using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu0 : u = 0
    · subst hu0
      have h0 : prodStabRank (norAPowVec 0) ≤ 1 := prodStabRank_zero_qutrit _
      have h0R : (prodStabRank (norAPowVec 0) : ℝ) ≤ 1 := by exact_mod_cast h0
      have h12R : (12 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC12
      simp only [Nat.mul_zero, pow_zero, mul_one]
      linarith
    · set k := u / d₀
      set q := u % d₀
      set s0 := k * n₀
      set sr := sRandNat n₀ d₀ num den C u
      set H0 := blockSeed A k u hd0
      obtain ⟨B, hB⟩ := exists_random_rows_le (s_rand := sr) H0 hβpos.le
      have hstep := prodStabRank_poisson_step (vstack H0 B)
      have hstepR : (prodStabRank (norAPowVec (3 * u)) : ℝ) ≤
          (3 : ℝ) ^ (u + (s0 + sr)) +
            ∑ K ∈ (Finset.univ : Finset (Finset (Fin u))).filter
                (fun K => K.Nonempty ∧ inBinKer (vstack H0 B) K),
              (prodStabRank (norAPowVec (3 * (u - K.card))) : ℝ) := by
        exact_mod_cast hstep
      have hcorr_le :
          ∑ K ∈ (Finset.univ : Finset (Finset (Fin u))).filter
              (fun K => K.Nonempty ∧ inBinKer (vstack H0 B) K),
            (prodStabRank (norAPowVec (3 * (u - K.card))) : ℝ) ≤
          (C : ℝ) * (W_H (vstack H0 B) β₀ - β₀ ^ u) := by
        rw [W_H_sub_pow_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun K hK => ?_
        have hne : K.Nonempty := (Finset.mem_filter.mp hK).2.1
        have hlt : u - K.card < u := Nat.sub_lt (Nat.pos_of_ne_zero hu0) (Finset.card_pos.mpr hne)
        exact (ih (u - K.card) hlt).le
      obtain ⟨hsched_lo, hsched_hi⟩ := sRandNat_real_spec (u := u) (C := C) hd0 hden hlo hI1 (by omega)
      have hleaf : (3 : ℝ) ^ (u + (s0 + sr)) ≤ (C : ℝ) * β₀ ^ u / 2 := by
        rw [← add_assoc]; linarith
      have hWH0_le : (3 : ℝ) ^ s0 * W_H H0 β₀ ≤ (β₀ ^ 2 / 3) ^ u * M0 d₀ β₀ := by
        rw [W_H_blockSeed A hd0 rfl β₀]
        have hZA_nn : 0 ≤ Z_H_re A β₀ := by
          rw [Z_H_re_eq]; exact mul_nonneg (by positivity) (W_H_pos A hβpos).le
        have hpowk : Z_H_re A β₀ ^ k ≤ ((β₀ ^ 2 / 3) ^ d₀) ^ k :=
          pow_le_pow_left₀ hZA_nn hI2.le k
        have hqle : q ≤ d₀ - 1 := by have := Nat.mod_lt u hd0; omega
        have hratio_ge : 1 ≤ 3 * (β₀ + 1) / β₀ ^ 2 := (ratio_gt_one_of_lt_betaMF hlo hhi).le
        have hrq : (3 * (β₀ + 1) / β₀ ^ 2) ^ q ≤ M0 d₀ β₀ := pow_le_pow_right₀ hratio_ge hqle
        have hud : u = k * d₀ + q := (Nat.div_add_mod' u d₀).symm
        calc Z_H_re A β₀ ^ k * (β₀ + 1) ^ q
            ≤ (β₀ ^ 2 / 3) ^ (d₀ * k) * (β₀ + 1) ^ q := by
              rw [pow_mul]; exact mul_le_mul_of_nonneg_right hpowk (by positivity)
          _ = (β₀ ^ 2 / 3) ^ u * (3 * (β₀ + 1) / β₀ ^ 2) ^ q := by
              rw [hud, mul_comm d₀ k, pow_add, mul_assoc, ← mul_pow]
              congr 2; field_simp [hβpos.ne']
          _ ≤ (β₀ ^ 2 / 3) ^ u * M0 d₀ β₀ :=
              mul_le_mul_of_nonneg_left hrq (by positivity)
      have htail_lt : (C : ℝ) * (W_H (vstack H0 B) β₀ - β₀ ^ u) < (C : ℝ) * β₀ ^ u / 2 := by
        have hsub_lt : W_H H0 β₀ - β₀ ^ u < W_H H0 β₀ := sub_lt_self _ (pow_pos hβpos u)
        have h1 : (3 : ℝ) ^ (s0 + sr) * (W_H (vstack H0 B) β₀ - β₀ ^ u) <
            (β₀ ^ 2 / 3) ^ u * M0 d₀ β₀ := by
          calc (3 : ℝ) ^ (s0 + sr) * (W_H (vstack H0 B) β₀ - β₀ ^ u)
              = (3 : ℝ) ^ s0 * ((3 : ℝ) ^ sr * (W_H (vstack H0 B) β₀ - β₀ ^ u)) := by
                rw [pow_add]; ring
            _ ≤ (3 : ℝ) ^ s0 * (W_H H0 β₀ - β₀ ^ u) :=
                mul_le_mul_of_nonneg_left hB (by positivity)
            _ < (3 : ℝ) ^ s0 * W_H H0 β₀ :=
                mul_lt_mul_of_pos_left hsub_lt (by positivity)
            _ ≤ (β₀ ^ 2 / 3) ^ u * M0 d₀ β₀ := hWH0_le
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (u + s0 + sr) := by positivity
        have hnn : 0 ≤ W_H (vstack H0 B) β₀ - β₀ ^ u := by
          linarith [W_H_ge_pow (vstack H0 B) hβpos.le]
        have h2 : (C : ℝ) * β₀ ^ u * (W_H (vstack H0 B) β₀ - β₀ ^ u) ≤
            6 * (3 : ℝ) ^ (u + s0 + sr) * (W_H (vstack H0 B) β₀ - β₀ ^ u) :=
          mul_le_mul_of_nonneg_right hsched_hi.le hnn
        have h3 : 6 * (3 : ℝ) ^ (u + s0 + sr) * (W_H (vstack H0 B) β₀ - β₀ ^ u) <
            6 * M0 d₀ β₀ * (β₀ ^ u * β₀ ^ u) := by
          have hlhs : 6 * (3 : ℝ) ^ (u + s0 + sr) * (W_H (vstack H0 B) β₀ - β₀ ^ u) =
              6 * (3 : ℝ) ^ u * ((3 : ℝ) ^ (s0 + sr) * (W_H (vstack H0 B) β₀ - β₀ ^ u)) := by
            rw [pow_add, pow_add]; ring
          rw [hlhs]
          calc _ < 6 * (3 : ℝ) ^ u * ((β₀ ^ 2 / 3) ^ u * M0 d₀ β₀) :=
                mul_lt_mul_of_pos_left h1 (by positivity)
            _ = 6 * M0 d₀ β₀ * (β₀ ^ u * β₀ ^ u) := by
                rw [div_pow, sq, mul_pow]; field_simp
        have h4 : 6 * M0 d₀ β₀ * (β₀ ^ u * β₀ ^ u) ≤
            ((C : ℝ) * β₀ ^ u / 2) * (β₀ ^ u) := by
          have h6 : 6 * M0 d₀ β₀ ≤ (C : ℝ) / 2 := by linarith
          nlinarith [pow_nonneg hβpos.le u]
        have h5 : (C : ℝ) * (W_H (vstack H0 B) β₀ - β₀ ^ u) * β₀ ^ u <
            ((C : ℝ) * β₀ ^ u / 2) * β₀ ^ u := by
          nlinarith
        exact lt_of_mul_lt_mul_right h5 (by positivity)
      linarith

/-! ### 7. All-`m` remainder lift and `Filter.limsup` asymptotic exponent -/

theorem prodStabRank_norAPowVec_one : prodStabRank (norAPowVec 1) ≤ 2 := by
  let σ : Fin 2 → Fin (3 ^ 1) → ℂ := ![dictVec (fun _ => DictAtom.P 0), dictVec (fun _ => DictAtom.B)]
  let α : Fin 2 → ℂ := ![1, -1]
  have h := stabRank_le_of_family (IsStab := IsProdStab3) σ α
    (fun j => by fin_cases j <;> dsimp [σ] <;> exact dictVec_isProdStab3 _)
    (ψ := norAPowVec 1) (by
      funext idx
      simp [norAPowVec, σ, α, dictVec, dict1, Fin.sum_univ_two, norA_eq_norP_zero_sub_norB,
        sub_eq_add_neg])
  simpa using h

theorem prodStabRank_norAPowVec_pow_two (r : ℕ) : prodStabRank (norAPowVec r) ≤ 2 ^ r := by
  induction r with
  | zero => simpa using prodStabRank_zero_qutrit _
  | succ r ih =>
    have heq : norAPowVec (r + 1) = prodVecAppend (norAPowVec r) (norAPowVec 1) := by
      funext idx
      simp [norAPowVec, prodVecAppend, Fin.prod_univ_add]
    rw [heq, pow_succ]
    exact le_trans (prodStabRank_append_le _ _) (Nat.mul_le_mul ih prodStabRank_norAPowVec_one)

/-- **Theorem 1(a) (all `m : ℕ`):** Remainder lift combining `t = m / 3` triples with `m % 3`
    singletons via `A = P(0) - B`. -/
theorem prodStabRank_all_m_of_seed {n₀ d₀ num den : ℕ}
    (hden : 1 ≤ den) (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hhi : (num : ℝ) / (den : ℝ) < betaMF)
    (hI2 : Z_H_re A ((num : ℝ) / (den : ℝ)) < (((num : ℝ) / (den : ℝ)) ^ 2 / 3) ^ d₀)
    (m : ℕ) :
    (prodStabRank (norrellVec m) : ℝ) ≤
      2 ^ (m % 3) * (C_exist d₀ ((num : ℝ) / (den : ℝ)) : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (m / 3) := by
  rw [prodStabRank_norrellVec]
  set t := m / 3
  set r := m % 3
  have hm : 3 * t + r = m := Nat.div_add_mod m 3
  have hrk : prodStabRank (norAPowVec m) ≤ prodStabRank (norAPowVec (3 * t)) * 2 ^ r := by
    rw [← hm]
    have heq : norAPowVec (3 * t + r) = prodVecAppend (norAPowVec (3 * t)) (norAPowVec r) := by
      funext idx
      simp [norAPowVec, prodVecAppend, Fin.prod_univ_add]
    rw [heq]
    exact le_trans (prodStabRank_append_le _ _)
      (Nat.mul_le_mul_left _ (prodStabRank_norAPowVec_pow_two r))
  have ht := prodStabRank_triple_lt_of_seed hden A hlo hhi hI2 t
  rw [prodStabRank_norrellVec] at ht
  have hrkR : (prodStabRank (norAPowVec m) : ℝ) ≤
      (prodStabRank (norAPowVec (3 * t)) : ℝ) * (2 : ℝ) ^ r := by exact_mod_cast hrk
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]

/-- Continuous-exponent corollary `χ_prod(|N⟩^{⊗m}) ≤ (2 / β₀^{1/3})² · C_exist · β₀^{m/3}`. -/
theorem prodStabRank_all_m_rpow_of_seed {n₀ d₀ num den : ℕ}
    (hden : 1 ≤ den) (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hhi : (num : ℝ) / (den : ℝ) < betaMF)
    (hI2 : Z_H_re A ((num : ℝ) / (den : ℝ)) < (((num : ℝ) / (den : ℝ)) ^ 2 / 3) ^ d₀)
    (m : ℕ) :
    let β₀ : ℝ := (num : ℝ) / (den : ℝ)
    (prodStabRank (norrellVec m) : ℝ) ≤
      (2 / β₀ ^ ((1 : ℝ) / 3)) ^ 2 * (C_exist d₀ β₀ : ℝ) * β₀ ^ ((m : ℝ) / 3) := by
  intro β₀
  have h1 := prodStabRank_all_m_of_seed hden A hlo hhi hI2 m
  have hβpos : 0 < β₀ := by linarith
  have hβ13_pos : 0 < β₀ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hβpos _
  have hβ13_lt2 : β₀ ^ ((1 : ℝ) / 3) < 2 := by
    have hlt8 : β₀ < 2 ^ (3 : ℕ) := by linarith [betaMF_lt_four]
    rw [show (2 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_lt_rpow hβpos.le hlt8 (by norm_num)
  have hrat_ge : 1 ≤ 2 / β₀ ^ ((1 : ℝ) / 3) := (one_le_div hβ13_pos).mpr hβ13_lt2.le
  set r := m % 3
  have hr2 : r ≤ 2 := by omega
  have hpow : (2 / β₀ ^ ((1 : ℝ) / 3)) ^ r ≤ (2 / β₀ ^ ((1 : ℝ) / 3)) ^ 2 :=
    pow_le_pow_right₀ hrat_ge hr2
  have hmR : (m : ℝ) / 3 = ((m / 3 : ℕ) : ℝ) + (r : ℝ) * ((1 : ℝ) / 3) := by
    have hm : 3 * (m / 3) + r = m := Nat.div_add_mod m 3
    have : 3 * ((m / 3 : ℕ) : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsplit : β₀ ^ ((m : ℝ) / 3) = β₀ ^ (m / 3) * (β₀ ^ ((1 : ℝ) / 3)) ^ r := by
    rw [hmR, Real.rpow_add hβpos, Real.rpow_natCast, mul_comm (r : ℝ), Real.rpow_mul hβpos.le,
      Real.rpow_natCast]
  have heq : (2 : ℝ) ^ r * β₀ ^ (m / 3) = (2 / β₀ ^ ((1 : ℝ) / 3)) ^ r * β₀ ^ ((m : ℝ) / 3) := by
    have hpne : (β₀ ^ ((1 : ℝ) / 3)) ^ r ≠ 0 := (pow_pos hβ13_pos r).ne'
    calc (2 : ℝ) ^ r * β₀ ^ (m / 3)
        = (2 : ℝ) ^ r / (β₀ ^ ((1 : ℝ) / 3)) ^ r * (β₀ ^ ((1 : ℝ) / 3)) ^ r * β₀ ^ (m / 3) := by
            rw [div_mul_cancel₀ _ hpne]
      _ = (2 / β₀ ^ ((1 : ℝ) / 3)) ^ r * (β₀ ^ (m / 3) * (β₀ ^ ((1 : ℝ) / 3)) ^ r) := by
            rw [div_pow]; ring
      _ = (2 / β₀ ^ ((1 : ℝ) / 3)) ^ r * β₀ ^ ((m : ℝ) / 3) := by rw [← hsplit]
  have hCnn : (0 : ℝ) ≤ (C_exist d₀ β₀ : ℝ) := Nat.cast_nonneg _
  have hbm_nn : 0 ≤ β₀ ^ ((m : ℝ) / 3) := (Real.rpow_pos_of_pos hβpos _).le
  calc (prodStabRank (norrellVec m) : ℝ)
      ≤ (C_exist d₀ β₀ : ℝ) * ((2 : ℝ) ^ r * β₀ ^ (m / 3)) := by linarith
    _ = (C_exist d₀ β₀ : ℝ) * ((2 / β₀ ^ ((1 : ℝ) / 3)) ^ r * β₀ ^ ((m : ℝ) / 3)) := by rw [heq]
    _ ≤ (C_exist d₀ β₀ : ℝ) * ((2 / β₀ ^ ((1 : ℝ) / 3)) ^ 2 * β₀ ^ ((m : ℝ) / 3)) := by
        gcongr
    _ = _ := by ring

/-- Asymptotic per-copy base-3 stabilizer-rank exponent `γ_N` (aligned with `StabRank.gammaNorrell`). -/
noncomputable def gammaNorrell : ℝ :=
  Filter.limsup
    (fun m : ℕ => Real.log (stabRankP 3 (norrellVec m) : ℝ) / ((m : ℝ) * Real.log (3 : ℝ)))
    Filter.atTop

/-- Asymptotic per-copy base-3 product stabilizer-rank exponent `γ_N^prod`
    (aligned with `StabRank.gammaNorrellProd`). -/
noncomputable def gammaNorrellProd : ℝ :=
  Filter.limsup
    (fun m : ℕ => Real.log (prodStabRank (norrellVec m) : ℝ) / ((m : ℝ) * Real.log (3 : ℝ)))
    Filter.atTop

/-- General `limsup` bound from `f m ≤ K * β₀ ^ (m / 3)` (base `b > 1`). -/
theorem limsup_per_copy_le_of_triple_bound {b : ℕ} (hb : 1 < b) (f : ℕ → ℕ)
    {K β₀ : ℝ} (hK : 1 ≤ K) (hβ : 1 ≤ β₀)
    (hf : ∀ m, (f m : ℝ) ≤ K * β₀ ^ (m / 3)) :
    Filter.limsup (fun m : ℕ => Real.log (f m : ℝ) / ((m : ℝ) * Real.log (b : ℝ))) Filter.atTop
      ≤ Real.log β₀ / (3 * Real.log (b : ℝ)) := by
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hlogβ : 0 ≤ Real.log β₀ := Real.log_nonneg hβ
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hKpos : 0 < K := by linarith
  have hβpos : 0 < β₀ := by linarith
  have hnonneg : ∀ m : ℕ, 0 ≤ Real.log (f m : ℝ) / ((m : ℝ) * Real.log (b : ℝ)) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · exact div_nonneg (Real.log_natCast_nonneg (f m))
        (mul_nonneg (Nat.cast_nonneg m) hlogb.le)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ => Real.log (f m : ℝ) / ((m : ℝ) * Real.log (b : ℝ))) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hnonneg)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c : ℝ := Real.log K / Real.log (b : ℝ)
  have hc : 0 ≤ c := div_nonneg hlogK hlogb.le
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  refine Filter.limsup_le_of_le hcobdd ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hm
  by_cases hf0 : f m = 0
  · rw [hf0, Nat.cast_zero, Real.log_zero, zero_div]
    have hnn : 0 ≤ Real.log β₀ / (3 * Real.log (b : ℝ)) := by positivity
    linarith
  · have hfpos : (0 : ℝ) < (f m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
    have hlog : Real.log (f m : ℝ) ≤ Real.log K + (m / 3 : ℕ) * Real.log β₀ := by
      calc Real.log (f m : ℝ)
          ≤ Real.log (K * β₀ ^ (m / 3)) := Real.log_le_log hfpos (hf m)
        _ = Real.log K + (m / 3 : ℕ) * Real.log β₀ := by
            rw [Real.log_mul hKpos.ne' (pow_pos hβpos _).ne', Real.log_pow]
    have hq : ((m / 3 : ℕ) : ℝ) * 3 ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m 3
    have hqlog : ((m / 3 : ℕ) : ℝ) * Real.log β₀ ≤ (m : ℝ) / 3 * Real.log β₀ := by nlinarith
    have hdivε : c / (m : ℝ) ≤ ε := by
      rw [div_le_iff₀ hmpos]
      have := (div_lt_iff₀ hε).mp hN
      nlinarith
    have hden : 0 < (m : ℝ) * Real.log (b : ℝ) := mul_pos hmpos hlogb
    rw [div_le_iff₀ hden]
    have hsimp : (Real.log β₀ / (3 * Real.log (b : ℝ)) + c / (m : ℝ)) * ((m : ℝ) * Real.log (b : ℝ)) =
        (m : ℝ) / 3 * Real.log β₀ + Real.log K := by
      simp only [c]; field_simp [hlogb.ne', hmpos.ne']
    have hεm : c / (m : ℝ) * ((m : ℝ) * Real.log (b : ℝ)) ≤ ε * ((m : ℝ) * Real.log (b : ℝ)) := by
      gcongr
    linarith

/-- **Theorem 1(a) (asymptotic exponent, base 3):** `γ_N^prod ≤ log β₀ / (3 · log 3)`. -/
theorem gammaNorrellProd_le_of_seed {n₀ d₀ num den : ℕ}
    (hden : 1 ≤ den) (A : Matrix (Fin n₀) (Fin d₀) (ZMod 3))
    (hlo : (3 : ℝ) < (num : ℝ) / (den : ℝ))
    (hhi : (num : ℝ) / (den : ℝ) < betaMF)
    (hI2 : Z_H_re A ((num : ℝ) / (den : ℝ)) < (((num : ℝ) / (den : ℝ)) ^ 2 / 3) ^ d₀) :
    gammaNorrellProd ≤ Real.log ((num : ℝ) / (den : ℝ)) / (3 * Real.log (3 : ℝ)) := by
  set β₀ : ℝ := (num : ℝ) / (den : ℝ)
  have hC12 : 12 ≤ C_exist d₀ β₀ := C_exist_ge_twelve d₀ hlo hhi
  have hK1 : (1 : ℝ) ≤ 4 * (C_exist d₀ β₀ : ℝ) := by
    have : (12 : ℝ) ≤ (C_exist d₀ β₀ : ℝ) := by exact_mod_cast hC12
    linarith
  apply limsup_per_copy_le_of_triple_bound (b := 3) (by decide)
    (fun m => prodStabRank (norrellVec m)) hK1 (by linarith)
  intro m
  have h1 := prodStabRank_all_m_of_seed hden A hlo hhi hI2 m
  have hr : (2 : ℝ) ^ (m % 3) ≤ 4 := by
    have : m % 3 ≤ 2 := by omega
    calc (2 : ℝ) ^ (m % 3) ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) this
      _ = 4 := by norm_num
  have hnn : 0 ≤ (C_exist d₀ β₀ : ℝ) * β₀ ^ (m / 3) := by positivity
  nlinarith

/-- Ordering `γ_N ≤ γ_N^prod` across all `m`. -/
theorem gammaNorrell_le_gammaNorrellProd : gammaNorrell ≤ gammaNorrellProd := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ => Real.log (stabRankP 3 (norrellVec m) : ℝ) / ((m : ℝ) * Real.log (3 : ℝ))) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m => by
        by_cases hm : m = 0
        · simp [hm]
        · exact div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlog3.le))⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ => Real.log (prodStabRank (norrellVec m) : ℝ) / ((m : ℝ) * Real.log (3 : ℝ))) := by
    refine ⟨Real.log 2 / Real.log 3, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m => ?_)⟩
    by_cases hm : m = 0
    · simp only [hm, Nat.cast_zero, zero_mul, div_zero]
      exact div_nonneg (Real.log_nonneg (by norm_num)) hlog3.le
    · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      change Real.log (prodStabRank (norrellVec m) : ℝ) / ((m : ℝ) * Real.log (3 : ℝ)) ≤
        Real.log 2 / Real.log 3
      rw [← div_div, div_le_div_iff_of_pos_right hlog3, div_le_iff₀ hmpos]
      by_cases hf0 : prodStabRank (norrellVec m) = 0
      · rw [hf0, Nat.cast_zero, Real.log_zero]
        exact mul_nonneg (Real.log_nonneg (by norm_num)) hmpos.le
      · have hle : (prodStabRank (norrellVec m) : ℝ) ≤ (2 : ℝ) ^ m := by
          rw [prodStabRank_norrellVec]
          exact_mod_cast prodStabRank_norAPowVec_pow_two m
        have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hf0) hle
        rw [Real.log_pow] at this
        linarith
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun m => ?_) hcobdd hbdd
  by_cases hm : m = 0
  · simp [hm]
  · refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg m) hlog3.le)
    by_cases h0 : stabRankP 3 (norrellVec m) = 0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
        (by exact_mod_cast stabRankP_le_prodStabRank (norrellVec m))

/-- Strict improvement over Round-1 `PNP-C003` (`log₃(10552) / 21`) whenever `num^7 < 10552 * den^7`. -/
theorem exponent_lt_m21_of_pow7 {num den : ℕ} (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hpow : num ^ 7 < 10552 * den ^ 7) :
    Real.log ((num : ℝ) / (den : ℝ)) / (3 * Real.log (3 : ℝ)) <
      Real.log (10552 : ℝ) / (21 * Real.log (3 : ℝ)) := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hβpos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := by positivity
  have hlt : ((num : ℝ) / (den : ℝ)) ^ 7 < 10552 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hpow
  have hlog := Real.log_lt_log (pow_pos hβpos 7) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Integer criterion discharging `log (num / den) / (3 * log 3) < p / q`. -/
theorem exponent_lt_rat_of_pow {num den p q : ℕ} (hnum : 1 ≤ num) (hden : 1 ≤ den) (hq : 1 ≤ q)
    (hpow : num ^ q < 3 ^ (3 * p) * den ^ q) :
    Real.log ((num : ℝ) / (den : ℝ)) / (3 * Real.log (3 : ℝ)) < (p : ℝ) / (q : ℝ) := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hβpos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := by positivity
  have hlt : ((num : ℝ) / (den : ℝ)) ^ q < (3 : ℝ) ^ (3 * p) := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hpow
  have hlog := Real.log_lt_log (pow_pos hβpos q) hlt
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Integer criterion discharging `(I2)` from `den^d₀ * Z_H_re A (num/den) = V`. -/
theorem I2_of_scaled_eq {n₀ d₀ num den V : ℕ} (hden : 1 ≤ den)
    {A : Matrix (Fin n₀) (Fin d₀) (ZMod 3)}
    (hV : (den : ℝ) ^ d₀ * Z_H_re A ((num : ℝ) / (den : ℝ)) = (V : ℝ))
    (hineq : 3 ^ d₀ * den ^ d₀ * V < num ^ (2 * d₀)) :
    Z_H_re A ((num : ℝ) / (den : ℝ)) < (((num : ℝ) / (den : ℝ)) ^ 2 / 3) ^ d₀ := by
  have hden_pos : (0 : ℝ) < (den : ℝ) ^ d₀ := by positivity
  have hineqR : (3 : ℝ) ^ d₀ * (den : ℝ) ^ d₀ * (V : ℝ) < (num : ℝ) ^ (2 * d₀) := by
    exact_mod_cast hineq
  rw [div_pow, lt_div_iff₀ (by positivity)]
  have hden2 : (0 : ℝ) < (den : ℝ) ^ (2 * d₀) := by positivity
  have hlhs : Z_H_re A ((num : ℝ) / (den : ℝ)) * (3 : ℝ) ^ d₀ * (den : ℝ) ^ (2 * d₀) =
      (3 : ℝ) ^ d₀ * (den : ℝ) ^ d₀ * ((den : ℝ) ^ d₀ * Z_H_re A ((num : ℝ) / (den : ℝ))) := by
    rw [two_mul, pow_add]; ring
  have hrhs : (((num : ℝ) / (den : ℝ)) ^ 2) ^ d₀ * (den : ℝ) ^ (2 * d₀) = (num : ℝ) ^ (2 * d₀) := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, div_mul_cancel₀ _ hden2.ne']
  apply lt_of_mul_lt_mul_right _ hden2.le
  rw [hlhs, hrhs, hV]
  exact hineqR

end NorrellR2
