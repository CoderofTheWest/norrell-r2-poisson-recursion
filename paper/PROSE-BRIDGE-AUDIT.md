# Prose-to-Lean 4 Signature, Axiom & Definition Bridge Audit (Stage 3B)

- **Target manuscript:** `audit_norrell_r2/paper/norrell_r2_poisson_recursion.tex` (Stage 3A baseline `b1dc3711a93b`)
- **Automated verifier:** `audit_norrell_r2/paper/verify_prose_bridges.py`
- **Lean 4 receipt audited:** `audit_norrell_r2/lean_stage2_receipt.txt` (`c1dbf649a40e`, Lean `4.29.1`, `arm64-apple-darwin24.6.0`, commit `f72c35b3f637c8c6571d353742168ab66cc22c00`)
- **Upstream Round-1 baseline (read-only):** `phase2_audit/stabrank/lean_proofs/LeanProofs/NorrellProductFamily.lean` (`9847007bd1a84a69...`) and its imported `StabRank` core modules (`Basic.lean`, `Stabilizer/IsStabP.lean`, `Stabilizer/Rank.lean`, `ReflectQutrit.lean`, `NorrellShared.lean`).
- **Date:** 2026-12-09

## 1. Executive Verdict

- **76 / 76** Lean 4 declarations referenced via `\leantag{...}` in the manuscript (after expanding brace shorthands `rung{1,2,3}Spec_simple` and `rung1_block{0,1,2,3}_trace`) exist in the stated `NorrellR2/*.lean` modules with mathematically faithful signatures (zero vacuous hypotheses, zero dummy definitions).
- **0** non-comment occurrences of `sorry`, `admit`, `axiom`, or `native_decide` across all 5 library modules (`7,143` lines total) and `NorrellR2.lean` (`5` lines).
- **0** disallowed axioms across all `395` exported environment theorems in `lean_stage2_receipt.txt` (every footprint is a subset of `{propext, Classical.choice, Quot.sound}`; zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
- **71 / 71** labels, **58 / 58** unique cross-references (0 undefined), **55 / 55** BibTeX keys cited (0 unused).
- **1** file-hash typo and **4** bridge/reporting precision issues caught (all fixable surgically in `norrell_r2_poisson_recursion.tex`, zero edits needed to `lean_proofs/`):
  1. **`[BRIDGE-1 — SHA-256 typo, tex line 1103]`**: `NorrellR2.lean` is printed as `\shatag{acddeb6219e0}` (dropped `d`); true SHA-256 prefix on disk and in `lean_stage2_receipt.txt:161` is **`acddeb62d19e`**.
  2. **`[BRIDGE-2 — Exported vs. user-declared theorem count, abstract line 139, Sec. 6 line 1025, Tables 6–7]`**: The reported `395` exported theorems matches the exact Lean environment `#print axioms` count (`115 + 43 + 112 + 63 + 62 = 395`), of which `138` are Lean auto-generated equation/injectivity/sizeOf lemmas (e.g., `.eq_1`, `.congr_simp`, `.sizeOf_spec`, `.inj`, `.injEq`). Across the five source files there are **`303` user-written `theorem`/`lemma` declarations** (`242` non-private, `61` `private`), plus `98` headline declarations printed individually in `lean_stage2_receipt.txt`. State both counts plainly so a reader running `grep -E 'theorem|lemma'` sees exact reconciliation.
  3. **`[BRIDGE-3 — Incremental replay vs. "full clean build", Sec. 6 line 1025]`**: `lean_stage2_receipt.txt:16-24` shows the `35.79 s` `lake build` (`build34.log`) *replayed* `Core`, `SeededRecursion`, `DFTBridge`, and `Rung1Cert`, compiling `SingleStageConverse` (`30 s`) and `NorrellR2` (`3.4 s`) — not a clean from-scratch build of all 3,308 Mathlib+project jobs. Clarify wording to "final incremental `lake build` replaying the first four modules and building `SingleStageConverse` (`30 s`) + `NorrellR2` (`3.4 s`) completes in `35.79 s` (individual module compile times in Table 7)".
  4. **`[BRIDGE-4 — Visibility of log3_choose_ge, Sec. 5.3 line 914 & Table 6 line 1051]`**: `NorrellR2.log3_choose_ge` (`SingleStageConverse.lean:1883`) is a `private theorem`, so it does not appear as its own line in the exported `#print axioms` list (its axioms are transitively included in `uniform_log3_LB_ge` and `minExpLB_tendsto_gammaInf`, both verified `⊆ {propext, Classical.choice, Quot.sound}`). Note `(private helper)` where cited in Table 6 / prose.
  5. **`[BRIDGE-5 — Origin split of standalone Core.lean definitions, Sec. 6 line 1025]`**: Sec. 6 says `Core.lean` reproduces `IsProdStab3, stabRankP, norA, norB, norP, norrellAmp1, norrellProdBound` matching `NorrellProductFamily.lean`. Precisely: `IsProdStab3`, `norScalar`, `norA`, `norB`, `norP`, and `norrellProdBound` are defined directly in `NorrellProductFamily.lean` (`9847007bd1a84a69...`), while `omega3`, `stabPeriod`, `zeta`, `digitsP`, `affinePtP`, `quadPhaseP`, `stabVecP`, `IsStabP`, `DecompCards`, `stabRank`, `stabRankP`, `norZ`, and `norrellAmp1` live in its imported `stabrank` modules (`Basic.lean`, `Stabilizer/IsStabP.lean`, `Stabilizer/Rank.lean`, `ReflectQutrit.lean`, `NorrellShared.lean` at commit `f8b92ba730`). Clarify "matching `NorrellProductFamily.lean` and its imported `stabrank` core modules".

---

## 2. File SHA-256 & Line-Count Verification

| File | Paper Line / Table | Cited SHA-256 Prefix | Actual SHA-256 Prefix | Lines (Actual vs. Paper) | Forbidden Tokens (code) | Status |
|---|---|---|---|---:|---:|---|
| `lean_proofs/lean-toolchain` | L1103 | `7dc000621e00` | `7dc000621e00` | 1 (—) | n/a | OK |
| `lean_proofs/lakefile.toml` | L1103 | `4998a9778f02` | `4998a9778f02` | 17 (—) | n/a | OK |
| `lean_proofs/lake-manifest.json` | L1103 | `0676ea1ce4fe` | `0676ea1ce4fe` | 95 (—) | n/a | OK |
| `lean_proofs/NorrellR2.lean` | L1025, L1103 | `acddeb6219e0` | **`acddeb62d19e`** | 5 (5) | 0 | **TYPO (`[BRIDGE-1]`)** |
| `NorrellR2/Core.lean` | Table 7 | `60e665176647` | `60e665176647` | 1,236 (1,236) | 0 | OK |
| `NorrellR2/SeededRecursion.lean` | Table 7 | `42802c1548e2` | `42802c1548e2` | 1,151 (1,151) | 0 | OK |
| `NorrellR2/DFTBridge.lean` | Table 7 | `bac86ea9c863` | `bac86ea9c863` | 1,366 (1,366) | 0 | OK |
| `NorrellR2/Rung1Cert.lean` | Table 7 | `ab7d287c78ae` | `ab7d287c78ae` | 722 (722) | 0 | OK |
| `NorrellR2/SingleStageConverse.lean` | Table 7 | `7c5bbc81d1d3` | `7c5bbc81d1d3` | 2,668 (2,668) | 0 | OK |
| `NorrellProductFamily.lean` (RO) | L1025, Table 6 | `9847007bd1a84a69` | `9847007bd1a84a69` | 1,489 (—) | n/a | OK |

### Theorem-Count Breakdown per Module

| Module | Lines | Exported Env. Thms (Receipt / Table 7) | User-Declared `theorem`/`lemma` (Total) | User-Declared Non-Private | Compile Time (Receipt) |
|---|---:|---:|---:|---:|---:|
| `Core.lean` | 1,236 | 115 | 72 | 68 | 7.1 s |
| `SeededRecursion.lean` | 1,151 | 43 | 40 | 36 | 6.8 s |
| `DFTBridge.lean` | 1,366 | 112 | 72 | 67 | 16 s |
| `Rung1Cert.lean` | 722 | 63 | 50 | 31 | 30 s |
| `SingleStageConverse.lean` | 2,668 | 62 | 69 | 40 | 30 s |
| **Total** | **7,143** | **395** (incl. 138 auto-gen) | **303** | **242** | **35.79 s final replay** |

---

## 3. Complete Table of Cited `\leantag` Declarations (76 / 76 Found)

Abbreviations for standard Lean 4 axioms: `P = propext`, `C = Classical.choice`, `Q = Quot.sound`.

| # | Cited Declaration | Module : Line | Visibility / Kind | Axioms (from Receipt) | Statement Match |
|---:|---|---|---|---|---|
| 1 | `stabRankP` | `Core.lean:239` | public `def` | def | Matches `StabRank.stabRankP` |
| 2 | `IsProdStab3` | `Core.lean:244` | public `def` | def | Matches `StabRank.IsProdStab3` |
| 3 | `stabRankP_le_prodStabRank` | `Core.lean:424` | public `theorem` | `[P, C, Q]` | `stabRankP 3 ψ ≤ prodStabRank ψ` |
| 4 | `norA` | `Core.lean:581` | public `def` | def | `(1, 1, -2) : ZMod 3 → ℂ` |
| 5 | `norB` | `Core.lean:584` | public `def` | def | `(-1, -1, -1) : ZMod 3 → ℂ` |
| 6 | `norP` | `Core.lean:587` | public `def` | def | `norA v + omega3 ^ k.val * norB v` |
| 7 | `norrellAmp1` | `Core.lean:591` | public `def` | def | `norScalar * norA v` |
| 8 | `norP_isStabP` | `Core.lean:637` | public `theorem` | `[P, C, Q]` | `P(k)` satisfies `IsStabP 3` |
| 9 | `norPStd_quad_phase` | `Core.lean:720` | public `theorem` | `[P, C, Q]` | `P_std(c)[z] = ω^{2cz^2 + c}` |
| 10 | `cliffordU_unitary` | `Core.lean:786` | public `theorem` | `[P, C, Q]` | `-X_3^2 F_3` unitary |
| 11 | `cliffordU_mulVec_norrellStd` | `Core.lean:851` | public `theorem` | `[P, C, Q]` | `-X_3^2 F_3 |N_std⟩ = |N_stab⟩` |
| 12 | `dictVec_not_proportional` | `Core.lean:973` | public `theorem` | `[P, C, Q]` | Lemma 2.2 (holds for all `m : ℕ`) |
| 13 | `psi3_eq` | `Core.lean:1012` | public `theorem` | `[P, C, Q]` | `Ψ_3(c) = X + ω^c Y` |
| 14 | `prodStabRank_psi3Vec_le` | `Core.lean:1054` | public `theorem` | `[P, C, Q]` | `χ_prod(Ψ_3(c)) ≤ 3` |
| 15 | `matrix_poisson_tensor` | `Core.lean:1172` | public `theorem` | `[P, C, Q]` | Lemma 2.4 eq. (P), arbitrary `H` |
| 16 | `norrellProdBound` | `Core.lean:1230` | public `def` | def | Matches Round-1 `R(t, s)` verbatim |
| 17 | `macWilliams` | `SeededRecursion.lean:44` | public `theorem` | `[P, C, Q]` | Lemma 2.3 `Z_H(β) = 3^h W_H(β)` |
| 18 | `seed_implied_hypotheses` | `SeededRecursion.lean:158` | public `theorem` | `[P, C, Q]` | Lemma 3.1(1): `1 ≤ n₀ ∧ 1 ≤ d₀ ∧ (I1) ∧ 4n₀+1 ≤ d₀` |
| 19 | `sRandNat_spec` | `SeededRecursion.lean:292` | public `theorem` | `[P, C, Q]` | Eq. (3.2) two-sided spec |
| 20 | `sRandNat_ge_two_det` | `SeededRecursion.lean:322` | public `theorem` | `[P, C, Q]` | `s_rand^{(C_det)}(u) ≥ 2` |
| 21 | `D_sched_strictMono` | `SeededRecursion.lean:331` | public `theorem` | `[P, C, Q]` | Lemma 3.1(3) strict monotonicity |
| 22 | `W_H_blockSeed` | `SeededRecursion.lean:477` | public `theorem` | `[P, C, Q]` | Lemma 3.2 eq. (3.6) factorization |
| 23 | `exists_random_rows_le` | `SeededRecursion.lean:583` | public `theorem` | `[P, C, Q]` | Lemma 3.2 averaging existence |
| 24 | `prodStabRank_triple_lt_of_seed` | `SeededRecursion.lean:763` | public `theorem` | `[P, C, Q]` | Thm. 1(a): `χ_prod(|N⟩^{⊗3t}) < C_exist β₀^t` |
| 25 | `prodStabRank_all_m_rpow_of_seed` | `SeededRecursion.lean:922` | public `theorem` | `[P, C, Q]` | Thm. 1(a) eq. (3.3) for all `m : ℕ` |
| 26 | `gammaNorrellProd_le_of_seed` | `SeededRecursion.lean:1039` | public `theorem` | `[P, C, Q]` | `γ_N^prod ≤ log(num/den) / (3 log 3)` |
| 27 | `gammaNorrell_le_gammaNorrellProd` | `SeededRecursion.lean:1062` | public `theorem` | `[P, C, Q]` | `γ_N ≤ γ_N^prod` |
| 28 | `exponent_lt_m21_of_pow7` | `SeededRecursion.lean:1101` | public `theorem` | `[P, C, Q]` | `num^7 < 10552 * den^7 → γ < log₃(10552)/21` |
| 29 | `CylSpec.cylMatrix_simple` | `DFTBridge.lean:334` | public `theorem` | `[P, C, Q]` | Distinct weight-2 cols (`s, r ≥ 3`) |
| 30 | `CylSpec.trace_cylTransfer_pow_ring` | `DFTBridge.lean:600` | public `theorem` | `[P, C, Q]` | Lemma 4.2(1) ring functoriality |
| 31 | `OrbitDecomp.trace_pow_eq_sum_blocks` | `DFTBridge.lean:1067` | public `theorem` | `[P, C, Q]` | Lemma 4.2(2) general `HasShiftDFT` ring |
| 32 | `CylSpec.cylTransfer_rot_invariant` | `DFTBridge.lean:1077` | public `theorem` | `[P, C, Q]` | Shift invariance when `I` rot-invariant |
| 33 | `trace_pow_eq_sum_blocks_zmod_prime` | `DFTBridge.lean:1141` | public `theorem` | `[P, C, Q]` | Lemma 4.2(2) specialized to `ZMod p` |
| 34 | `cylTransfer_frob7_invariant` | `DFTBridge.lean:1168` | public `theorem` | `[P, C, Q]` | Lemma 4.2(3) `σ`-invariance |
| 35 | `frob7_coset_traces_eq` | `DFTBridge.lean:1272` | public `theorem` | `[P, C, Q]` | Lemma 4.2(3) `{1,2,4}` & `{3,5,6}` collapse |
| 36 | `crt_unique_nat_primes` | `DFTBridge.lean:1327` | public `theorem` | `[P, C, Q]` | Lemma 4.2(4) multi-prime uniqueness |
| 37 | `scaledZNat_cyl_eq_of_ring_mod` | `DFTBridge.lean:1356` | public `theorem` | `[P, C, Q]` | Lemma 4.2(4) single-modulus `ZMod N` |
| 38 | `rung1Spec_simple` | `Rung1Cert.lean:192` | public `theorem` | `[P, C, Q]` | `⟨4, 8, [(0,2),(1,3)], [0,1,2], 2⟩` simple |
| 39 | `rung1Primes_prod` | `Rung1Cert.lean:230` | public `theorem` | `[P]` | `rung1Primes.prod = rung1Mod` |
| 40 | `rung1W_rel` | `Rung1Cert.lean:262` | public `theorem` | `[P, C, Q]` | `w^2 + w + 1 = 0` in `ZMod rung1Mod` |
| 41 | `rung1_hasShiftDFT` | `Rung1Cert.lean:268` | public `theorem` | `[P, C, Q]` | `HasShiftDFT` witness mod `rung1Mod` |
| 42–45 | `rung1_block{0,1,2,3}_trace` | `Rung1Cert.lean:559,564,569,574` | public `theorem` | `[P]` | All 4 block traces mod `N₁` via `rfl` |
| 46 | `rung1_scaledZ_eq` | `Rung1Cert.lean:580` | public `theorem` | `[P, C, Q]` | Unconditional `41^176 Z_{A_1}(154/41) = V_1` |
| 47 | `rung1_I2_ineq` | `Rung1Cert.lean:598` | public `theorem` | `[P]` | `3^176 * 41^176 * rung1V < 154^352` |
| 48 | `gammaNorrellProd_rung1_lt_m21` | `Rung1Cert.lean:624` | public `theorem` | `[P, C, Q]` | `γ_N^prod < log₃(10552) / 21` |
| 49 | `gammaNorrellProd_rung1_lt` | `Rung1Cert.lean:631` | public `theorem` | `[P, C, Q]` | Unconditional `γ_N^prod < 401531/1000000` |
| 50 | `gammaNorrell_rung1_lt` | `Rung1Cert.lean:637` | public `theorem` | `[P, C, Q]` | Unconditional `γ_N < 401531/1000000` |
| 51 | `rung2Spec_simple` | `Rung1Cert.lean:645` | public `theorem` | `[P, Q]` | `⟨6, 18, [], [0,1,2,3], 1⟩` simple |
| 52 | `gammaNorrellProd_rung2_lt` | `Rung1Cert.lean:668` | public `theorem` | `[P, C, Q]` | Conditional on single `hTrace : 61^540 Z_{A_2} = rung2V` |
| 53 | `rung3Spec_simple` | `Rung1Cert.lean:685` | public `theorem` | `[P, Q]` | `⟨7, 25, [], [0,1,2,4], 1⟩` simple |
| 54 | `gammaNorrellProd_rung3_lt` | `Rung1Cert.lean:708` | public `theorem` | `[P, C, Q]` | Conditional on single `hTrace : 89^875 Z_{A_3} = rung3V` |
| 55 | `cH_mod_three_eq` | `SingleStageConverse.lean:188` | public `theorem` | `[P, C, Q]` | Prop. 3(a) eq. (5.2) |
| 56 | `fHat_blockDiagMat` | `SingleStageConverse.lean:293` | public `theorem` | `[P, C, Q]` | Multiplicativity on direct sums |
| 57 | `exists_sharp_2core_ge_two` | `SingleStageConverse.lean:460` | public `theorem` | `[P, C, Q]` | 2-core distinct-nonzero sharpness (`h ≥ 2`) |
| 58 | `exists_sharp_olson` | `SingleStageConverse.lean:482` | public `theorem` | `[P, C, Q]` | Olson multiset sharpness (`h ≥ 1`) |
| 59 | `h1_distinct_nonzero_cH_eq_one` | `SingleStageConverse.lean:514` | public `theorem` | `[P, C, Q]` | `h = 1` distinct-nonzero impossibility |
| 60 | `EisLoc.toComplex_inj` | `SingleStageConverse.lean:686` | public `theorem` | `[P, C, Q]` | Injectivity of `R = ℤ[ω]_{(π)} ↪ ℂ` |
| 61 | `collectedCoeff_sum_eq_norAPowVec` | `SingleStageConverse.lean:894` | public `theorem` | `[P, C, Q]` | Soundness of formal expansion in `D_{3t+s}` |
| 62 | `R_single_ge_sharp` | `SingleStageConverse.lean:1291` | public `theorem` | `[P, C, Q]` | Prop. 3(b) first inequality of eq. (5.4) |
| 63 | `R_single_ge_LB` | `SingleStageConverse.lean:1368` | public `theorem` | `[P, C, Q]` | Prop. 3(b) non-factored `≥ LB(t, s, h)` |
| 64 | `R_single_factored_ge_LB` | `SingleStageConverse.lean:1432` | public `theorem` | `[P, C, Q]` | Prop. 3(b) factored `≥ LB(t, s, h)` |
| 65 | `LB_eq_norrellProdBound` | `SingleStageConverse.lean:1442` | public `theorem` | `[P, C, Q]` | `LB t s 1 = norrellProdBound t s` |
| 66 | `rank_deficient_poisson_collapse` | `SingleStageConverse.lean:1462` | public `theorem` | `[P, C, Q]` | Fiber collapse `3^{t + rank(H')}` |
| 67 | `pi_localization_sharp` | `SingleStageConverse.lean:1603` | public `theorem` | `[P, C, Q]` | `muSharp = (-ω/π, 1/π, 0) ∉ EisLoc` |
| 68 | `existsUnique_rhoStar` | `SingleStageConverse.lean:1794` | public `theorem` | `[P, C, Q]` | Unique `ρ* ∈ (1/8, 1/2)` |
| 69 | `existsUnique_rhoSing` | `SingleStageConverse.lean:1810` | public `theorem` | `[P, C, Q]` | Unique `ρ_sing ∈ (1/4, 1/2)` |
| 70 | `gammaInf_gt` | `SingleStageConverse.lean:1861` | public `theorem` | `[P, C, Q]` | `401823 / 1000000 < gammaInf` |
| 71 | `log3_choose_ge` | `SingleStageConverse.lean:1883` | `private theorem` | transitive (`[P, C, Q]`) | Elem. `n h₃(k/n) - log₃(n+1) ≤ log₃ C(n,k)` (`[BRIDGE-4]`) |
| 72 | `LB_tail_chernoff` | `SingleStageConverse.lean:1983` | public `theorem` | `[P, C, Q]` | Eq. (5.8) Chernoff tail upper bound |
| 73 | `uniform_log3_LB_ge` | `SingleStageConverse.lean:2042` | public `theorem` | `[P, C, Q]` | Eq. (5.9) uniform lower bound (`3t+s ≥ 1`) |
| 74 | `minExpLB_tendsto_gammaInf` | `SingleStageConverse.lean:2314` | public `theorem` | `[P, C, Q]` | Prop. 3(c)(i) eq. (5.5) `Tendsto ... γ_∞` |
| 75 | `gammaMixed_ge_superadditive` | `SingleStageConverse.lean:2364` | public `theorem` | `[P, C, Q]` | `liminf ≥ (3 γ_∞ + u ρ_sing) / (3 + u)` (`u ≥ 0`) |
| 76 | `exists_mixed_saddle_strict` | `SingleStageConverse.lean:2471` | public `theorem` | `[P, C, Q]` | Existence + strictness of `z > 1` (`u > 0`) |

*(Also checked inline non-`\leantag` reference `gammaMixed` at `SingleStageConverse.lean:2359`: defined accurately as `Filter.liminf (fun t : ℕ => minExpAt t (Nat.floor (u * (t : ℝ)))) Filter.atTop`, matching Table 6's disclosure that uniqueness of `z*(u)` and the `lim =` saddle equality are proved on paper in Section 5.3.)*

---

## 4. Standalone Definition Identity: `NorrellR2/Core.lean` vs. Round-1 `stabrank`

| Symbol | `NorrellR2/Core.lean` | Upstream `phase2_audit/stabrank/lean_proofs/LeanProofs/...` | Equivalence |
|---|---|---|---|
| `omega3` | `L36`: `Complex.exp (2 * Real.pi * Complex.I / 3)` | `Basic.lean:16` | **Token-for-token identical** |
| `stabPeriod` | `L186`: `\| 2 => 4 \| p => p` | `Stabilizer/IsStabP.lean:45` | **Token-for-token identical** |
| `zeta` | `L193`: `Complex.exp (2 * Real.pi * Complex.I / (stabPeriod p : ℂ))` | `Stabilizer/IsStabP.lean:64` | **Token-for-token identical** |
| `digitsP` | `L200`: `finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)` | `Stabilizer/IsStabP.lean:110` | **Token-for-token identical** |
| `affinePtP` | `L204`: `fun i => x0 i + ∑ j, y j * W j i` | `Stabilizer/IsStabP.lean:114` | **Token-for-token identical** |
| `quadPhaseP` | `L209`: `(stabPeriod p / p) * ∑ i, ∑ j, (Q i j).val * (y i).val * (y j).val + ∑ i, (l i).val * (y i).val` | `Stabilizer/IsStabP.lean:120` | **Token-for-token identical** |
| `stabVecP` | `L215`: sum over `y : Fin k → ZMod p`, `if x = affinePtP x0 W y then zeta p ^ quadPhaseP Q l y else 0` | `Stabilizer/IsStabP.lean:127` | **Token-for-token identical** |
| `IsStabP` | `L222`: `∃ c k x0 W Q l, c ≠ 0 ∧ Injective (affinePtP x0 W) ∧ v = fun idx => c * stabVecP ...` | `Stabilizer/IsStabP.lean:136` | **Token-for-token identical** |
| `DecompCards` | `L229`: `{ k \| ∃ S : Finset (ι → ℂ), S.card = k ∧ (∀ σ ∈ S, IsStab σ) ∧ ψ ∈ Submodule.span ℂ ↑S }` | `Stabilizer/Rank.lean:42` | **Token-for-token identical** |
| `stabRank` | `L235`: `sInf (DecompCards IsStab ψ)` | `Stabilizer/Rank.lean:52` | **Token-for-token identical** |
| `stabRankP` | `L239`: `stabRank (IsStabP p) v` | `Stabilizer/IsStabP.lean:143` | **Token-for-token identical** |
| `IsProdStab3` | `L244`: `∃ f : Fin n → (ZMod 3 → ℂ), (∀ i, IsStabP 3 (fun idx => f i (digitsP 3 1 idx 0))) ∧ v = fun idx => ∏ i, f i (digitsP 3 n idx i)` | `NorrellProductFamily.lean:59` | **Token-for-token identical** |
| `prodStabRank` | `L250`: `stabRank (IsProdStab3 (n := n)) v` | `NorrellProductFamily.lean:957` (inlined identically) | **Definitionally identical** |
| `norScalar` | `L565`: `(Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) / 6` | `NorrellProductFamily.lean:128` | **Token-for-token identical** |
| `norZ` | `L575`: `\| 0 => 1 \| 1 => 1 \| 2 => -2` | `ReflectQutrit.lean:185`: `if v = 2 then -2 else 1` | **Extensionally identical on `ZMod 3`** |
| `norA` | `L581`: `((norZ v : ℤ) : ℂ)` | `NorrellProductFamily.lean:132` | **Identical** |
| `norB` | `L584`: `-1` | `NorrellProductFamily.lean:136` | **Token-for-token identical** |
| `norP` | `L587`: `norA v + omega3 ^ k.val * norB v` | `NorrellProductFamily.lean:139` | **Token-for-token identical** |
| `norrellAmp1` | `L591`: `norScalar * norA v` (`: ZMod 3 → ℂ`) | `NorrellShared.lean:19` (`: Fin 3 → ℂ`, bridged at `NorrellProductFamily.lean:142`) | **Definitionally equal domain (`ZMod 3 = Fin 3`), identical values** |
| `norrellProdBound` | `L1230`: `3^(t+1) + ∑ j, ∑ l, if 3 ≤ (t-j)+(s-l) then t.choose j * s.choose l * 3^j else 0` | `NorrellProductFamily.lean:550` | **Token-for-token identical** |

*(Note: `NorrellR2` does not import `phase2_audit/stabrank`, so equivalence above is established by automated/line-by-line inspection rather than a Lean `rfl` cross-import check; this boundary remains explicitly disclosed in Section 6.)*
