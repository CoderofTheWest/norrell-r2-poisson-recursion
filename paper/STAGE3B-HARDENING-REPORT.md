# Stage 3B Hardening Report — Unified Round-2 Qutrit Norrell Paper (`PNP-C006` + `PNP-C007`)

- **Date:** 2026-12-09 (local Apple Silicon CPU, `$0` compute, zero GPU)
- **Scope:** Stage 3B hardening pass strictly inside `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/audit_norrell_r2/paper/`. Zero edits to `lean_proofs/`, `lean_stage2_receipt.txt`, `phase2_audit/`, sibling `audit_*` directories, mission-root `.md` files, `/Volumes/T9`, or live servers. Zero PRs, GitHub comments, pushes, Zenodo uploads, or emails.
- **Outcome:** **PASS — READY FOR STAGE 4 (Release-Bundle Packaging).** Zero fatal flaws found; all **15** referee/bridge findings (8 moderate, 7 minor) repaired surgically in `norrell_r2_poisson_recursion.tex` and recompiled via `/opt/homebrew/bin/tectonic` to a verified 30-page PDF.

---

## 1. Deliverables Added / Updated in `audit_norrell_r2/paper/`

| File | Action | Size (B) | SHA-256 (12-char prefix) | Notes |
|---|---|---:|---|---|
| `norrell_r2_poisson_recursion.tex` | **Updated** (was `b1dc3711a93b`) | 170,043 | `df2171aa187d` | 36 surgical replacements closing `REF-1..15` (`BRIDGE-1..5`) |
| `norrell_r2_poisson_recursion.pdf` | **Recompiled** (was `fac4dc44a77c`) | 484,201 | `3c8d7d3fa3b4` | 30 pages, letter, 0 undefined refs/cites, 0 `??`, verbatim App. B |
| `fuzz_and_sieve.py` | **Added** | 89,905 | `03b3175c0101` | Clean-room Thm. 1(b) fuzzer, pure `s=0` exact sieve, mixed runner, Tables 1–5 80-digit audit |
| `sieve_mixed_helper.c` | **Added** | 10,288 | `16302eeb010f` | Zero-float directed-rounding 64-bit dyadic C helper (compiled on the fly by `fuzz_and_sieve.py` via `clang -O3 -Wall -Wextra`, 0 warnings; Mach-O binary removed post-run) |
| `verify_prose_bridges.py` | **Added** | 20,409 | `a3c9a54355a5` | Automated `\leantag`, `\shatag`, `\label`/`\ref`, `\cite`, axiom-receipt, and `Core.lean` vs. `stabrank` bridge checker |
| `PROSE-BRIDGE-AUDIT.md` | **Added** | 20,136 | `b85b820a00ff` | Full 76/76 declaration table, theorem-count split, and 20-symbol `Core.lean` definition equivalence matrix |
| `HOSTILE-REFEREE-REPORT.md` | **Added** | 19,554 | `87dc5cf6f48e` | Cold adversarial review covering Lemma A.2, Thm. 1(b) base cases, Prop. 3(c)(i) saddle/limit, citations, and 15-item ledger |
| `references.bib` | Unchanged | 19,136 | `729ebc003e0b` | 55/55 cited, 0 BibTeX warnings |
| `cert_integers.tex` | Unchanged | 6,950 | `124c914263fa` | Auto-generated verbatim from `Rung1Cert.lean` |
| `make_figures.py` | Unchanged | 17,585 | `ecb8eafe80cd` | Figures untouched (`fig_exponent_ladder.{pdf,png}`, `fig_single_stage_dips.{pdf,png}`) |

*(Companion compile intermediates in `paper/`: `.aux` `46fefc041c84`, `.bbl` `13f16e71db33`, `.blg` `0f38452b3838`, `.log` `fcdc6b8350e7`, `.out` `fba46d193acd`; figures: `fig_exponent_ladder.pdf` `53cb7695aeb3`, `fig_exponent_ladder.png` `dcb63073d99a`, `fig_single_stage_dips.pdf` `a6cd9a124b68`, `fig_single_stage_dips.png` `14b6592624ac`. Scratch visual-inspection page renders live only in the conversation artifact scratch directory, outside `audit_norrell_r2/paper/`.)*

---

## 2. Summary of Executed Verification Runs

### 2.1 Executable Fuzzing of Theorem 1(b) (`fuzz_and_sieve.py`, exit code 0)
- **Single-qutrit frame bridge & dictionary atoms:** Verified unitarity of `X_3, Z_3, F_3, P_3, S_3`, Clifford frame maps `-sqrt(3) X_3^2 F_3 : (a_std, b_std) -> (a_stab, b_stab)` and `sqrt(3) X_3 F_3 : (a_std, b_std) -> (a_P, b_P)`, **caught `-X_3 |N_stab⟩ ≠ |N_P⟩` (true map `-X_3^2 |N_stab⟩ = |N_P⟩`, fixed in Table 2)**, quadratic phase identity `(2.2)`, dictionary relations `(2.3)`, `Ψ_3(c)` `(2.4)` in all three frames, and Pullagurla's `m = 4` rank-7 identity.
- **Tiny `(I2)`-valid ring-structured seeds & Lemma 3.1 schedule:** Verified duplicate-column ring seeds at `s = 1, r = 1, d_0 = 9` and `s = 1, r = 2, d_0 = 18` with `β_0 = 189/50 ∈ (3, β_mf)` satisfy `(I2)`, `(I1)`, `d_0 ≥ 4 n_0 + 1`, Chevalley–Warning vacuity `W_A(1) ≥ 2`, `s_rand^{(C)}(u) ≥ α`, `D^{(C)}(u) - D^{(C)}(u-1) ∈ {1, 2}`, and sawtooth resets `∈ {-n_0, -(n_0 - 1)}` for `u = 1..49`.
- **Inhomogeneous cyclic-ring transfer matrices:** 35 randomized exact `ℤ[ω]` ring-trace tests across `(s, r) ∈ {(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3)}` matched brute force over `𝔽_3^{sr}` identically.
- **Conditional-expectation derandomization (dual & single potential):** Verified entry-by-entry exact `ℤ[ω]` dual-potential `(β_0, 1)` derandomization on a 2-layer seed (`u = 1..7`, spanning `k = 0`, `k = 1, q = 0`, `k = 1, q > 0`) and on the `(I2)`-valid `d_0 = 9` seed (`u = 1, 5, 9, 10`), checking exact agreement with brute-force conditional expectations, tower-property telescoping `avg = prev_phi`, `Φ ≤ 2`, and both inequalities of eq. `(3.8)`. Also verified Remark 3.3's single-potential `β_0` variant (`W_b - β_0^u ≤ 3^{-s_r}(W_{H_0} - β_0^u)`).
- **`β = 1` MacWilliams prefix backtracker vs. direct-RREF odometer:** Exact set equality across all derandomized instances plus 15 randomized rank-deficient / duplicate-row / zero-column stress instances, with `oracle_calls ≤ 2 u M_u + 1` and `|ker(H_u)| ≤ 3^u` on every run.
- **Exact DFS streaming decomposition of `a^{⊗m}`:** Verified in exact `ℤ[ω]^{3^m}` across `m = 0..6` (`t = 0, 1, 2`, `rem = 0, 1, 2`, crossing `k = 1` with `d_0 = 2, n_0 = 1`), in both computational (`std`) and `stabrank` (`stab`) frames, for dual+MacWilliams, single+RREF, and rank-deficient schedules, confirming exact `3^{D_max} a^{⊗m}` identity and base-case `u = 0` scaling.
- **Exact quadratic-phase `#3-XCOL`:** 8 edge cases (`n = 0, m = 0, q_eq = 0`; `n = 0` consistent/inconsistent; `n = 0, m = 2`; zero-diagonal symmetric `Q` requiring `v_j ← v_j + v_i` congruence pivot; inconsistent `Mx = d`; `l_j = 0` and duplicate constraints) plus 80 random instances (`n ∈ [0, 5], m ∈ [0, 6]`), verifying exact `3^{D_max}` divisibility of both Eisenstein coordinates and exact equality with brute force.
- **Lemma A.2 backward Clifford evolution (column-reduced systematic form + rank-2 symmetric `Q` congruence update):** 250 random circuits (`n_eff ∈ [1, 4], G ∈ [0, 28]`) plus 50 targeted `CX_piv_zero` circuits matched dense complex statevectors after every gate (tol `1e-11`), preserving `G[p_c, c'] = δ_{c,c'}`, symmetry of `Q`, `k + a ≡ g_F (mod 2)`, and `k + (a mod 2) ≤ g_F`. Branch hits across all 12 branches: `X: 584`, `Z: 661`, `P: 704`, `S: 717`, `CX_nonpiv: 521`, `CX_piv_nonzero: 310`, `CX_piv_zero: 18`, `F_2a_nopivot: 508`, `F_2a_repivot: 81`, `F_2b_c0: 110`, `F_2b_c1: 55`, `F_2b_c2: 42`.
- **Deferred-measurement qutrit Clifford+`|N_std⟩` and `|N_stab⟩` amplitudes:** 60 randomized circuits (`n ∈ [1, 3]`, 30 `|N_std⟩` + 30 `|N_stab⟩`) with mid-circuit non-adaptive fixed post-selected computational-basis measurements, fresh `|N⟩` re-injections (including `m > n`), and fresh `|0⟩`-resets (`p_0 > 0`), confirming exact symbolic representation in `2^{-m/2} 3^{-g_F/2} ℤ[ω]` (and `6^{-m/2} 3^{-g_F/2} ℤ[ω]` for `|N_stab⟩`) and agreement with sequential physical projection simulation (tol `1e-11`).

### 2.2 Clean-Room Exact-Integer Proposition 3(c)(ii) Finite Sieve (`fuzz_and_sieve.py` + `sieve_mixed_helper.c`)
- **Pure `s = 0` (`1 ≤ t ≤ 2,338, 0 ≤ h ≤ t`):** **2,736,629** pairs exhausted directly in exact Python arbitrary-precision integers (note `1 ≤ t ≤ 2,337` is `2,734,290` pairs; `t = 2,338` adds `2,339`) in **`2.23 s`**:
  - vs. `(334/89)^t`: **357** exceptions, `0` ties, unique max `t, h` = `(390, 0, 79)`.
  - vs. `10,552^{t/7}`: **1,162** exceptions, unique tie = **`(7, 0, 1)`** (only pure exception with `h ≤ 1`), unique max `t, h` = `(1,014, 0, 207)`.
  - Unique pure global minimum: **`(22, 0, 4)`** (`m = 66`, `LB = 3,854,040,270,871`, `γ ≈ 0.39967974`).
- **Mixed `s ≥ 1` (`[0, 10,009] × [1, 619]`):** **6,196,190** pairs (strictly containing the unpadded `[0, 10,006] × [1, 615] = 6,154,305`-pair box) verified via zero-float directed-rounding 64-bit dyadic integer pruning (`sieve_mixed_helper.c`, final-row `CHK_T/CHK_S/CHK_N/CHK_D/CHK_3` bounds asserted against exact Python `int`) plus full arbitrary-precision Python integer verification across all `0 ≤ h ≤ t + s` for every unpruned suspect:
  - vs. `(334/89)^{m/3}` (**`3.98 s`**; `6,165,112` single-term + `23,948` full dyadic tail + `7,130` Python exact suspects): **1,012** exceptions, `0` ties, unique max `t, m, h` = `(359, 1, 73)` (`m = 1,078`), max `s = 7` at `(77, 7, 18)` and `(82, 7, 19)`.
  - vs. `10,552^{m/21}` (**`69.30 s`**; `6,122,671` single-term + `54,471` full dyadic tail + `19,048` Python exact suspects): **5,192** exceptions, `0` ties, `0` exceptions at `t = 0` or `h ≤ 1`, unique max `t, m, h` = `(949, 1, 194)` (`m = 2,848`), max `s = 10` across **47** triples from `(129, 10, 30)` to `(315, 10, 68)`.
  - Unique mixed global minimum: **`(25, 1, 5)`** (`m = 76`, `LB = 319,604,967,508,481`, `γ ≈ 0.40000351`), with `LB(22,0,4)^76 < LB(25,1,5)^66`.
- **Combined totals:** **1,369** exceptions vs. Rung 3; **6,354** exceptions vs. Hunt Round 1 (unique tie `(7, 0, 1)`). Plus **200/200** random mixed `(t, s) ∈ [0, 120] × [1, 30]` brute-force cross-checks matched 100%.
- **Total `fuzz_and_sieve.py` wall time:** `94.85 s`.

### 2.3 Tables 1–5 & Inline Constants
- All 9 rows × 3 columns of Table 1 (8 decimals), all 5 Rung-3 improvement gaps (8 decimals), all rows of Table 3 (parameters, orbit dims, `β_0`, `γ`, `3^γ`, `γ_2`, `slope`, `3^slope`, `M_0`, `C_exist`, `C_det`, remainder factors, `s_rand`, bound bit-lengths, `V_k` digit/bit counts, SHA-256 prefixes, `3^{n_0} ∣ V_k`, 16-decimal truncated `(I2)` ratios, 25 distinct Rung-1 primes `≡ 1 mod 12` multiplying to `N_1`, two 57-bit out-of-basis Rung-3 primes `≡ 1 mod 21`, exact `154^7, 229^7, 334^7` inequalities, rational witnesses `577/1437, 293/730, 317/790`), and all 15 exact integer crossovers in Table 4 (at both `t-1` and `t`) **matched verbatim**.
- Inline numeric/algebraic defects caught and fixed: extent witness on L226 (`REF-1`), `-X_3` → `-X_3^2` in Table 2 (`REF-2`), `11.4°` → `14.91°` in Remark 4.4 (`REF-6`), `3/√4 = 1.5` → `4/2 = 2` at `(2, 1)` (`REF-7`), `3^{175} ≈ 3.16 × 10^{83}` → `3.14 × 10^{83}` and `7.5 × 10^{10}` → `7.6 × 10^{10}` (`REF-12`).

### 2.4 Prose-to-Lean Bridge & Post-Fix PDF Checks (`verify_prose_bridges.py`, `tectonic`, `pdftotext`, `pdftoppm`)
- **76 / 76** `\leantag` declarations present in `NorrellR2/*.lean` with matching statements; **0** forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`) in code; **0** disallowed axioms across all `395` exported environment theorems (`303` user-declared `theorem`/`lemma`, `242` non-private, `61` `private`, `138` auto-generated); `20 / 20` core standalone definitions matched to `NorrellProductFamily.lean` and its imported `stabrank` modules.
- **Post-fix `\shatag` audit:** `0` mismatches (fixed `NorrellR2.lean` `acddeb6219e0` → `acddeb62d19e`, `BRIDGE-1` / `REF-9`).
- **LaTeX / BibTeX integrity:** `30` pages (`612 × 792 pts`), `71` labels, `58` unique refs (`0` undefined), `55 / 55` BibTeX entries cited (`0` unused, `0` warnings in `.blg`), `0` `??` tokens, `0` new overfull hboxes (only two pre-existing `< 5 pt` line wraps at lines 224–225 [`3.78 pt`] and 768–769 [`4.64 pt`]).
- **Appendix B verbatim PDF extraction (`pdftotext`):** `rung1Mod` (437 digits, `97e5500cd70e139d...`), `rung1V` (403 digits, `9b9a201203f5640e...`), `rung2V` (1,327 digits, `6b1f87767de10f8f...`), `rung3V` (2,294 digits, `47ba31191ba4c488...`), and all 25 Rung-1 58-bit primes extracted verbatim from pages 29–30 of `norrell_r2_poisson_recursion.pdf`.
- **Visual page QA (`pdftoppm` + image inspection):** Inspected 12 rendered pages (`4, 5, 8, 10, 12, 16, 21, 23, 26, 28, 29, 30`), covering newly edited sections and 7 pages outside `{1,2,3,5,14,15,21,22,23,24,28,29}`. Layout clean throughout; Appendix A ends neatly on upper half of p. 29, Appendix B shows 25 primes + `N_1` + `V_1` intact on p. 29 and `V_2` + `V_3` intact on p. 30.

---

## 3. Read-Only Baseline SHA-256 Re-Check (All Unchanged)

| Prefix | Bytes | File | Status |
|---|---:|---|---|
| `7e7f44581585` | 69,173 | `audit_norrell_r2/STAGE1-PRIORITY-AND-PROOF-AUDIT.md` | **UNCHANGED** |
| `013e3a24d3a1` | 35,543 | `audit_norrell_r2/UNIFIED-SPEC.md` | **UNCHANGED** |
| `50b440ca8e28` | 8,266 | `audit_norrell_r2/verify_crt_indep.c` | **UNCHANGED** |
| `473855372cd4` | 12,356 | `audit_norrell_r2/verify_stage1_math.py` | **UNCHANGED** |
| `c1dbf649a40e` | 59,367 | `audit_norrell_r2/lean_stage2_receipt.txt` | **UNCHANGED** |
| `60e665176647` | 59,217 | `audit_norrell_r2/lean_proofs/NorrellR2/Core.lean` | **UNCHANGED** |
| `42802c1548e2` | 62,158 | `audit_norrell_r2/lean_proofs/NorrellR2/SeededRecursion.lean` | **UNCHANGED** |
| `bac86ea9c863` | 70,954 | `audit_norrell_r2/lean_proofs/NorrellR2/DFTBridge.lean` | **UNCHANGED** |
| `ab7d287c78ae` | 43,207 | `audit_norrell_r2/lean_proofs/NorrellR2/Rung1Cert.lean` | **UNCHANGED** |
| `7c5bbc81d1d3` | 154,861 | `audit_norrell_r2/lean_proofs/NorrellR2/SingleStageConverse.lean` | **UNCHANGED** |
| `9847007bd1a8` | 75,249 | `phase2_audit/stabrank/lean_proofs/LeanProofs/NorrellProductFamily.lean` | **UNCHANGED** |

*(Read-only errata logged for completeness, not edited: `UNIFIED-SPEC.md:22` still contains `|N_P⟩ = -X_3 |N_stab⟩` [true: `-X_3^2 |N_stab⟩`], and `STAGE1-PRIORITY-AND-PROOF-AUDIT.md:192` uses 1-based `T_1…T_r` with `M_{ℓ+1} = M_ℓ T_ℓ` [should be `T_{ℓ+1}`]. Both are fixed in the manuscript.)*

---

## 4. What Was Not Re-Executed in Stage 3B (Honest Boundary)

1. `lake build` was **not** re-run (all 5 `NorrellR2/*.lean` files and `lean_stage2_receipt.txt` were strictly read-only and verified SHA-256 unchanged from Stage 2).
2. `verify_crt_indep.c` was **not** re-run for Rungs 2 and 3 (80-prime and 137-prime 58-bit CRT traces remain backed by Stage 1's execution and `verify_crt_indep.c` unchanged `50b440ca8e28`; Rung 1 is unconditional in the pure Lean 4 kernel).
3. `verify_prose_bridges.py` verifies `Core.lean` vs. `phase2_audit/stabrank` by definition comparison rather than compiling a cross-importing Lean wrapper (leaving `phase2_audit/stabrank` untouched).
4. `Foss2026` (`doi:10.13140/rg.2.2.17297.47207`) remains uninspected behind ResearchGate's anti-bot gate, as disclosed in Section 1.1.
5. `pdflatex`/`latexmk` are not installed on this Mac; the PDF was compiled via `/opt/homebrew/bin/tectonic` (XeTeX engine). Note the Stage 3B `tectonic` build ran after editing `norrell_r2_poisson_recursion.tex`, so source compatibility with `pdflatex` (e.g., on arXiv) is preserved structurally via `\ifPDFTeX` guards but was not compiled under `pdflatex` locally.
6. Theorem 1(b)'s fuzzing covers small parameters (`m ≤ 6`, `u ≤ 10`, `n ≤ 5`, `n_eff ≤ 6`); asymptotic time/space bounds in Theorem 1(b) remain paper-proved (Tier 3), not machine-checked.
