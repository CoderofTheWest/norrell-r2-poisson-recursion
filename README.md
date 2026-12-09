# Graph-Seeded Ternary-Code Poisson Recursion and a Single-Stage Optimality Floor for the Qutrit Norrell State

- **Author:** Chris Hunt (independent researcher)
- **Date:** 2026-12-09
- **Version:** 1.0.0
- **Status:** Preprint, not peer reviewed (30 pp., US letter)
- **DOI:** `doi:10.5281/zenodo.25018720` (https://doi.org/10.5281/zenodo.25018720; concept DOI `10.5281/zenodo.25018719`)
- **Repository:** https://github.com/CoderofTheWest/norrell-r2-poisson-recursion
- **Predecessor (Round 1, distinct paper):** `doi:10.5281/zenodo.24994447` (concept DOI `10.5281/zenodo.24994446`, 2026-12-08; linked via `continues`)
- **License:** MIT (Lean 4, Python, and C code) / CC-BY-4.0 (manuscript PDF, LaTeX text, figures, documentation, and verification receipts) — see [`LICENSE`](LICENSE), matching Round 1.
- **AI-assistance disclosure:** Exploratory seed discovery, proof drafting, adversarial auditing, Lean 4.29.1 formalization, and LaTeX manuscript preparation were carried out with AI assistance under a human-directed verification workflow led by the author (see Section 6 of the preprint). All builds and verification runs executed locally on Apple Silicon CPU with zero GPU compute.

> **Want the 60-second overview first?** Open the [**2-page visual summary brief (`docs/norrell_r2_poisson_recursion_brief.pdf`)**](docs/norrell_r2_poisson_recursion_brief.pdf). *(Added on `main` post-release alongside DOI metadata in `CITATION.cff` and this header; tag [`v1.0.0`](https://github.com/CoderofTheWest/norrell-r2-poisson-recursion/tree/v1.0.0) at `67cd881` remains the frozen archival mirror of [Zenodo `10.5281/zenodo.25018720`](https://doi.org/10.5281/zenodo.25018720).)*

---

## Summary of Results

For the single-qutrit Norrell magic state `|N⟩ = (|0⟩ + |1⟩ − 2|2⟩) / √6` (local-Clifford equivalent to `(|1⟩ + |2⟩) / √2` and `(−|0⟩ + 2|1⟩ − |2⟩) / √6`), this archive accompanies `norrell_r2_poisson_recursion.pdf` (`30` pages, SHA-256 `3c8d7d3fa3b4cbb9fdee1179192c061489e91a712134a52e570626afe3da61c0`), establishing:

1. **Graph-seeded ternary-code Poisson recursion (Theorem 1):**
   - **Theorem 1(a) (Tier 1A — unconditional Lean 4.29.1):** Any matrix `A ∈ F_3^{n_0 × d_0}` and rational `β_0 = num/den ∈ (3, β_mf)` — where `β_mf = (3 + √21)/2 ≈ 3.79128785` (`γ_mf ≈ 0.40436035`) is the unseeded mean-field barrier — satisfying the single finite MacWilliams inequality `Z_A(β_0) < (β_0^2 / 3)^{d_0}` automatically yield `n_0 ≥ 1`, `d_0 ≥ 4 n_0 + 1`, `3^{n_0 + d_0} < β_0^{d_0}`, all-`m` pure single-qutrit product stabilizer-rank upper bounds `χ(|N⟩^{⊗m}) ≤ χ_prod(|N⟩^{⊗m}) ≤ 2^{m mod 3} C_exist β_0^{⌊m/3⌋}`, and `γ_N ≤ γ_N^prod ≤ (log_3 β_0)/3`.
   - **Theorem 1(b) (Tier 3 — audited prose + clean-room CPU fuzzing):** For constant-width cyclic ring-structured seeds `A`, entry-by-entry exact `Z[ω]` conditional-expectation derandomization yields a uniform deterministic streaming decomposition in `O_{s,r,β_0}(m^3)` working bits, giving deterministic polynomial-space exact algorithms for quadratic-phase `#3-XCOL` sums over `F_3^n` and exact qutrit Clifford+`|N⟩` circuit amplitudes in time `β_0^{m/3 + o(m)}`.

2. **Explicit certified cylindrical-graph exponent ladder (Theorem 2):**
   Instantiating Theorem 1 on three simple cyclic cylindrical-graph incidence matrices `A_k = A_{s, I, Sh, L}^{(r)}` lowers Round 1's single-stage record `γ_N^prod ≤ log_3(10,552)/21 ≈ 0.40154860 < 0.401549` (`m = 21`, rank `10,552`):

   | Rung / Threshold | Parameters `(s, n_0, d_0)` or Scope | `β_0` | `γ_N` (base 3) | Base `3^γ` | `γ_2` (base 2) | Existential crossover vs. Round 1 | Tier |
   |---|---|---|---:|---:|---:|---|---|
   | Mean-field barrier `γ_mf` | Unseeded Poisson | `(3+√21)/2` | `0.40436035` | `1.55929727` | `0.64089600` | — | Benchmark |
   | Single-stage floor `γ_∞` | `m → ∞`, `K`-adapt. `R`-affine | — | `0.40182375` | `1.55495797` | `0.63687558` | — | Tier 1A Lean 4 |
   | Hunt Round 1 (`zenodo.24994447`) | `m = 21, r = 10,552` (`h = 1`) | — | `0.40154860` | `1.55448799` | `0.63643947` | — | Prior Lean 4 |
   | **Rung 1 (`A_1`)** | `(4, 32, 176)`, `r = 8` | `154 / 41` | **`0.40153096` (`< 0.401531`)** | `1.55445787` | `0.63641151` | `m = 230,460` (`t = 76,820`; dual-pot. det. `265,932`) | **Tier 1A Lean 4** |
   | **Rung 2 (`A_2`)** | `(6, 108, 540)`, `r = 18` | `229 / 61` | **`0.40136942` (`< 0.401370`)** | `1.55418203` | `0.63615548` | `m = 45,273` (`t = 15,091`; dual-pot. det. `48,795`) | **Tier 1B Lean + CRT** |
   | **Rung 3 (`A_3`)** | `(7, 175, 875)`, `r = 25` | `334 / 89` | **`0.40126520` (`< 0.401266`)** | `1.55400408` | `0.63599029` | `m = 42,618` (`t = 14,206`; dual-pot. det. `44,847`) | **Tier 1B Lean + CRT** |

   *(Scope caveat: all improvements lower an asymptotic exponential constant only — Rung 3 still scales as `1.554004^m = 2^{0.635990 m}` and carries no implication for P vs. NP or practical cryptanalysis. Prefactors `(C_exist, C_det)` are `(87, 173)`, `(7,417, 14,833)`, and `(579,003, 1,158,006)`; the simplified single-potential direct-RREF variant in Section 3 achieves `C_exist` deterministically.)*

3. **Companion single-stage optimality floor (Proposition 3):**
   Over the discrete valuation ring `R = Z[ω]_(π)` (`π = 1 − ω`, norm `3`), any single-stage `K`-adaptive (even non-factored) `R`-affine expansion of the ternary-code Poisson identity, collected in the projective dictionary `D_{3t+s}`, retains support at least `LB(t, s, h)`. This identity reproduces Round 1's `R(t, s)` identically at `h = 1`, relies on a credited classical mod-3 non-cancellation congruence (Chevalley 1935; Warning 1935; Jennings 1941; Olson 1969; Smolensky 1987), is sharp at the prime `(π)` (matching Pullagurla's `m = 4` rank-7 identity, which divides by `ω − 1 = −π`), is 2-core sharp with distinct nonzero columns at `|M| = 2h` for all `h ≥ 2`, and obeys the exact asymptotic floor `γ_∞ = (1 + ρ*)/3 ≈ 0.40182375 > 0.401531` (where `3 ρ* = h_3(2 ρ*)`, `ρ* ≈ 0.20547126`), with mixed ratios `u = s/t > 0` strictly worse. Finite single-stage exceptions below `γ_∞` at `h ≥ 2` — including the unique global lower-bound minima `(22, 0, 4)` (`m = 66`, `LB = 3,854,040,270,871`, `γ ≈ 0.39967974`) and mixed `(25, 1, 5)` (`m = 76`, `LB = 319,604,967,508,481`, `γ ≈ 0.40000351`) — are **strictly lower-bound artifacts** from dropping `|M| ≤ 2h` buckets, not upper-bound decompositions.

---

## Verification Boundary (Tier 1A / Tier 1B / Tier 3)

| Tier | Covered Claims | Trusted Checking Base & Scope Notes |
|---|---|---|
| **Tier 1A** (unconditional pure-kernel Lean 4.29.1) | Core single-qutrit frame bridge, `D_m` non-proportionality, `Ψ_3(c)`, Poisson identity (`Core.lean`); Theorem 1(a) all-`m` bound and `limsup` (`SeededRecursion.lean`); cylindrical transfer matrix, minimal-orbit DFT, `s = 7` Frobenius similarity, CRT uniqueness (`DFTBridge.lean`); **unconditional Rung 1** `41^{176} Z_{A_1}(154/41) = V_1` (403 digits, SHA-256 `9b9a201203f5640e`) and `γ_N ≤ γ_N^prod < 0.401531` (`Rung1Cert.lean`, packed 25-prime 1,450-bit single-modulus `N_1` checked by pure-kernel `rfl` in `30 s`); Proposition 3(a), (b), and (c)(i) (`SingleStageConverse.lean`). | Standalone Lean project pinning `leanprover/lean4:v4.29.1` (Mathlib `v4.29.1`, `5` library modules totaling `7,143` lines + `5`-line `NorrellR2.lean`). **`395` exported Lean 4.29.1 environment theorems** (`115 + 43 + 112 + 63 + 62`) / **`303` user-declared `theorem`/`lemma` items** (`242` non-private, `61` `private`), alongside auto-generated equation/injectivity/`sizeOf`/auxiliary lemmas (`138` matching `.eq_*`/`.congr_simp`/`.sizeOf_spec`/`.inj`/`.injEq`); `98` headline declarations are printed individually in `lean_stage2_receipt.txt`. `0` non-comment `sorry`, `admit`, `axiom`, or `native_decide`. Every exported theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (`0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`). Caveats: `Core.lean` reproduces standalone definitions matching Round 1's `NorrellProductFamily.lean` (`9847007bd1a8`) and its imported `unitaryfoundation/stabrank` core modules (commit `f8b92ba730`) without importing `stabrank`; `log3_choose_ge` is a `private theorem` (axioms verified transitively via callers) using the elementary `1/(n+1)` max-term binomial lower bound rather than Robbins' `1/√(2n)`; for `γ_mixed(u)`, Lean proves `liminf ≥ (3 γ_∞ + u ρ_sing)/(3 + u)`, the Chernoff tail bound, and existence + strictness of a saddle `z > 1`, while uniqueness of `z*` and the `lim =` equality are proved in Section 5.3 of the PDF. |
| **Tier 1B** (conditional pure-kernel Lean 4.29.1 + external 58-bit CRT) | **Rung 2** (`γ_N ≤ γ_N^prod < 0.401370`, `V_2` 1,327 digits, SHA-256 `6b1f87767de10f8f`) and **Rung 3** (`γ_N ≤ γ_N^prod < 0.401266`, `V_3` 2,294 digits, SHA-256 `47ba31191ba4c488`). | Graph simplicity, `num^7 < 10,552 · den^7`, exact integer `(I2)` inequalities, rational exponent witnesses, and final `limsup` bounds are unconditional in pure-kernel Lean 4.29.1 (`gammaNorrellProd_rung2_lt`, `gammaNorrellProd_rung3_lt`), parameterized on the single trace equality `den^{d_0} Z_{A_k}(num/den) = V_k`. Trace integers `V_1, V_2, V_3` were computed externally via clean-room 58-bit C `unsigned __int128` multi-prime CRT (`verify_crt_indep.c`, `clang -O3 -pthread`, overflow-free): 80 primes (`4,640` bits) for Rung 2 and 137 primes (`7,946` bits) for Rung 3, matching disjoint upstream 21-bit and 28-bit prime pools bit-for-bit, satisfying `3^{n_0} | V_k`, and passing two 57-bit out-of-basis all-7-sector Rung-3 spot checks (`use_frob7 = 0`: `p = 144115188075855823` with `ω`, `p = 144115188075854689` with `ω^2`). |
| **Tier 3** (outside Lean 4 — audited prose + external exact CPU) | **Theorem 1(b)** (deterministic poly-space streaming decomposition, quadratic-phase `#3-XCOL`, Clifford+`|N⟩` amplitudes) and **Proposition 3(c)(ii)** (complete 3D-orthant finite cutoffs and unique global lower-bound minima). | Audited proofs (Section 3, Section 5.4, Appendix A of the PDF); 80-digit `mpmath.iv` exterior boxes, tables, and crossovers (`verify_stage1_math.py`); clean-room executable hardening suite (`paper/fuzz_and_sieve.py` + `paper/sieve_mixed_helper.c`, `94.85 s` total): fuzzes Theorem 1(b) on small instances (`m ≤ 6`, `u ≤ 10`, `n ≤ 5`, including all 12 Lemma A.2 backward Clifford branches across 300 circuits and 60 deferred-measurement `|N_std⟩`/`|N_stab⟩` circuits), and independently exhausts all **`2,736,629` pure pairs** (`s = 0`, `1 ≤ t ≤ 2,338`, `0 ≤ h ≤ t`) in arbitrary-precision Python integers (`2.23 s`) plus all **`6,196,190` padded mixed pairs** (`[0, 10,009] × [1, 619]`, strictly containing the upstream `6,154,305`-pair box `[0, 10,006] × [1, 615]`) via zero-float directed-rounding 64-bit dyadic integer pruning backed by exact Python integer evaluation on all unpruned suspects (`3.98 s` vs. Rung 3; `69.30 s` vs. Round 1). Combined totals: `1,369` exceptions (`357` pure + `1,012` mixed) vs. `(334/89)^{m/3}`; `6,354` exceptions (`1,162` pure + `5,192` mixed, unique tie `(7, 0, 1)`) vs. `10,552^{m/21}`. Asymptotic complexity bounds in Theorem 1(b) are not machine-checked. |

*(Citation boundary: `Foss2026`, `doi:10.13140/rg.2.2.17297.47207`, remained uninspected behind ResearchGate's anti-bot gate, as disclosed in Section 1.1 of the PDF.)*

---

## Archive Layout

The Zenodo release comprises three deliverables (plus `SHA256SUMS` and `MD5SUMS` for release verification):

1. `norrell_r2_poisson_recursion.pdf` — standalone 30-page preprint PDF (built locally with Tectonic 0.17.0 / XeTeX backend; Appendix B lists full decimal expansions of the 25 Rung-1 primes, `N_1`, `V_1`, `V_2`, and `V_3`).
2. `norrell-r2-poisson-recursion-v1.0.0-latex-src.tar.gz` — deterministic LaTeX source archive (`norrell_r2_poisson_recursion.tex`, `references.bib`, `cert_integers.tex`, `make_figures.py`, `fig_exponent_ladder.pdf`, `fig_single_stage_dips.pdf`).
3. `norrell-r2-poisson-recursion-v1.0.0-code.tar.gz` — deterministic code, Lean 4 proofs, hardening scripts, and audit receipts archive (extracts to `norrell-r2-poisson-recursion-v1.0.0-code/`):

```text
norrell-r2-poisson-recursion-v1.0.0-code/
  README.md                        This file
  LICENSE                          Dual license (MIT for code / CC-BY-4.0 for text & figures)
  CITATION.cff                     Citation File Format 1.2.0 metadata
  lean_proofs/
    lean-toolchain                 leanprover/lean4:v4.29.1 (7dc000621e00)
    lakefile.toml                  Lake package pinning mathlib v4.29.1 (4998a9778f02)
    lake-manifest.json             Exact dependency lockfile (0676ea1ce4fe)
    NorrellR2.lean                 Root import, 5 lines (acddeb62d19e)
    NorrellR2/
      Core.lean                    1,236 lines, 115 exported / 72 user thms (60e665176647)
      SeededRecursion.lean         1,151 lines,  43 exported / 40 user thms (42802c1548e2)
      DFTBridge.lean               1,366 lines, 112 exported / 72 user thms (bac86ea9c863)
      Rung1Cert.lean                 722 lines,  63 exported / 50 user thms (ab7d287c78ae)
      SingleStageConverse.lean     2,668 lines,  62 exported / 69 user thms (7c5bbc81d1d3)
  lean_stage2_receipt.txt          Verbatim Stage 2 build & 395-theorem axiom log (c1dbf649a40e)
  verify_crt_indep.c               Clean-room 58-bit __int128 CRT helper (50b440ca8e28)
  verify_stage1_math.py            80-digit mpmath.iv constants, boxes & crossovers (473855372cd4)
  paper/
    fuzz_and_sieve.py              Thm. 1(b) fuzzer & Prop. 3(c)(ii) exact sieve (03b3175c0101)
    sieve_mixed_helper.c           Zero-float 64-bit dyadic C sieve helper (16302eeb010f)
    verify_prose_bridges.py        Automated \leantag / \shatag / receipt checker (a3c9a54355a5)
    PROSE-BRIDGE-AUDIT.md          76/76 declaration & 20-symbol bridge audit (b85b820a00ff)
    HOSTILE-REFEREE-REPORT.md      Cold adversarial review & 15-item ledger (87dc5cf6f48e)
    STAGE3B-HARDENING-REPORT.md    Stage 3B verification summary (9b3b4fcc6a9f)
```

*(On `main`, `docs/norrell_r2_poisson_recursion_brief.pdf` adds a 2-page reader-facing overview PDF not inside the frozen `v1.0.0` Zenodo tarballs.)*

*(Note: `lean_stage2_receipt.txt` and `paper/STAGE3B-HARDENING-REPORT.md` are archived byte-for-byte unmodified so their pinned SHA-256 digests match the paper and verification chain; they therefore retain the original workspace path strings emitted at run time and contain no credentials or tokens.)*

---

## Quick Reproduction

### 1. Verify release checksums
Download `SHA256SUMS` (and/or `MD5SUMS`) alongside the release files and run:
```bash
shasum -a 256 -c SHA256SUMS
# or on Linux:
sha256sum -c SHA256SUMS
md5sum -c MD5SUMS
```

### 2. Re-check the Lean 4.29.1 proofs (requires `elan` / `lake`)
```bash
tar -xzf norrell-r2-poisson-recursion-v1.0.0-code.tar.gz
cd norrell-r2-poisson-recursion-v1.0.0-code/lean_proofs
lake exe cache get
lake build
```
To inspect axioms of key headline theorems:
```bash
lake env lean --stdin <<'EOF'
import NorrellR2
#print axioms NorrellR2.gammaNorrell_rung1_lt
#print axioms NorrellR2.gammaNorrellProd_rung1_lt_m21
#print axioms NorrellR2.gammaNorrellProd_rung2_lt
#print axioms NorrellR2.gammaNorrellProd_rung3_lt
#print axioms NorrellR2.R_single_ge_LB
#print axioms NorrellR2.LB_eq_norrellProdBound
#print axioms NorrellR2.minExpLB_tendsto_gammaInf
#print axioms NorrellR2.gammaMixed_ge_superadditive
EOF
```

### 3. Run the clean-room Theorem 1(b) fuzzer and Proposition 3(c)(ii) exact sieve
Requires Python 3.9+ and `clang` (compiles `paper/sieve_mixed_helper.c` with `-O3 -Wall -Wextra` on the fly; ~95 s on Apple Silicon):
```bash
cd norrell-r2-poisson-recursion-v1.0.0-code
python3 paper/fuzz_and_sieve.py
```

### 4. Run the 80-digit `mpmath.iv` arithmetic check
Requires `mpmath` (and `lean` on `PATH` for the version stamp printed at the end):
```bash
cd norrell-r2-poisson-recursion-v1.0.0-code
python3 verify_stage1_math.py
```

### 5. Compile the clean-room 58-bit CRT modular transfer-matrix backend
```bash
cd norrell-r2-poisson-recursion-v1.0.0-code
cc -O3 -pthread -o verify_crt_indep verify_crt_indep.c
```
`verify_crt_indep` reads `s nI nSh L r num den use_frob7 n_primes`, followed by `nI` pairs `(a, b)`, `nSh` shifts, and `n_primes` triples `(p, omega3_mod_p, zeta_s_mod_p)` from `stdin`, and prints `den^{d_0} Z_A(num/den) mod p` (one integer per line).

### 6. Rebuild the LaTeX manuscript (optional)
```bash
tar -xzf norrell-r2-poisson-recursion-v1.0.0-latex-src.tar.gz
cd norrell-r2-poisson-recursion-v1.0.0-latex-src
tectonic norrell_r2_poisson_recursion.tex
# Alternative (structurally supported via \ifPDFTeX guards; not locally tested on this host):
# pdflatex norrell_r2_poisson_recursion.tex && bibtex norrell_r2_poisson_recursion && pdflatex norrell_r2_poisson_recursion.tex && pdflatex norrell_r2_poisson_recursion.tex
```
To re-run `make_figures.py`, copy the unpacked LaTeX directory's files into `norrell-r2-poisson-recursion-v1.0.0-code/paper/` so `../lean_proofs/NorrellR2/Rung1Cert.lean` is resolved (requires `matplotlib`, `mpmath`, `numpy`). `paper/verify_prose_bridges.py` uses the same merged `paper/` layout; its final section (offline definition comparison against Round 1) additionally reads `../../phase2_audit/stabrank/lean_proofs/LeanProofs/NorrellProductFamily.lean` (SHA-256 `9847007bd1a84a69...`, archived in `doi:10.5281/zenodo.24994447`).

---

## Read-Only Internal Baseline Errata

Two minor typos remain inside frozen, read-only Stage-1 working documents that are **not** included in the release tarballs (and were left unmodified to preserve the pre-flight SHA-256 audit chain). Both are already fixed in the published manuscript `norrell_r2_poisson_recursion.tex` (`df2171aa187d`) and `norrell_r2_poisson_recursion.pdf` (`3c8d7d3fa3b4`):

1. **`UNIFIED-SPEC.md:22`** (read-only SHA-256 `013e3a24d3a1`): prints `|N_P⟩ = -X_3 |N_stab⟩`. The true relation (with `X_3 |j⟩ = |j + 1 mod 3⟩`) is `|N_P⟩ = -X_3^2 |N_stab⟩`. Fixed in Table 2 of the manuscript and checked numerically/symbolically in `paper/fuzz_and_sieve.py`.
2. **`STAGE1-PRIORITY-AND-PROOF-AUDIT.md:192`** (read-only SHA-256 `7e7f44581585`): pairs 1-based layer indexing `T_1 ... T_r` with the recurrence `M_{ℓ+1} = M_ℓ T_ℓ` (`ℓ = 1, ..., r − 2`). The right-hand factor should read `T_{ℓ+1}` (i.e., `M_{ℓ+1} = M_ℓ T_{ℓ+1}`). Fixed in the manuscript.
