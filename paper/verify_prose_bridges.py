#!/usr/bin/env python3
"""
Automated prose-to-Lean 4 signature & axiom bridge verifier (Stage 3B).

Reads strictly read-only:
  - audit_norrell_r2/paper/norrell_r2_poisson_recursion.tex
  - audit_norrell_r2/lean_proofs/NorrellR2.lean
  - audit_norrell_r2/lean_proofs/NorrellR2/{Core,SeededRecursion,DFTBridge,Rung1Cert,SingleStageConverse}.lean
  - audit_norrell_r2/lean_stage2_receipt.txt
  - audit_norrell_r2/lean_proofs/{lean-toolchain,lakefile.toml,lake-manifest.json}
  - phase2_audit/stabrank/lean_proofs/LeanProofs/NorrellProductFamily.lean

Checks:
  1. File SHA-256 prefixes and exact line counts cited in prose and Table 7.
  2. Exported theorem counts vs user-declared theorem/lemma counts per module.
  3. Every single Lean declaration referenced via \\leantag{...} (expanding brace
     shorthands like rung1_block{0,1,2,3}_trace and rung{1,2,3}Spec_simple) exists
     in the cited NorrellR2 module, prints its file:line and full declaration header
     (signature up to `:=` / `where`), and verifies its axiom footprint from
     lean_stage2_receipt.txt is a subset of {propext, Classical.choice, Quot.sound}.
  4. Zero non-comment occurrences of sorry, admit, axiom, native_decide in NorrellR2.
  5. Standalone definition comparison between NorrellR2/Core.lean and read-only
     phase2_audit/stabrank/lean_proofs/LeanProofs/NorrellProductFamily.lean for
     omega3, IsProdStab3, IsStabP, stabRankP, prodStabRank, norA, norB, norP,
     norrellAmp1, norrellProdBound, digitsP, affinePtP.
"""
from __future__ import annotations

import hashlib
import pathlib
import re
import sys

PAPER_DIR = pathlib.Path(__file__).resolve().parent
R2_DIR = PAPER_DIR.parent
MISSION_DIR = R2_DIR.parent
LEAN_DIR = R2_DIR / "lean_proofs"
MOD_DIR = LEAN_DIR / "NorrellR2"
TEX_PATH = PAPER_DIR / "norrell_r2_poisson_recursion.tex"
RECEIPT_PATH = R2_DIR / "lean_stage2_receipt.txt"
R1_LEAN_PATH = MISSION_DIR / "phase2_audit" / "stabrank" / "lean_proofs" / "LeanProofs" / "NorrellProductFamily.lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def extract_leantags_with_braces(tex: str) -> list[str]:
    """Extract all \\leantag{...} balancing nested braces properly."""
    res: list[str] = []
    idx = 0
    needle = r"\leantag{"
    while True:
        pos = tex.find(needle, idx)
        if pos == -1:
            break
        i = pos + len(needle)
        depth = 1
        while i < len(tex) and depth > 0:
            if tex[i] == "{" and tex[i - 1] != "\\":
                depth += 1
            elif tex[i] == "}" and tex[i - 1] != "\\":
                depth -= 1
            i += 1
        raw = tex[pos + len(needle) : i - 1]
        if "#1" not in raw:
            res.append(raw.replace(r"\_", "_").replace(r"\{", "{").replace(r"\}", "}"))
        idx = i
    return res


def expand_braces(tag: str) -> list[str]:
    m = re.search(r"\{([^}]+)\}", tag)
    if not m:
        return [tag]
    pre, mid, post = tag[: m.start()], m.group(1), tag[m.end() :]
    return [pre + part.strip() + post for part in mid.split(",")]


def find_decl_signature(src: str, full_name: str) -> tuple[int, str, str] | None:
    """Locate declaration (theorem/lemma/def/abbrev/structure/inductive) tracking Lean namespaces."""
    lines = src.splitlines()
    ns_stack: list[tuple[str, int]] = []  # (ns_part, group_len)
    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?(?:noncomputable\s+)?"
        r"(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z0-9_'.]+)"
    )
    in_block = 0
    for lineno, line in enumerate(lines, 1):
        # Track block comments coarsely
        s = line
        if in_block > 0:
            in_block += s.count("/-") - s.count("-/")
            if in_block < 0:
                in_block = 0
            continue
        code = s.split("--", 1)[0]
        if "/-" in code and "-/" not in code:
            in_block += code.count("/-") - code.count("-/")
            continue
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", code)
        if m_ns:
            parts = m_ns.group(1).split(".")
            ns_stack.append((m_ns.group(1), len(parts)))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", code)
        if m_end and ns_stack and ns_stack[-1][0] == m_end.group(1):
            ns_stack.pop()
            continue
        m_d = decl_re.match(code)
        if m_d:
            vis = m_d.group(1) or "public"
            kind = m_d.group(2)
            name = m_d.group(3)
            cur_ns = ".".join(p for p, _ in ns_stack)
            qualified = f"{cur_ns}.{name}" if cur_ns else name
            short_qual = qualified
            if short_qual.startswith("NorrellR2."):
                short_qual = short_qual[len("NorrellR2.") :]
            if name == full_name or short_qual == full_name or qualified == full_name:
                # Capture signature lines up to ` :=` (at top level) or ` where`
                sig_lines = []
                for j in range(lineno - 1, min(len(lines), lineno + 28)):
                    ln = lines[j].rstrip()
                    sig_lines.append(ln)
                    stripped_c = ln.split("--", 1)[0]
                    if re.search(r":=\s*(?:by\b|$|fun\b|⟨|\[|\{|match\b|show\b|let\b|have\b|Nat\.|Finset\.|Real\.|Matrix\.|rfl\b|norm_num\b|simpa\b|exact\b|congr\b|∑|∏)", stripped_c):
                        break
                    if kind in ("structure", "inductive") and stripped_c.rstrip().endswith("where"):
                        break
                    if j > lineno - 1 and stripped_c.strip().startswith(":= "):
                        break
                return (lineno, f"{vis} {kind} {qualified}", "\n".join(sig_lines))
    return None


def parse_receipt_axioms(receipt: str) -> tuple[dict[str, set[str]], dict[str, int], int]:
    axioms: dict[str, set[str]] = {}
    mod_counts: dict[str, int] = {}
    in_full = False
    for line in receipt.splitlines():
        if line.startswith("=== FULL #print axioms"):
            in_full = True
            continue
        if in_full:
            mm = re.match(r"^-- Module NorrellR2\.([A-Za-z0-9_]+) \((\d+) exported theorems\) --$", line)
            if mm:
                mod_counts[mm.group(1)] = int(mm.group(2))
        ma = re.match(r"^'([^']+)' depends on axioms: (.+)$", line)
        if ma:
            nm, rest = ma.group(1), ma.group(2).strip()
            if rest == "no axioms":
                axioms[nm] = set()
            else:
                m_br = re.match(r"^\[([^\]]*)\]$", rest)
                assert m_br, f"Unexpected axiom format: {line}"
                axioms[nm] = {x.strip() for x in m_br.group(1).split(",") if x.strip()}
    mt = re.search(r"TOTAL EXPORTED THEOREMS:\s*(\d+)", receipt)
    total = int(mt.group(1)) if mt else -1
    return axioms, mod_counts, total


def extract_def_block(src: str, name: str, max_lines: int = 25) -> str:
    lines = src.splitlines()
    pat = re.compile(rf"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+{re.escape(name)}\b")
    for i, ln in enumerate(lines):
        if pat.match(ln):
            blk = [f"L{i+1}: {ln}"]
            for j in range(i + 1, min(len(lines), i + max_lines)):
                nxt = lines[j]
                if nxt.strip() == "" and len(blk) >= 2:
                    break
                if re.match(r"^(?:/--|theorem |lemma |def |abbrev |noncomputable |private |protected |structure |inductive |section |namespace |end |#)", nxt):
                    break
                blk.append(f"L{j+1}: {nxt}")
            return "\n".join(blk)
    return f"<NOT FOUND: {name}>"


def main() -> int:
    tex = TEX_PATH.read_text(encoding="utf-8")
    receipt = RECEIPT_PATH.read_text(encoding="utf-8")
    r1_src = R1_LEAN_PATH.read_text(encoding="utf-8")

    # 1. File hashes and line counts
    print("=== 1. LEAN PROJECT HASHES, LINE COUNTS & COMMENT-STRIPPED GREP ===")
    file_checks = [
        ("lean_proofs/lean-toolchain", "7dc000621e00", 1),
        ("lean_proofs/lakefile.toml", "4998a9778f02", 17),
        ("lean_proofs/lake-manifest.json", "0676ea1ce4fe", 95),
        ("lean_proofs/NorrellR2.lean", "acddeb62d19e", 5),
        ("lean_proofs/NorrellR2/Core.lean", "60e665176647", 1236),
        ("lean_proofs/NorrellR2/SeededRecursion.lean", "42802c1548e2", 1151),
        ("lean_proofs/NorrellR2/DFTBridge.lean", "bac86ea9c863", 1366),
        ("lean_proofs/NorrellR2/Rung1Cert.lean", "ab7d287c78ae", 722),
        ("lean_proofs/NorrellR2/SingleStageConverse.lean", "7c5bbc81d1d3", 2668),
    ]
    mod_srcs: dict[str, str] = {}
    for rel, exp_sha, exp_lines in file_checks:
        p = R2_DIR / rel
        data = p.read_bytes()
        sha = hashlib.sha256(data).hexdigest()
        txt = data.decode("utf-8")
        nlines = len(txt.splitlines())
        assert sha.startswith(exp_sha), f"SHA mismatch {rel}: {sha}"
        assert nlines == exp_lines, f"Line mismatch {rel}: {nlines} != {exp_lines}"
        if rel.startswith("lean_proofs/NorrellR2/") and rel.endswith(".lean"):
            mod_name = p.stem
            mod_srcs[mod_name] = txt
            stripped = strip_lean_comments(txt)
            hits = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", stripped)
            assert not hits, f"Forbidden token in {rel}: {hits}"
        print(f"  [OK] {sha[:12]}  {nlines:4d} lines  {rel}")

    r1_sha = hashlib.sha256(r1_src.encode("utf-8")).hexdigest()
    assert r1_sha.startswith("9847007bd1a84a69"), r1_sha
    print(f"  [OK] {r1_sha[:12]}  {len(r1_src.splitlines()):4d} lines  phase2_audit/.../NorrellProductFamily.lean")

    # 2. Exported theorem counts vs user-declared theorem/lemma counts
    print("\n=== 2. THEOREM COUNTS (EXPORTED ENV VS USER-DECLARED) ===")
    axioms_map, mod_counts, total_exp = parse_receipt_axioms(receipt)
    exp_paper_counts = {"Core": 115, "SeededRecursion": 43, "DFTBridge": 112, "Rung1Cert": 63, "SingleStageConverse": 62}
    assert mod_counts == exp_paper_counts, (mod_counts, exp_paper_counts)
    assert sum(mod_counts.values()) == total_exp == 395
    # Verify zero disallowed axioms across ALL 395 declarations in receipt
    bad_ax = {k: v - ALLOWED_AXIOMS for k, v in axioms_map.items() if not v.issubset(ALLOWED_AXIOMS)}
    assert not bad_ax, f"Disallowed axioms: {bad_ax}"

    # Categorize auto-generated theorem suffixes in receipt
    auto_suffixes = (".eq_1", ".eq_2", ".eq_3", ".eq_4", ".eq_5", ".eq_def", ".congr_simp", ".sizeOf_spec", ".inj", ".injEq", ".noConfusion", ".noConfusionType")
    total_user = 0
    total_pub_user = 0
    for mod in ("Core", "SeededRecursion", "DFTBridge", "Rung1Cert", "SingleStageConverse"):
        src = mod_srcs[mod]
        stripped = strip_lean_comments(src)
        all_tl = re.findall(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", stripped, re.M)
        pub_tl = re.findall(r"^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", stripped, re.M)
        total_user += len(all_tl)
        total_pub_user += len(pub_tl)
        print(f"  {mod:20s}: receipt_exported={mod_counts[mod]:3d} | user_total={len(all_tl):3d} (non-private={len(pub_tl):3d})")
    auto_cnt = sum(1 for k in axioms_map if any(k.endswith(sf) for sf in auto_suffixes) or re.search(r"\.eq_\d+$", k) or ".match_" in k)
    print(f"  TOTAL: receipt_exported={total_exp}, unique_printed={len(axioms_map)}, auto_gen_like={auto_cnt}, user_total={total_user} (non-private={total_pub_user})")

    # 3. Every \leantag declaration in the paper
    print("\n=== 3. EVERY \\leantag DECLARATION CITED IN PAPER ===")
    non_decls = {
        "Core", "Core.lean", "DFTBridge", "DFTBridge.lean", "Rung1Cert", "Rung1Cert.lean",
        "SeededRecursion", "SeededRecursion.lean", "SingleStageConverse", "SingleStageConverse.lean",
        "NorrellR2", "NorrellR2.Core", "NorrellR2.DFTBridge", "NorrellR2.Rung1Cert", "NorrellR2.lean",
        "NorrellProductFamily.lean", "Lean.ofReduceBool", "Lean.trustCompiler",
        "lake-manifest.json", "lakefile.toml", "lean-toolchain", "lean_stage2_receipt.txt",
        "verify_crt_indep.c", "verify_stage1_math.py",
    }
    raw_tags = extract_leantags_with_braces(tex)
    decl_names: list[str] = []
    seen = set()
    for rt in raw_tags:
        for ex in expand_braces(rt):
            if ex in non_decls or ex in seen:
                continue
            seen.add(ex)
            decl_names.append(ex)

    missing = []
    for dn in decl_names:
        found = None
        for mod in ("Core", "SeededRecursion", "DFTBridge", "Rung1Cert", "SingleStageConverse"):
            hit = find_decl_signature(mod_srcs[mod], dn)
            if hit is not None:
                found = (mod, *hit)
                break
        if found is None:
            missing.append(dn)
            print(f"  [MISSING] {dn}")
        else:
            mod, lineno, hdr, sig = found
            qname = hdr.split()[-1]
            kind = hdr.split()[1]
            ax = axioms_map.get(qname)
            ax_str = "def/struct (not in thm list)" if kind not in ("theorem", "lemma") and ax is None else (
                "MISSING_FROM_RECEIPT" if ax is None else ("[]" if not ax else "[" + ", ".join(sorted(ax)) + "]")
            )
            print(f"  [OK] {dn:36s} -> {mod}.lean:{lineno:<4d} | {hdr} | axioms={ax_str}")
    assert not missing, f"Missing declarations: {missing}"
    print(f"  Verified {len(decl_names)}/ {len(decl_names)} cited Lean declarations exist!")

    # Also check \texttt{gammaMixed} etc. cited inline in prose/Table 6
    print("\n=== 4. EXTRA KEY SIGNATURES FOR MANUAL BRIDGE REVIEW ===")
    for mod, dn in [
        ("Core", "stabRankP"),
        ("Core", "prodStabRank"),
        ("Core", "stabRankP_le_prodStabRank"),
        ("Core", "dictVec_not_proportional"),
        ("Core", "matrix_poisson_tensor"),
        ("SeededRecursion", "seed_implied_hypotheses"),
        ("SeededRecursion", "prodStabRank_triple_lt_of_seed"),
        ("SeededRecursion", "prodStabRank_all_m_rpow_of_seed"),
        ("SeededRecursion", "gammaNorrellProd_le_of_seed"),
        ("SeededRecursion", "gammaNorrell_le_gammaNorrellProd"),
        ("DFTBridge", "CylSpec.cylMatrix_simple"),
        ("DFTBridge", "scaledZNat_cyl_eq_of_ring_mod"),
        ("Rung1Cert", "rung1_scaledZ_eq"),
        ("Rung1Cert", "gammaNorrellProd_rung1_lt"),
        ("Rung1Cert", "gammaNorrell_rung1_lt"),
        ("Rung1Cert", "gammaNorrellProd_rung2_lt"),
        ("Rung1Cert", "gammaNorrellProd_rung3_lt"),
        ("SingleStageConverse", "cH_mod_three_eq"),
        ("SingleStageConverse", "exists_sharp_2core_ge_two"),
        ("SingleStageConverse", "R_single_ge_sharp"),
        ("SingleStageConverse", "R_single_ge_LB"),
        ("SingleStageConverse", "R_single_factored_ge_LB"),
        ("SingleStageConverse", "LB_eq_norrellProdBound"),
        ("SingleStageConverse", "rank_deficient_poisson_collapse"),
        ("SingleStageConverse", "pi_localization_sharp"),
        ("SingleStageConverse", "uniform_log3_LB_ge"),
        ("SingleStageConverse", "minExpLB_tendsto_gammaInf"),
        ("SingleStageConverse", "gammaMixed"),
        ("SingleStageConverse", "gammaMixed_ge_superadditive"),
        ("SingleStageConverse", "exists_mixed_saddle_strict"),
    ]:
        hit = find_decl_signature(mod_srcs[mod], dn)
        assert hit is not None, (mod, dn)
        lineno, hdr, sig = hit
        print(f"\n--- {mod}.lean:{lineno} ({hdr}) ---")
        print(sig)

    # 5. Standalone definition comparison: Core.lean vs NorrellProductFamily.lean
    print("\n=== 5. \\shatag AND \\label/\\ref/\\cite AUDIT ON TEX ===")
    local_shas = {
        "7e7f44581585": R2_DIR / "STAGE1-PRIORITY-AND-PROOF-AUDIT.md",
        "013e3a24d3a1": R2_DIR / "UNIFIED-SPEC.md",
        "50b440ca8e28": R2_DIR / "verify_crt_indep.c",
        "473855372cd4": R2_DIR / "verify_stage1_math.py",
        "c1dbf649a40e": R2_DIR / "lean_stage2_receipt.txt",
        "7dc000621e00": LEAN_DIR / "lean-toolchain",
        "4998a9778f02": LEAN_DIR / "lakefile.toml",
        "0676ea1ce4fe": LEAN_DIR / "lake-manifest.json",
        "acddeb62d19e": LEAN_DIR / "NorrellR2.lean",
        "60e665176647": MOD_DIR / "Core.lean",
        "42802c1548e2": MOD_DIR / "SeededRecursion.lean",
        "bac86ea9c863": MOD_DIR / "DFTBridge.lean",
        "ab7d287c78ae": MOD_DIR / "Rung1Cert.lean",
        "7c5bbc81d1d3": MOD_DIR / "SingleStageConverse.lean",
        "9847007bd1a8": R1_LEAN_PATH,
    }
    ext_known_shas = {
        "fc0a9ed8bf",        # dvgyl/subsat commit
        "f8b92ba730",        # unitaryfoundation/stabrank commit
        "f72c35b3f637",      # Lean 4.29.1 release commit
        "9b9a201203f5640e",  # V1 ASCII decimal SHA-256
        "6b1f87767de10f8f",  # V2 ASCII decimal SHA-256
        "47ba31191ba4c488",  # V3 ASCII decimal SHA-256
        "9847007bd1a84a69",  # NorrellProductFamily.lean 16-char prefix
    }
    actual_full = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in set(local_shas.values())}
    # Also add V1, V2, V3, N1 full ASCII hashes from Rung1Cert.lean
    rc_txt = mod_srcs["Rung1Cert"]
    val_shas = {}
    for vn in ("rung1Mod", "rung1V", "rung2V", "rung3V"):
        mv = re.search(rf"def {vn} : ℕ :=\s*([0-9]+)", rc_txt)
        assert mv
        val_shas[vn] = hashlib.sha256(mv.group(1).encode("ascii")).hexdigest()
    bad_shas = []
    for lineno, line in enumerate(tex.splitlines(), 1):
        for st in re.findall(r"\\shatag\{([^}]+)\}", line):
            if "#1" in st:
                continue
            clean = st.replace("...", "").replace(r"\ldots", "").strip()
            matched = (
                any(h.startswith(clean) for h in actual_full.values())
                or any(h.startswith(clean) for h in val_shas.values())
                or clean in ext_known_shas
            )
            if not matched:
                bad_shas.append((lineno, st))
                print(f"  [SHA MISMATCH] tex line {lineno}: \\shatag{{{st}}}")
    if not bad_shas:
        print("  [OK] Every \\shatag{...} in norrell_r2_poisson_recursion.tex matched disk / Rung1Cert / pinned external commit.")

    # Check \label vs \ref/\eqref/\Cref/\cref and \cite vs references.bib
    labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    refs = []
    for m in re.finditer(r"\\(?:Cref|cref|eqref|ref)\{([^}]+)\}", tex):
        for r in m.group(1).split(","):
            refs.append(r.strip())
    undef_refs = sorted(set(refs) - labels)
    assert not undef_refs, f"Undefined refs: {undef_refs}"
    bib_keys = set(re.findall(r"@\w+\{([^,]+),", (PAPER_DIR / "references.bib").read_text(encoding="utf-8")))
    cites = []
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for c in m.group(1).split(","):
            cites.append(c.strip())
    undef_cites = sorted(set(cites) - bib_keys)
    unused_bib = sorted(bib_keys - set(cites))
    assert not undef_cites, f"Undefined cites: {undef_cites}"
    print(f"  [OK] {len(labels)} labels, {len(set(refs))} unique refs (0 undefined); {len(set(cites))}/{len(bib_keys)} bib keys cited (unused: {unused_bib}).")

    print("\n=== 6. STANDALONE DEF DIFF: NorrellR2/Core.lean vs NorrellProductFamily.lean ===")
    core_src = mod_srcs["Core"]
    for nm in ("omega3", "digitsP", "affinePtP", "IsStabP", "stabRankP", "IsProdStab3", "prodStabRank", "norA", "norB", "norP", "norrellAmp1", "norrellProdBound"):
        print(f"\n*** {nm} ***")
        print("[Core.lean]")
        print(extract_def_block(core_src, nm))
        print("[NorrellProductFamily.lean]")
        print(extract_def_block(r1_src, nm))

    return 0


if __name__ == "__main__":
    sys.exit(main())
