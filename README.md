# AI-Assisted Lean 4 Proofs of Two Guillera–Zudilin Supercongruences

This repository provides **completely unconditional (zero-external-hypothesis) Lean 4 formal proofs** of two $p$-adic Ramanujan-type supercongruences proved by Jesús Guillera and Wadim Zudilin (2012, *'Divergent' Ramanujan supercongruences*, `arXiv:1004.4337`):

- **Eq. (10) ($\bmod\, p^3$, for all odd primes $p > 2$):**
$$\sum_{n=0}^{(p-1)/2} \frac{\binom{2n}{n}^3 (3n+1)}{2^{4n}} \equiv p \pmod{p^3}$$

- **Eq. (11) ($\bmod\, p^5$, for all primes $p > 3$):**
$$\sum_{n=0}^{(p-1)/2} (-1)^n \frac{\binom{2n}{n}^5 (10n^2+6n+1)}{2^{8n}} \equiv p^2 \pmod{p^5}$$

Both theorems match Guillera and Zudilin (2012, `arXiv:1004.4337`) Eqs. (10) and (11) verbatim. It is packaged minimally for independent inspection and Palomar Registry submission (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, axiom audit, and single-command verification).

---

## Target Theorems (Zero External Hypotheses)

In [`Challenge.lean`](./Challenge.lean) and proved in [`Solution.lean`](./Solution.lean) (via [`GuilleraSupercong/GuilleraSupercongUnconditional.lean`](./GuilleraSupercong/GuilleraSupercongUnconditional.lean)):

```lean
theorem guillera_zudilin_supercongruence_10 (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((Nat.centralBinom n : ZMod (p ^ 3)) ^ 3 * (3 * (n : ZMod (p ^ 3)) + 1) *
        ((2 : ZMod (p ^ 3)) ^ (4 * n))⁻¹) = (p : ZMod (p ^ 3))

theorem guillera_zudilin_supercongruence_11 (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    ∑ n ∈ Finset.range ((p + 1) / 2),
      ((-1 : ZMod (p ^ 5)) ^ n * (Nat.centralBinom n : ZMod (p ^ 5)) ^ 5 *
        (10 * (n : ZMod (p ^ 5)) ^ 2 + 6 * (n : ZMod (p ^ 5)) + 1) *
        ((2 : ZMod (p ^ 5)) ^ (8 * n))⁻¹) = (p : ZMod (p ^ 5)) ^ 2
```

Both `guillera_zudilin_supercongruence_10` ($\bmod\, p^3$ for all odd primes $p \neq 2$) and `guillera_zudilin_supercongruence_11` ($\bmod\, p^5$ for all primes $p > 3$) match Guillera–Zudilin (2012, `arXiv:1004.4337`) Eqs. (10) and (11) verbatim, assuming no external axioms beyond Lean's standard core.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone:

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) checks:
1. Module headers and file size limits (`scripts/check-lean-sources.py`).
2. Zero `sorry`, `admit`, custom `axiom`, or `native_decide` across `GuilleraSupercong/`, `GuilleraSupercongProof.lean`, and `Solution.lean`.
3. Clean compilation of `GuilleraSupercongProof` and `Solution`.
4. Kernel axiom inspection via [`GuilleraSupercong/AxiomAudit.lean`](./GuilleraSupercong/AxiomAudit.lean), confirming both main theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Palomar Comparator check

Requires `bwrap` (bubblewrap); can be run from a clean checkout or an existing workspace:

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

---

## Repository Map

| Path | Lines | Declarations | Role |
|---|---:|---:|---|
| `GuilleraSupercong/FiniteDilog.lean` | 1,479 | 67 | Polynomial dilogarithm identities in `(ZMod p)[X]`, golden-ratio ring `(ZMod p)[α]/(α²-α-1)`, finite dilog vanishing mod `p` |
| `GuilleraSupercong/GuilleraSupercongUnconditional.lean` | 1,531 | 40 | Finite WZ proofs in `ZMod (p^r)`, Staver's identity, both supercongruences (Eq. 10 mod `p^3`, Eq. 11 mod `p^5`) |
| `GuilleraSupercong/AxiomAudit.lean` | 14 | 3 `#print axioms` | Kernel dependency audit for main theorems |
| `GuilleraSupercongProof.lean` | 4 | — | Root Lake library target |
| `Challenge.lean` | 33 | 2 | Palomar Comparator statement surface (deliberate `sorry`) |
| `Solution.lean` | 30 | 2 | Palomar Comparator proved solution declarations |
| `scripts/verify_lean.sh` | 44 | — | Single-command build and axiom gate |
| `scripts/verify-comparator.sh` | 40 | — | Palomar Comparator verification (Lean, nanoda, con-ron kernels) |

---

## AI-Assisted Provenance & Black-Box Workflow

- **Mathematical Lineage & Scope Fidelity:** Both target supercongruences and their WZ proof method were given by Jesús Guillera and Wadim Zudilin (2012; *'Divergent' Ramanujan supercongruences*, `arXiv:1004.4337`). Eq. (10) ($\bmod\, p^3$, all odd primes $p > 2$) matches Eq. (10) of `arXiv:1004.4337` verbatim (proved via finite WZ telescoping + Staver's identity for $p > 3$ and explicit ring reduction for $p = 3$). Eq. (11) ($\bmod\, p^5$, all primes $p > 3$) likewise matches Eq. (11) of `arXiv:1004.4337` verbatim. Two background references support the modular remainder steps used to avoid $p$-adic $\Gamma_p$ machinery: Sandro Mattarei and Roberto Tauraso (2013; *Congruences for central binomial sums and finite polylogarithms*, *J. Number Theory* 133, 131–157, `arXiv:1012.1308`) for the finite dilogarithm method in `(ZMod p)[X]` and $(\mathbb{Z}/p\mathbb{Z})[\alpha]/(\alpha^2 - \alpha - 1)$ (`FiniteDilog.lean`), and Tor B. Staver (1947; *Om summasjon av potenser av binomialkoeffisientene*, *Norsk Mat. Tidsskr.* 29, 97–103) for Staver's binomial identity (`staver_identity`).
- **AI-Assisted Disclosure:** Constructed using **Google Antigravity Orchestrator with Gemini 4 Neon Medium** (subscription-based usage), with Python/SymPy used solely as an untrusted cross-check of polynomial and binomial identities prior to Lean kernel compilation, and **GitHub Copilot Fusion (free tier)** additionally used for an independent pre-submission review of repository structure, statement fidelity, and Palomar metadata. The human author is not a specialist in $p$-adic supercongruences, Wilf–Zeilberger certificates, or combinatorial binomial identities and follows a kernel-checked black-box approach—inspecting the Challenge statements, the axiom audit, and automated build/comparator gates—while the internal Lean proofs and technical exposition in the accompanying paper were drafted by AI from the verified Lean artifact.
- **Paper:** [`paper/GuilleraSupercong.pdf`](./paper/GuilleraSupercong.pdf)

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
