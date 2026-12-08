# Formula Size of Block Compositions and the Positive-Weight Adversary Bound of the Inner Function

**For all non-constant f : {0,1}^k → {0,1} and g : {0,1}^m → {0,1}, the De Morgan formula size of the block composition satisfies L(f ◇ g) ≥ T′ / 2^{C√log₂(T′+1)} with T′ = L(f) · ADV_+(g)², where ADV_+ is the positive-weight adversary bound and C is an absolute constant; the same holds for hazard-free formula size.**

[![verify](https://github.com/ObuchiYuki/formula-composition-adversary/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/formula-composition-adversary/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24968885.svg)](https://doi.org/10.5281/zenodo.24968885)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24968885](https://doi.org/10.5281/zenodo.24968885) (all versions)  
**Status:** research note (not peer-reviewed). The proofs are on paper only ([PROOF.md](PROOF.md)); there is no Lean formalization. [verify.py](verify.py) checks small instances, not the theorems.

## Setting

- **Block composition.** For f : {0,1}^k → {0,1} and g : {0,1}^m → {0,1}, (f ◇ g)(x_1, …, x_k) = f(g(x_1), …, g(x_k)) on k disjoint blocks of m variables.
- **Formula size.** L(h) is the least number of literal leaves of a De Morgan formula (fan-in-2 ∧ and ∨ gates, literals x_i, x̄_i at the leaves) computing h. L_hf(h) is the same for hazard-free formulas: formulas that, evaluated in Kleene's three-valued logic, agree with the hazard-free extension of h on all of {0, u, 1}^n.
- **Positive-weight adversary bound.** ADV_+(g) = max_Γ ‖Γ‖ / max_{j∈[m]} ‖Γ ∘ D_j‖, over non-zero real symmetric entrywise non-negative matrices Γ on {0,1}^m with Γ(a, b) = 0 whenever g(a) = g(b); D_j(a, b) = 1 if a_j ≠ b_j and 0 otherwise. Always 1 ≤ ADV_+(g) ≤ m, and ADV_+(g)² ≤ L(g).

Composing formulas gives L(f ◇ g) ≤ L(f) · L(g). The Karchmer–Raz–Wigderson (KRW) conjecture, in its formula-size form, asks for a matching lower bound for all f and g.

## Results

| | Statement | Check |
| :--- | :--- | :--- |
| **Theorem K2** | There is an absolute constant C > 0 such that for all k, m ≥ 1 and all non-constant f, g: with S′ = L(f ◇ g) and T′ = L(f) · ADV_+(g)², T′ ≤ S′ · 2^{C√log₂(S′+1)}, and therefore L(f ◇ g) ≥ T′ / 2^{C√log₂(T′+1)}. | paper |
| **Theorem K1** | The same with L_hf: L_hf(f ◇ g) ≥ T / 2^{C√log₂(T+1)}, T = L_hf(f) · ADV_+(g)². | paper |
| Theorem A | Depth-dependent form: if a formula with s literal leaves and depth d computes f ◇ g and f is neither constant nor a literal, then L(f) ≤ d(d+1)s / (2λ²) for every positive adversary matrix Γ of g with max_j ‖Γ ∘ D_j‖ ≤ 1 and λ = ‖Γ‖ (and L_hf(f) ≤ d(d+1)s / (2λ²) for hazard-free formulas). | paper |
| Theorem A′ | Expectation form for arbitrary formulas under the random projection: E[s(G_π)] ≤ d(d+1)s / (2λ²) + √s / λ. | paper |

The proof gives C = 9. No attempt was made to reduce it, and nothing is claimed for parameters of practical size. The loss factor does not contain a separate factor depending on the number k of outer variables.

## The idea

The proof follows the shrinkage-under-projections scheme of Filmus, Meir and Tal [FMT23]. For each block, independently, a pair of inputs (X_i, Z_i) with g(X_i) ≠ g(Z_i) is drawn from the edge distribution ν(a, b) = Γ(a, b) v(a) v(b) / λ given by the Perron eigenvector v of a positive adversary matrix Γ; the block is then projected onto one new variable y_i (y_i = 0 gives X_i, y_i = 1 gives Z_i). Two estimates do the work:

1. **Gate charge.** On ({0,1}^m)^k, with W = Σ_i I ⊗ … ⊗ Γ ⊗ … ⊗ I and M_h(x, z) = W(x, z) · 1[h(x) ≠ h(z)], every subformula h with s_h leaves has ‖M_h‖² ≤ s_h, independently of k.
2. **Two-literal event.** The probability that the two children of a gate become literals of two different new variables is at most ⟨M_A w, M_B w⟩ / λ² with w = v^{⊗k}, so at most (s_A + s_B)/(2λ²). The sum over pairs of blocks is absorbed into the sum defining W; this is where the number of blocks drops out.

A deterministic rewriting then turns the projected formula into a formula for f (up to negating inputs) whose size is at most (d+1) times the number of two-literal events. Balancing (Bonet–Buss, carried out with three-valued identities so that it also preserves hazard-freeness) converts the depth-dependent bound into Theorems K1 and K2. For hazard-free formulas, the projection commutes with the hazard-free extension because the two endpoints of each pair already have different values of g.

## Relation to known results

- **Filmus–Meir–Tal [FMT23, Theorem 8.1]** has the same shape with the soft-adversary bound Adv_s(g)² in place of ADV_+(g)² and, as stated, an extra factor 1/O(k⁴) in our notation (1/O(k²) by a remark of the authors); the loss exponent of the type L^{1+O(1/√log L)} comes from balancing and is of the same type as here. Theorem K2 differs in these two points: Adv_s(g) ≤ ADV_+(g) always, and the inequality can be strict (for g = x_1 ∧ (x_2 ∨ x_3), Adv_s(g)² = 2 < 3 = ADV_+(g)²; for h_s = (x_1 ∧ … ∧ x_s) ∨ (y_1 ∨ … ∨ y_s), Adv_s(h_s)² = s + 1 < 2s = ADV_+(h_s)²), and there is no factor in k.
- **Inner XOR_m or Maj_m, standard formulas.** Stronger statements are known: L(f ◇ XOR_m) = Θ(L(f) · m²) [Tal14, Lemma 7.1], and a bound with polylogarithmic loss for Maj_m [GTT19, Theorem 3.1]. For XOR_m Theorem K2 adds nothing, and for Maj_m the known bound is asymptotically stronger.
- **Outer function measured by the adversary bound.** L(f ◇ g) ≥ ADV_+(f)² · ADV_+(g)² holds without loss ([LLS06], [HLŠ07]); Theorems K1 and K2 measure the outer function by L(f), L_hf(f) instead.
- **Hazard-free formulas.** London Arazi and Shpilka [LS25] conjecture size_F^u(f ⋄ g) ≈ size_F^u(f) · size_F^u(g) (Conjecture 1.29 of arXiv v3; 1.31 in the journal version). Theorem K1 has ADV_+(g)² ≤ min(L(g), m²) where the conjecture has size_F^u(g), so for general inner functions it is a different, weaker inequality and the conjecture does not follow. For inner functions with ADV_+(g)² close to size_F^u(g) (for example XOR_m, AND_m, h_s) it gives a lower bound of the shape of the conjecture with a loss factor 2^{O(√(log size_F^u(f) + log size_F^u(g)))}; whether such a loss is within the meaning of ≈ there is not addressed. For the inner function XOR_m see also the note [hazard-free-xor-composition](https://github.com/ObuchiYuki/hazard-free-xor-composition) (Section 8 of PROOF.md compares the bounds).
- **Literature search.** Within the range described in PROOF.md, Section 5.4 (FMT23 and its citing papers, the ECCC listings of 2021–2026, keyword searches on arXiv and outside arXiv), we did not find a statement of the form of Theorem K1 or K2. The search has gaps, listed there, and this does not establish priority. The extension proved here is not posed as a question in [FMT23] or in the citing papers we read.

## Scope and limits

- **Cubic barrier.** ADV_+(g) ≤ m, so combined with Andreev's argument the theorems cannot give formula lower bounds beyond cubic (the same limit as [FMT23, Remark 8.6]).
- **Not the KRW conjecture.** The inner function is measured by ADV_+(g)², not by L(g) or L_hf(g). The KRW conjecture for arbitrary inner functions, and its hazard-free form, do not follow.
- **Formulas only.** For circuits with unbounded fan-out, C(f ◇ g) ≤ C(f) + k·C(g), so a product lower bound is false; nothing here applies to circuits (DAGs).
- **Positive weights only.** The proof does not extend to the general (negative-weight) adversary bound or to maxPI.
- **Block projections only.** The absence of a factor in the number of new variables is specific to independent projections of disjoint blocks; for general q-hiding projections a factor is necessary ([FMT23, Remark 3.14]; a finite instance is in PROOF.md, Section 5.1).
- **Constant.** C = 9 is what the proof gives; what it means for concrete parameters has not been examined.

PROOF.md, Section 7, lists every limit.

## Verification

- The statements and proofs were developed with AI assistance (Claude by Anthropic).
- Theorems K1, K2, A and A′ were re-derived from scratch in independent adversarial checks by AI agents of the same model family and by a cross-family check (Gemini by Google). The written note was checked the same way, also in both families. No check found an error that breaks a statement; the corrections the checks asked for are included.
- This public write-up was assembled from the checked draft; its final wording has not had a separate check.
- There is no Lean formalization; the proofs are on paper only.
- No peer review; no human expert has reviewed the proofs.

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+), with exact arithmetic except for a few logarithmic inequalities tested in floating point with a margin. It checks small instances only:
- formula sizes of small functions by exhaustive search (all functions on ≤ 3 variables; 4 variables up to 8 leaves, up to 15 leaves with `--deep`);
- explicit positive adversary matrices with exact norm certificates (XOR_m, AND_m, Maj_m, h_2, h_3, x_1 ∧ (x_2 ∨ x_3), Exact1_3) and certificate-complexity upper bounds;
- the gate charge ‖M_h‖² ≤ s_h (exact positive-semidefiniteness tests) on random formulas;
- that projections along pairs with different values of g commute with the hazard-free extension, exhaustively for small k, m;
- Lemmas 4.5, 4.6 and Theorem A′ with exact expectations over the projection, for random small formulas and three inner functions;
- the loss-free inequality L(f) · ADV_+(g)² ≤ L(f ◇ g) for all 14 × 14 pairs with k = m = 2;
- the arithmetic in the proofs and remarks.

```sh
python3 verify.py          # a few seconds
python3 verify.py --deep   # about 1-2 minutes
```

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Formula Size of Block Compositions and the Positive-Weight Adversary Bound of the Inner Function.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24968885. https://github.com/ObuchiYuki/formula-composition-adversary

## References

The full list, with versions and theorem numbering, is at the end of [PROOF.md](PROOF.md).

- [FMT23] Y. Filmus, O. Meir, A. Tal. Shrinkage under random projections, and cubic formula lower bounds for AC0. Theory of Computing 19(7), 2023.
- [GTT19] A. Gál, A. Tal, A. Trejo Nuñez. Cubic formula size lower bounds based on compositions with majority. ITCS 2019.
- [HLŠ07] P. Høyer, T. Lee, R. Špalek. Negative weights make adversaries stronger. STOC 2007.
- [LLS06] S. Laplante, T. Lee, M. Szegedy. The quantum adversary method and classical formula size lower bounds. Computational Complexity 15(2), 2006.
- [LS25] L. London Arazi, A. Shpilka. On the complexity of hazard-free formulas. ACM Transactions on Computation Theory 18(2), 2026.
- [Tal14] A. Tal. Shrinkage of De Morgan formulae by spectral techniques. FOCS 2014; ECCC TR14-048.

## Acknowledgments

The argument was found, and its proofs, verifier and write-up were drafted and checked, with the help of AI assistants: Claude by Anthropic for drafting, proof search and checks, and Gemini by Google for the independent cross-family check.

## License

Code (`verify.py`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
