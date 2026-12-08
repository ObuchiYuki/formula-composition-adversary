# Statements and check levels

Provenance: the derivations were developed with AI assistance and checked by AI models of two different families. "Same-family" means checkers built on the same model family as the derivers; "cross-family" means a checker built on a different model family (Gemini by Google). No statement has been reviewed by a human expert or peer-reviewed. Nothing is formalized in Lean.

Notation as in [PROOF.md](PROOF.md): f : {0,1}^k → {0,1} and g : {0,1}^m → {0,1} are non-constant, f ◇ g is the block composition, L is De Morgan formula size (literal leaves), L_hf is hazard-free formula size, ADV_+ is the positive-weight adversary bound.

| # | Statement | Where | Check level |
|---|---|---|---|
| K2 | There is an absolute constant C > 0 (the proof gives C = 9) such that for all k, m ≥ 1 and all non-constant f, g: T′ ≤ S′ · 2^{C√log₂(S′+1)} with S′ = L(f ◇ g), T′ = L(f) · ADV_+(g)²; hence L(f ◇ g) ≥ T′ / 2^{C√log₂(T′+1)}. | PROOF.md §3, §4.6 | same-family 1 / cross-family 1 (statement and proof); written note: same-family 2 / cross-family 1 |
| K1 | The same with L_hf in place of L: L_hf(f ◇ g) ≥ T / 2^{C√log₂(T+1)}, T = L_hf(f) · ADV_+(g)². | PROOF.md §3, §4.6 | as K2 |
| A | If max_j ‖Γ ∘ D_j‖ ≤ 1, λ = ‖Γ‖ > 0, f is neither constant nor a literal, and a formula with s literal leaves and depth d computes f ◇ g (hazard-free, respectively), then L(f) ≤ d(d+1)s / (2λ²) (L_hf(f) ≤ d(d+1)s / (2λ²), respectively). | PROOF.md §3, §4.5 | as K2 |
| A′ | For every De Morgan formula F in the km variables with s literal leaves and depth d, under the block-independent Perron-edge projection π there is G_π Boolean-equivalent to F|_π with F|_π ≤_I G_π at all 3^k points and E_π[s(G_π)] ≤ d(d+1)s / (2λ²) + √s / λ. | PROOF.md §3, §4.5 | as K2 |
| P5.1 | Adv_s(g) ≤ ADV_+(g) for every non-constant g. | PROOF.md §5.1 | written note: same-family 2 / cross-family 1 |
| P5.2 | ADV_+(h_s)² = 2s and Adv_s(h_s)² = s + 1 for s ≥ 2. | PROOF.md §5.2 | both families (different parts of the proof in different checks) |
| — | ADV_+(XOR_m) = m, ADV_+(AND_m) = √m, ADV_+(Maj_m)² = (⌊m/2⌋ + 1)·⌈m/2⌉. | PROOF.md §5.2 | both families; small cases also in `verify.py` |

Not claimed (see PROOF.md §7): the KRW conjecture for general inner functions or its hazard-free form; bounds for circuits (DAGs); bounds beyond cubic; an extension to the negative-weight adversary bound; a version without a factor in the number of new variables for general (non-block) hiding projections; anything about the size of the constant C for concrete parameters; priority.
