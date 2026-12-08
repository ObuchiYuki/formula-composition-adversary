# Formula size of block compositions and the positive-weight adversary bound of the inner function

Yuki Obuchi. Research note, first published 2026-12-08. Not peer-reviewed. The derivations were developed with AI assistance and checked by AI models of two different families; there is no Lean formalization.

## Abstract

For Boolean functions `f : {0,1}^k → {0,1}` and `g : {0,1}^m → {0,1}` let `f ◇ g` denote their block composition. Let `L` denote De Morgan formula size, `L_hf` hazard-free De Morgan formula size, and `ADV_+(g)` the positive-weight (spectral) adversary bound of `g`. We show that there is an absolute constant `C > 0` such that for all `k, m ≥ 1` and all non-constant `f`, `g`,

`L(f ◇ g) ≥ T′ / 2^{C√log₂(T′+1)}`, where `T′ = L(f) · ADV_+(g)²`,

and

`L_hf(f ◇ g) ≥ T / 2^{C√log₂(T+1)}`, where `T = L_hf(f) · ADV_+(g)²`.

The loss does not contain a separate factor depending on the number `k` of variables of the outer function. The closest published statement we are aware of is Theorem 8.1 of Filmus, Meir and Tal [FMT23], which has the soft-adversary bound `Adv_s(g)` in place of `ADV_+(g)` (always `Adv_s(g) ≤ ADV_+(g)`, and the inequality can be strict) and, as stated, an additional factor `1/O(k⁴)` in the present notation (`1/O(k²)` according to a remark of the authors). For the inner functions `XOR_m` and `Maj_m` and standard formulas, stronger statements are known (`L(f ◇ XOR_m) = Θ(L(f) · m²)` [Tal14, Lemma 7.1]; a bound with polylogarithmic loss for `Maj_m` [GTT19, Theorem 3.1]); for `XOR_m` Theorem K2 adds nothing, and for `Maj_m` the known bound is asymptotically stronger. The proof follows the shrinkage-under-projections scheme of [FMT23]; the change is that the pair of inputs defining the projection of each block is drawn from the edge distribution given by the Perron eigenvector of an adversary matrix, independently over the blocks, and the event that the two children of a gate become literals of two different new variables is bounded by an inner product of operator-norm-bounded vectors instead of a pointwise conditional probability. The hazard-free statement uses, in addition, a refinement principle for Kleene's three-valued logic (Lemma R; see also [HFX]). Since `ADV_+(g) ≤ m`, the bounds cannot be combined with Andreev's argument to exceed cubic formula lower bounds.

## 1. Introduction

### 1.1 Setting

The block composition of `f : {0,1}^k → {0,1}` and `g : {0,1}^m → {0,1}` is `(f ◇ g)(x_1, …, x_k) = f(g(x_1), …, g(x_k))` on `k` disjoint blocks of `m` variables. Composing formulas gives `L(f ◇ g) ≤ L(f) · L(g)`. The conjecture of Karchmer, Raz and Wigderson [KRW95], in its formula size form, asks for a matching lower bound for all `f` and `g`. In the words of [FMT23, Section 1.1.1]: "It remains a major open challenge to settle the KRW conjecture." Lower bounds of the form `L(f ◇ g) ⪆ L(f) · μ(g)` are known for particular inner functions and for particular measures `μ(g) ≤ L(g)`; Section 5 lists the ones we compared with.

For hazard-free formulas (formulas that, evaluated in Kleene's three-valued logic on partially unknown inputs, output a Boolean value whenever it is determined by the known bits; [IKLLMS19], [LS25]) the analogous question is stated as a conjecture in [LS25]. For the inner function `XOR_m` it is treated in [HFX]. The present note treats arbitrary inner functions, measured by the positive-weight adversary bound.

### 1.2 Results

- Theorem K2 (Section 3). For standard De Morgan formulas: `L(f ◇ g) ≥ T′ / 2^{C√log₂(T′+1)}` with `T′ = L(f) · ADV_+(g)²`, for all non-constant `f`, `g`.
- Theorem K1 (Section 3). For hazard-free De Morgan formulas: `L_hf(f ◇ g) ≥ T / 2^{C√log₂(T+1)}` with `T = L_hf(f) · ADV_+(g)²`, for all non-constant `f`, `g`.
- Theorem A and Theorem A′ (Section 3). The depth-dependent statements from which K1 and K2 follow by balancing: if a formula with `s` literal leaves and depth `d` computes `f ◇ g`, and `f` is neither constant nor a literal, then `L(f) ≤ d(d+1)s / (2λ²)` for every positive adversary matrix of `g` normalised as in Section 2.4 with norm `λ`; the same holds with `L_hf` for hazard-free formulas; and an expectation form for arbitrary formulas under the random projection of Section 4.2.

No external theorem is used in the proofs; the balancing step is the construction of Bonet and Buss [BB94], carried out with identities of the three-valued logic (Lemma 2.5, with proof; see also [HFX]). The ingredients are known: the two-point projection and the shrinkage scheme of [FMT23], the spectral form of the adversary bound as a lower bound on formula size ([LLS06]; proved here directly), the reversible Markov chain associated with a Perron eigenvector, the refinement principle and the three-valued balancing (Section 2.3; see also [HFX]), and Bonet–Buss balancing [BB94]. What the note adds is their combination, in which the number of blocks does not enter the bound for the two-literal event (Lemma 4.5).

Relative to the statements we found in the literature (Section 5), the content of Theorem K2 is confined to two points: inner functions other than `XOR_m` and `Maj_m`, measured by `ADV_+(g)²`; and the absence of the factor in the number of outer variables that is present in [FMT23, Theorem 8.1] (`k⁴` as stated, `k²` by a remark of the authors). For the inner functions `XOR_m` and `Maj_m` and standard formulas, the known theorems are stronger than Theorem K2, for `Maj_m` asymptotically (Section 5.3).

### 1.3 Relation to known results (summary; details in Section 5)

- [FMT23, Theorem 8.1] has the same shape with `Adv_s(g)²` and a factor `1/O(k⁴)` (their `m` is our `k`). The authors remark that the factor can be improved to `k²` in their applications. Theorem K2 has `ADV_+(g)² ≥ Adv_s(g)²` and no factor in `k`; in Section 5.1 the comparison is made with the improved factor `k²` as well.
- For the inner function `XOR_m` and standard formulas, the composition is known up to a constant factor: `L(h ◦ ⊕_m) = Θ(L(h) · m²)` for every `h` [Tal14, Lemma 7.1] (see also [Hås98], and [DM18] for a proof by a different method with a larger loss). This is stronger than Theorem K2 with `g = XOR_m`. For the inner function `Maj_m`, [GTT19] has a polylogarithmic loss, and is asymptotically stronger than Theorem K2 with `g = Maj_m`. See Section 5.3.
- Without loss, `L(f ◇ g) ≥ ADV_+(f)² · ADV_+(g)²` follows from the known composition property of the adversary bound ([HLŠ07, Theorem 12 and Corollary 14]) and `L ≥ ADV_+²` ([LLS06, Theorem 24]). There the outer function is measured by `ADV_+(f)² ≤ k²`; in Theorems K1 and K2 it is measured by `L_hf(f)`, `L(f)`.
- For hazard-free formulas, apart from [HFX] (inner `XOR_m`), the composition results we found in the literature are depth lower bounds for monotone outer functions in [LS25].

## 2. Preliminaries

### 2.1 Formulas, size, depth

A De Morgan formula is a finite rooted binary tree whose internal nodes are labelled `∧` or `∨` and whose leaves are labelled by literals `x_i`, `x̄_i` or by constants `0`, `1`. For a formula `F`:

- `s(F)` is the number of literal leaves (constant leaves are not counted);
- `d(F)` is the maximum number of internal gates on a path from the root to a leaf (`d(F) = 0` for a one-leaf formula).

For a Boolean function `h`, `L(h)` is the minimum of `s(F)` over De Morgan formulas `F` computing `h`. So `L(0) = L(1) = 0`, and for non-constant `h` constant propagation (`0 ∨ X = X`, `1 ∨ X = 1`, `1 ∧ X = X`, `0 ∧ X = 0`) removes all constant leaves, so `L(h) ≥ 1` and `L(h)` agrees with the standard definition without constant leaves ([FMT23, Definitions 2.1–2.2]). Constant propagation does not increase `s` or `d`. Formulas with internal negations can be brought to this form without changing the number of leaves or the depth, by De Morgan's laws and double negation.

We say that a Boolean function is a literal if it equals `x_i` or `x̄_i` for some variable `i`.

### 2.2 Kleene's logic and hazard-free formulas

Let `K₃ = {0, u, 1}`. We use two orders on `K₃`.

- The truth order `0 < u < 1`, with `x ∧ y = min(x, y)`, `x ∨ y = max(x, y)`, `¬0 = 1`, `¬1 = 0`, `¬u = u` (Kleene's strong three-valued logic). De Morgan's laws, double negation and the four constant-propagation rules are identities on `K₃`.
- The information order `≤_I`: `u ≤_I 0`, `u ≤_I 1`, and `0`, `1` are incomparable; on `K₃^N` it is taken coordinatewise.

For `α ∈ K₃^N` let `Res(α) = {x ∈ {0,1}^N : α ≤_I x}` (the Boolean completions of `α`). For `h : {0,1}^N → {0,1}` the hazard-free extension `h~ : K₃^N → K₃` is `h~(α) = b` if `h(Res(α)) = {b}`, and `h~(α) = u` if `h(Res(α)) = {0, 1}`.

A formula `F`, evaluated gate by gate in Kleene's logic, defines a function `K₃^N → K₃`. We write `F ≤_I G` if `F(α) ≤_I G(α)` for all `α ∈ K₃^N`, and `F =_3 G` if `F(α) = G(α)` for all `α ∈ K₃^N`. `F` is a hazard-free formula for `h` if `F(α) = h~(α)` for all `α ∈ K₃^N`. `L_hf(h)` is the minimum of `s(F)` over hazard-free formulas `F` for `h`. For non-constant `h` this number is the same whether or not constant leaves are allowed, and equals `size_F^u(h)` of [LS25]; for constant functions `L_hf(0) = L_hf(1) = 0`, realised by the one-leaf constant formulas. Always `L(h) ≤ L_hf(h)`.

### 2.3 Facts on Kleene's logic

The following facts are used below. They can also be found in [HFX]; we include the proofs.

Fact 2.1 (monotonicity and soundness). (a) `∧`, `∨`, `¬` are monotone with respect to `≤_I`; hence every formula is `≤_I`-monotone in all its variables. (b) If a formula `F` computes `h` on Boolean inputs, then `F ≤_I h~`.

Proof. (a) `¬u = u` is below everything. If `x_1 ∧ x_2 = 1` then `x_1 = x_2 = 1`, and anything `≥_I` them is `1`; if `x_1 ∧ x_2 = 0` then some `x_j = 0`, and `0 ∧ v = 0` for all `v`; if `x_1 ∧ x_2 = u` there is nothing to show. `∨` is dual. (b) If `F(α) = b ∈ {0,1}`, then for every `x ∈ Res(α)`, `b = F(α) ≤_I F(x) = h(x)`, so `h(x) = b`; hence `h~(α) = b`. ∎

Fact 2.2 (constant and literal subformulas). If a formula `A` computes, on Boolean inputs, a constant `c` or a literal `ℓ`, then `A ≤_I c`, respectively `A ≤_I ℓ`.

Proof. The hazard-free extension of a constant is that constant, and that of a literal is the literal evaluated in `K₃`. Apply Fact 2.1(b). ∎

Lemma R (refinement; see also [HFX]). Let `F` be a De Morgan formula with `F = h~` on `K₃^N`, and let `G` be obtained from `F` by replacing pairwise non-nested subformulas `A_j` by formulas `A′_j` with `A_j ≤_I A′_j`. Then `G = F = h~` on `K₃^N`. More generally, without any assumption on `F`, such a replacement gives `F ≤_I G` (context monotonicity).

Proof. Write `F = C[A_1, …, A_r]`. By Fact 2.1(a) the context `C` is `≤_I`-monotone in the variables standing for the holes, so `F ≤_I G`. If moreover `F = h~`, then for Boolean `x` the value `F(x) = h(x)` is `≤_I`-maximal, so `G(x) = h(x)`; thus `G` computes `h`, and `G ≤_I h~ = F` by Fact 2.1(b). Hence `G = F` by antisymmetry. ∎

Fact 2.3 (composition). For `f : {0,1}^k → {0,1}`, `g : {0,1}^m → {0,1}` and `X = (X_1, …, X_k) ∈ (K₃^m)^k`: `(f ◇ g)~(X) = f~(g~(X_1), …, g~(X_k))`. For non-constant `f`, `g`: `L_hf(f ◇ g) ≤ L_hf(f) · L_hf(g)` and `L(f ◇ g) ≤ L(f) · L(g)`.

Proof. The blocks are disjoint, so `Res(X) = Res(X_1) × … × Res(X_k)`, and `g(Res(X_i)) = Res(g~(X_i))` for each `i` by the definition of `g~`. For the upper bounds take a minimal formula for `f` and substitute a minimal formula for `g` for its positive leaves, and the negation of that formula, brought to De Morgan form (swap `∧` and `∨` and negate the literals; the number of leaves is unchanged), for its negated leaves. ∎

Fact 2.4 (negating inputs). For `c ∈ {0,1}^k` let `f^{(c)}(y) = f(y ⊕ c)`. Then `L(f^{(c)}) = L(f)` and `L_hf(f^{(c)}) = L_hf(f)`.

Proof. Swap `y_i` and `ȳ_i` at the leaves for all `i` with `c_i = 1`. With `Φ_c : K₃^k → K₃^k` applying `¬` in the coordinates with `c_i = 1`, `Res(Φ_c(α)) = Φ_c(Res(α))`, so `(f^{(c)})~ = f~ ∘ Φ_c`, and the modified formula computes `F ∘ Φ_c` on `K₃^k`. ∎

Lemma 2.5 (balancing with three-valued identities; after [BB94]). Every De Morgan formula `F_0` without constant leaves and with `S ≥ 1` leaves has a formula `F` with `F =_3 F_0`, `s(F) ≤ S · 2^{C_0√log₂(S+1)}` and `d(F) ≤ 2^{C_0√log₂(S+1)}`, where `C_0 = 3`.

Proof. Step 1 (one-hole contexts). Let `C(z)` be a formula in which the variable `z` occurs at exactly one leaf, positively. Then `C(z) = C(0) ∨ (z ∧ C(1))` for all values in `K₃` of `z` and of the other variables. This is shown by induction along the path from the root to the leaf `z`, using that `(K₃, ∧, ∨)` is a distributive lattice with bottom `0` and top `1`. For `C(z) = z` the right side is `0 ∨ (z ∧ 1) = z`. If `C(z) = A ∧ C_1(z)`, then `A ∧ (C_1(0) ∨ (z ∧ C_1(1))) = (A ∧ C_1(0)) ∨ (z ∧ A ∧ C_1(1))`. If `C(z) = A ∨ C_1(z)`, then `(A ∨ C_1(0)) ∨ (z ∧ (A ∨ C_1(1))) = A ∨ C_1(0) ∨ (z ∧ A) ∨ (z ∧ C_1(1))`, and `z ∧ A` is absorbed by `A`.

Step 2 (the recursion). For every `ε ∈ (0, 1]` and every formula `F_0` without constant leaves and with `n ≥ 1` leaves there is a formula `F′` without constant leaves with `F′ =_3 F_0`, `s(F′) ≤ n^{1+ε}` and `d(F′) ≤ 3(1 + 2^{1/ε} ln n)`. Let `γ = 2^{−1/ε} ≤ 1/2`, so `2γ^ε = 1`. Define `F′` by recursion on `n`; for `n = 1` put `F′ = F_0`. Let `n ≥ 2`. Starting at the root, move to a child as long as that child has more than `(1−γ)n` leaves (at most one child does, since `γ ≤ 1/2`). Let `D` be the node where this stops. Then `D` has more than `(1−γ)n ≥ 1` leaves, so `D = D_1 ∘ D_2` is a gate whose children have at most `(1−γ)n` leaves each, and the number of leaves outside `D` is `r < γn`. Write `F_0 = C[D]`. By Step 1, `F_0 =_3 C(0) ∨ ((D_1 ∘ D_2) ∧ C(1))`. Propagate constants in `C(0)` and `C(1)`; each becomes a constant or a formula without constant leaves with at most `r` leaves. Apply the recursion to `D_1`, `D_2` and to the non-constant ones among `C(0)`, `C(1)`, and propagate constants again. The result `F′` satisfies `F′ =_3 F_0`, and it has no constant leaves, because a formula without constant leaves outputs `u` on the all-`u` input and so `F_0` is not constant on `K₃`. Size: with `a`, `b` the numbers of leaves of `D_1`, `D_2`, by induction `s(F′) ≤ a^{1+ε} + b^{1+ε} + 2r^{1+ε} ≤ (a + b)n^ε + 2r(γn)^ε = (a + b + r)n^ε = n^{1+ε}`. Depth: each level of the recursion adds at most `3` to the depth and passes from `n` leaves to pieces with at most `(1−γ)n` leaves (note `r < γn ≤ (1−γ)n`); a level is entered only with at least `2` leaves, so the number of levels is at most `1 + (ln n)/(−ln(1−γ)) ≤ 1 + (ln n)/γ`.

Step 3 (conversion to the form stated). For `S = 1` take `F = F_0`, of depth `0`. For `S ≥ 2` let `ω = √log₂ S ≥ 1` and apply Step 2 with `ε = 1/ω`. Then `s(F) ≤ S^{1+ε} = S · 2^{ω}` and `d(F) ≤ 3(1 + 2^{ω} ln S) = 3 + 3 (ln 2) ω² 2^{ω} ≤ 2^{3ω}`. To see the last inequality, divide by `2^{ω}` and put `h(ω) = 4^{ω} − 3(ln 2)ω² − 3 · 2^{−ω}`. Then `h(1) = 2.5 − 3 ln 2 > 0`, and for `ω ≥ 1`, `h′(ω) = 2(ln 2)(4^{ω} − 3ω) + 3(ln 2)2^{−ω} > 0`, because `4^{ω} − 3ω` equals `1` at `ω = 1` and has derivative `2(ln 2)4^{ω} − 3 ≥ 8 ln 2 − 3 > 0`. So `h(ω) > 0` for all real `ω ≥ 1`. Since `ω ≤ √log₂(S+1)`, both bounds hold with `C_0 = 3`. ∎

Every step of the recursion is an identity on `K₃`, not only on `{0,1}`.

In particular the balanced formula computes the same three-valued function, so it is hazard-free for `h` if `F_0` is, and it computes the same Boolean function.

### 2.4 The positive-weight adversary bound

Let `g : {0,1}^m → {0,1}` be non-constant. A positive adversary matrix for `g` is a real symmetric matrix `Γ` indexed by `{0,1}^m × {0,1}^m` such that

1. `Γ(a, b) ≥ 0` for all `a, b`;
2. `Γ(a, b) = 0` whenever `g(a) = g(b)` (in particular the diagonal is zero, and `Γ` is a bipartite matrix between `g^{-1}(1)` and `g^{-1}(0)`);
3. `Γ ≠ 0`.

For `j ∈ [m]` let `D_j(a, b) = 1` if `a_j ≠ b_j` and `0` otherwise. `Γ ∘ D_j` is the entrywise product, and `‖·‖` is the `ℓ₂ → ℓ₂` operator norm. Define

`ADV_+(g) = max_Γ ‖Γ‖ / max_{j ∈ [m]} ‖Γ ∘ D_j‖`,

the maximum being over positive adversary matrices for `g`. This is the quantity `ADV(f) = max_{Γ ≥ 0, Γ ≠ 0} ‖Γ‖ / max_i ‖Γ ∘ D_i‖` of [HLŠ07, Definition 1].

Fact 2.6. (a) The denominator is positive. (b) The maximum is attained. (c) `1 ≤ ADV_+(g) ≤ √(C_0(g) · C_1(g)) ≤ m`, where `C_0(g)`, `C_1(g)` are the 0- and 1-certificate complexities of `g`.

Proof. (a) If `Γ ∘ D_j = 0` for all `j`, then `Γ(a, b) = 0` for all `a ≠ b`, and the diagonal is zero by condition 2; so `Γ = 0`. (b) Admissible matrices exist since `g` is non-constant. The ratio is invariant under scaling by positive constants, and it is a continuous function on the intersection of the admissible set with the Frobenius unit sphere, which is compact and non-empty.

(c) Lower bound: put `Γ(a_1, a_0) = Γ(a_0, a_1) = 1` for one pair with `g(a_1) = 1`, `g(a_0) = 0`; then `‖Γ‖ = 1 = max_j ‖Γ ∘ D_j‖`. Upper bound: fix for each `a ∈ g^{-1}(1)` a 1-certificate `S_1(a) ⊆ [m]` of size at most `C_1`, and for each `b ∈ g^{-1}(0)` a 0-certificate `S_0(b)` of size at most `C_0`. For every pair `(a, b) ∈ g^{-1}(1) × g^{-1}(0)` there is `j ∈ S_1(a) ∩ S_0(b)` with `a_j ≠ b_j`. Hence for non-negative unit vectors `p`, `r` supported on `g^{-1}(1)`, `g^{-1}(0)`,

`⟨p, Γ r⟩ ≤ Σ_{j=1}^m ⟨p · 1_{j ∈ S_1}, (Γ ∘ D_j)(r · 1_{j ∈ S_0})⟩ ≤ (max_j ‖Γ ∘ D_j‖) · Σ_j ‖p · 1_{j ∈ S_1}‖₂ ‖r · 1_{j ∈ S_0}‖₂ ≤ (max_j ‖Γ ∘ D_j‖) · √(C_1 · C_0)`,

by Cauchy–Schwarz over `j` and `Σ_j ‖p · 1_{j ∈ S_1}‖₂² ≤ C_1 ‖p‖₂²`, and similarly for `r`. Since `Γ` is non-negative and bipartite, `‖Γ‖` is the maximum of `⟨p, Γ r⟩` over such `p`, `r`. ∎

We also note: if `Γ` is normalised so that `max_j ‖Γ ∘ D_j‖ = 1`, then `λ := ‖Γ‖ ≥ 1`, because `0 ≤ Γ ∘ D_j ≤ Γ` entrywise.

## 3. Statements

Theorem K2 (standard De Morgan formulas). There is an absolute constant `C > 0` such that for all integers `k, m ≥ 1` and all non-constant Boolean functions `f : {0,1}^k → {0,1}`, `g : {0,1}^m → {0,1}`, the numbers `S′ := L(f ◇ g)` and `T′ := L(f) · ADV_+(g)²` satisfy

`T′ ≤ S′ · 2^{C√log₂(S′+1)}`, and therefore `L(f ◇ g) ≥ T′ / 2^{C√log₂(T′+1)}`.

Theorem K1 (hazard-free De Morgan formulas). With the same absolute constant `C > 0`, for all integers `k, m ≥ 1` and all non-constant `f : {0,1}^k → {0,1}`, `g : {0,1}^m → {0,1}`, the numbers `S := L_hf(f ◇ g)` and `T := L_hf(f) · ADV_+(g)²` satisfy

`T ≤ S · 2^{C√log₂(S+1)}`, and therefore `L_hf(f ◇ g) ≥ T / 2^{C√log₂(T+1)}`.

Here `ADV_+(g) = max_Γ ‖Γ‖ / max_{j ∈ [m]} ‖Γ ∘ D_j‖` over non-zero real symmetric entrywise non-negative matrices `Γ` with `Γ(a, b) = 0` whenever `g(a) = g(b)` (Section 2.4).

Theorem A (depth-dependent form). Let `g : {0,1}^m → {0,1}` be non-constant, let `Γ` be a positive adversary matrix for `g` with `max_{j ∈ [m]} ‖Γ ∘ D_j‖ ≤ 1`, and let `λ := ‖Γ‖ > 0`. Let `f : {0,1}^k → {0,1}` be neither constant nor a literal. If a De Morgan formula `F` with `s` literal leaves and depth `d` computes `f ◇ g` on `{0,1}^{km}`, then

`L(f) ≤ d(d+1)s / (2λ²)`.

If moreover `F` is a hazard-free formula for `f ◇ g`, then `L_hf(f) ≤ d(d+1)s / (2λ²)`.

Theorem A′ (expectation form). Let `g`, `Γ`, `λ` be as in Theorem A, and let `F` be an arbitrary De Morgan formula in the `km` variables with `s` literal leaves and depth `d`. Let `π` be the block-independent random projection of Section 4.2. Then for every realisation of `π` there is a De Morgan formula `G_π` in `k` variables that is Boolean-equivalent to `F|_π` and satisfies `(F|_π)(y) ≤_I G_π(y)` at all `3^k` points `y ∈ K₃^k` (when `F|_π` is constant, `G_π` is a single constant leaf, with `0` literal leaves; otherwise `G_π` has no constant leaves), and

`E_π[s(G_π)] ≤ d(d+1)s / (2λ²) + √s / λ`.

Remark 3.1 (loss in terms of the factors). Since `S ≤ L_hf(f) · L_hf(g)` (Fact 2.3), `log₂(S+1) ≤ log₂(L_hf(f)+1) + log₂(L_hf(g)+1)`, so Theorem K1 also gives `L_hf(f ◇ g) ≥ L_hf(f) · ADV_+(g)² / 2^{C√(log₂(L_hf(f)+1) + log₂(L_hf(g)+1))}`; similarly for `L`.

Remark 3.2 (equality in Theorem A). For `k = 2`, `m = 1`, `g` the identity (`λ = 1`), `f = y_1 ∧ y_2` (or `y_1 ∨ y_2`) and `F` the two-leaf formula (`s = 2`, `d = 1`), Theorem A reads `2 ≤ 1 · 2 · 2 / 2 = 2`.

Remark 3.3 (the constant). The proof gives `C = 3C_0` with `C_0` the constant of Lemma 2.5, that is, `C = 9`. No attempt was made to reduce it, and nothing is claimed for parameters of practical size.

## 4. Proofs

Throughout, `g`, `Γ`, `λ` are as in Theorem A: `Γ` is a positive adversary matrix for `g` with `max_j ‖Γ ∘ D_j‖ ≤ 1` and `λ = ‖Γ‖ > 0`.

### 4.1 The gate charge

Let `Ω = ({0,1}^m)^k`. Define the real symmetric matrix on `Ω`

`W = Σ_{i=1}^k I^{⊗(i−1)} ⊗ Γ ⊗ I^{⊗(k−i)}`,

where `I` is the `2^m × 2^m` identity. Since the diagonal of `Γ` is zero, `W(x, z)` can be non-zero only if `x` and `z` differ in exactly one block `i`, and then `W(x, z) = Γ(x_i, z_i)`. For a Boolean function `h : Ω → {0,1}` put

`M_h(x, z) = W(x, z) · 1[h(x) ≠ h(z)]`.

Lemma 4.1 (gate charge). If `h` is computed by a De Morgan formula with `s_h` literal leaves, then `‖M_h‖² ≤ s_h`.

Proof. By induction on the formula.

1. Constant leaf: `M_h = 0`.
2. Literal leaf `h = x_{i,j}` or `x̄_{i,j}`: if `x` and `z` differ only in a block `ℓ ≠ i`, then `h(x) = h(z)`; so only the `i`-th term of `W` survives, with the factor `D_j(x_i, z_i)`. That is, `M_h = I^{⊗(i−1)} ⊗ (Γ ∘ D_j) ⊗ I^{⊗(k−i)}`, and `‖M_h‖ = ‖Γ ∘ D_j‖ ≤ 1`. Note that this does not depend on `k`.
3. Gate `h = a ∧ b`: if `h` is constant, `M_h = 0`. Otherwise let `Ω_1 = h^{-1}(1)`, `Ω_0 = h^{-1}(0)`. `M_h` consists of the block `B_h` with rows `Ω_1` and columns `Ω_0` and its transpose, so `‖M_h‖ = ‖B_h‖`. Split the columns into `Z_a = {z ∈ Ω_0 : a(z) = 0}` and `Z_b = {z ∈ Ω_0 : a(z) = 1, b(z) = 0}`. For `x ∈ Ω_1` we have `a(x) = b(x) = 1`, so on `Ω_1 × Z_a`, `B_h(x, z) = W(x, z) = M_a(x, z)`, and on `Ω_1 × Z_b`, `B_h(x, z) = W(x, z) = M_b(x, z)`. Thus `B_h = [P_a | P_b]` with `P_a`, `P_b` submatrices of `M_a`, `M_b`, and

`‖M_h‖² = ‖B_h B_h^⊤‖ = ‖P_a P_a^⊤ + P_b P_b^⊤‖ ≤ ‖P_a‖² + ‖P_b‖² ≤ ‖M_a‖² + ‖M_b‖²`.

For `h = a ∨ b` split the rows `Ω_1` into `{a(x) = 1}` and `{a(x) = 0, b(x) = 1}` and argue in the same way. ∎

This proof uses only that `Γ` is symmetric with zero diagonal and normalised; non-negativity is not used here. Non-negativity is used in Fact 2.6(c) and the note after it, in Lemma 4.3 and the definition of the chain (Section 4.2), and in Lemma 4.5(b).

Corollary 4.2. `ADV_+(g)² ≤ L(g) ≤ L_hf(g)`.

Proof. For `k = 1` and `h = g`, condition 2 on `Γ` gives `M_g = Γ`; take `Γ` attaining the maximum, normalised. ∎

This is the known fact that the square of the adversary bound is a lower bound on formula size ([LLS06, Theorem 24]).

### 4.2 The Perron vector and the projection

Lemma 4.3 (Perron vector). There is a vector `v ≥ 0` with `‖v‖₂ = 1` and `Γv = λv`. With `Supp = {a : v(a) > 0}`, `Γ(a, b) = Γ(b, a) = 0` for all `a ∈ Supp`, `b ∉ Supp`.

Proof. `Γ` is symmetric, so there are `μ ∈ {λ, −λ}` and a real unit vector `η` with `Γη = μη` (since `Γ` is bipartite, `−λ` is always an eigenvalue as well, and `λ` may have multiplicity larger than one; neither matters). Let `v(a) = |η(a)|`. Since `Γ ≥ 0`, for every `a`,

`(Γv)(a) = Σ_b Γ(a, b)|η(b)| ≥ |Σ_b Γ(a, b)η(b)| = λ|η(a)| = λv(a) ≥ 0`.

Summing squares, `‖Γv‖₂² ≥ λ²`; and `‖Γv‖₂² ≤ λ²‖v‖₂² = λ²`. Hence equality holds for every `a`, including the coordinates with `v(a) = 0`: `Γv = λv`. For `b ∉ Supp`, `0 = λv(b) = Σ_{a ∈ Supp} Γ(b, a)v(a)` with all terms non-negative and `v(a) > 0`, so `Γ(b, a) = 0`. ∎

The chain. For `a ∈ Supp` put `μ(a) = v(a)²` and `P(a, b) = Γ(a, b)v(b) / (λv(a))` for `b ∈ {0,1}^m`. Then `P(a, b) ≥ 0`, `Σ_b P(a, b) = (Γv)(a)/(λv(a)) = 1`, and `P(a, b) = 0` for `b ∉ Supp`. The one-step joint distribution

`ν(a, b) = μ(a)P(a, b) = Γ(a, b)v(a)v(b) / λ`

is symmetric, `ν(a, b) = ν(b, a)` (detailed balance), and `ν(a, b) > 0` implies `Γ(a, b) > 0`, hence `g(a) ≠ g(b)`. Since `Γ` is bipartite the chain has period two; this plays no role, because only the one-step distribution `ν` is used below.

The projection `π`. Independently for each block `i ∈ [k]` draw `(X_i, Z_i) ∼ ν`. With new variables `y_1, …, y_k`, map each variable `x_{i,j}` of block `i` to the constant `X_{i,j}` if `X_{i,j} = Z_{i,j}`, to `y_i` if `(X_{i,j}, Z_{i,j}) = (0, 1)`, and to `ȳ_i` if `(X_{i,j}, Z_{i,j}) = (1, 0)`. So under `y_i = 0` block `i` becomes `X_i`, and under `y_i = 1` it becomes `Z_i`. For a formula `F` in the `km` variables, `F|_π` is the formula in `y_1, …, y_k` obtained by this substitution at the leaves. This is the projection of [FMT23, Lemma 7.6] with the pair distribution taken to be `ν` and with independent copies for the blocks.

### 4.3 The projection preserves the outer function

Let `c_i = g(X_i)`. On the support of `ν`, `g(Z_i) = 1 − c_i`.

Lemma 4.4. For every realisation of `π`:

(a) if `F` computes `f ◇ g`, then `F|_π` computes `f^{(c)}(y) = f(y_1 ⊕ c_1, …, y_k ⊕ c_k)` on `{0,1}^k`;
(b) if `F` is a hazard-free formula for `f ◇ g`, then `F|_π` is a hazard-free formula for `f^{(c)}`, i.e. `(F|_π)(y) = (f^{(c)})~(y)` for all `y ∈ K₃^k`.

Proof. (a) For `y_i = 0` block `i` is `X_i` and `g(X_i) = c_i = y_i ⊕ c_i`; for `y_i = 1` it is `Z_i` and `g(Z_i) = 1 − c_i = y_i ⊕ c_i`.

(b) In this projection several coordinates of one block may be identified with the same `y_i`. For `y ∈ K₃^k` let `π(y) ∈ K₃^{km}` be the point obtained by the substitution; if `y_i = u`, the `r ≥ 1` coordinates in which `X_i` and `Z_i` differ are all `u`, and `Res(π(y)_i)` is a subcube with `2^r` points, not only `{X_i, Z_i}`.

Step 1. Since `¬u = u` and `¬¬t = t` on `K₃`, induction on the tree gives `(F|_π)(y) = F(π(y))` for all `y ∈ K₃^k`.

Step 2. `F(π(y)) = (f ◇ g)~(π(y))`, and by Fact 2.3 this value is determined by the sets `g(Res(π(y)_i)) ⊆ {0,1}`.

Step 3. If `y_i = 0`, `g(Res(π(y)_i)) = {c_i}`; if `y_i = 1`, it is `{1 − c_i}`. If `y_i = u`, both `X_i` and `Z_i` belong to `Res(π(y)_i)`, so `{c_i, 1 − c_i} = {0, 1} ⊆ g(Res(π(y)_i))`: the two endpoints already exhaust the two-element range, whatever `g` does on the remaining `2^r − 2` completions. So in all three cases `g(Res(π(y)_i)) = Res(y_i ⊕ c_i)`, with `u ⊕ c_i = u`.

Step 4. Taking the product over the blocks, `(f ◇ g)(Res(π(y))) = f^{(c)}(Res(y))`, hence `(F|_π)(y) = (f^{(c)})~(y)`. ∎

Step 3 uses that the pair `(X_i, Z_i)` has different values of `g`. A projection along a pair with `g(a) = g(b)` does not have this property (for `XOR_2` and the pair `01`, `10` the projected formula outputs `u` at `y = u` while the projected function is the constant `1`); an adversary matrix puts no weight on such pairs.

By Fact 2.4, `L(f^{(c)}) = L(f)` and `L_hf(f^{(c)}) = L_hf(f)`.

### 4.4 Probability bounds

Let `w = v^{⊗k}`, i.e. `w(x) = Π_i v(x_i)`. Then `w ≥ 0`, `‖w‖₂ = 1`, `Pr[X = x] = w(x)²`, and the support of `X` is `Supp^k`. For `x ∈ Ω`, `i ∈ [k]` and `z_i ∈ {0,1}^m` write `x^{[i←z_i]}` for `x` with block `i` replaced by `z_i`.

Weight-transfer identity. For all `x ∈ Supp^k`, `i ∈ [k]`, `z_i ∈ {0,1}^m`:

`(†)  w(x) · P(x_i, z_i) = (1/λ) · W(x, x^{[i←z_i]}) · w(x^{[i←z_i]})`.

Indeed, for `z_i = x_i` both sides are `0`; for `z_i ≠ x_i`, `W(x, x^{[i←z_i]}) = Γ(x_i, z_i)` and `w(x^{[i←z_i]}) = w(x)v(z_i)/v(x_i)`.

Lemma 4.5 (probability bounds). Let `h`, `A`, `B` be subformulas of a formula in the `km` variables, with `s_h`, `s_A`, `s_B` literal leaves.

(a) One literal: `Pr_π[h|_π is a literal] ≤ ⟨w, M_h w⟩ / λ ≤ ‖M_h‖ / λ ≤ √s_h / λ`.

(b) Two literals: let `birth(A, B)` be the event that there are `i ≠ j` such that `A|_π`, as a Boolean function, is a literal of `y_i` and `B|_π` is a literal of `y_j`. Then

`Pr_π[birth(A, B)] ≤ ⟨M_A w, M_B w⟩ / λ² ≤ ‖M_A‖ ‖M_B‖ / λ² ≤ √(s_A s_B) / λ² ≤ (s_A + s_B) / (2λ²)`.

Proof. (a) If `h|_π` is a literal of `y_i`, then its values at `y = 0^k` and `y = e_i` differ, i.e. `h(X) ≠ h(X^{[i←Z_i]})`. The events for different `i` are disjoint. Multiplying (†) by `w(x)` and summing (for fixed `x`, the points `x^{[i←z_i]}` with `z_i ≠ x_i` run without repetition over all `z` with `W(x, z)` possibly non-zero, and `w(x) = 0` outside `Supp^k`),

`Σ_{i=1}^k Pr[h(X) ≠ h(X^{[i←Z_i]})] = Σ_x Σ_i Σ_{z_i} w(x)² P(x_i, z_i) · 1[h(x) ≠ h(x^{[i←z_i]})] = ⟨w, M_h w⟩ / λ`,

an identity. Then use Cauchy–Schwarz and Lemma 4.1.

(b) The events for different pairs `(i, j)` are disjoint, and on the event for `(i, j)` both `A(X) ≠ A(X^{[i←Z_i]})` and `B(X) ≠ B(X^{[j←Z_j]})` hold. No independence between `A` and `B` is assumed. Conditioned on `X = x ∈ Supp^k`, the transitions `Z_i` and `Z_j` of different blocks are independent. Write `w(x)² = w(x) · w(x)` and apply (†) once to each factor: with

`φ_{A,i}(x) = (1/λ) Σ_{z_i} M_A(x, x^{[i←z_i]}) w(x^{[i←z_i]})`, `φ_{B,j}(x) = (1/λ) Σ_{t_j} M_B(x, x^{[j←t_j]}) w(x^{[j←t_j]})`,

we get `Pr[birth(A, B)] ≤ Σ_{x ∈ Supp^k} Σ_{i ≠ j} φ_{A,i}(x) φ_{B,j}(x)`. Since `Γ ≥ 0` and `w ≥ 0`, all `φ_{A,i}(x)`, `φ_{B,j}(x)` are non-negative, so adding the diagonal terms `i = j` and the terms with `x ∉ Supp^k` can only increase the sum. As `Σ_i φ_{A,i}(x) = (M_A w)(x)/λ`,

`Pr[birth(A, B)] ≤ Σ_{x ∈ Ω} (Σ_i φ_{A,i}(x)) (Σ_j φ_{B,j}(x)) = ⟨M_A w, M_B w⟩ / λ²`.

The remaining inequalities are Cauchy–Schwarz, Lemma 4.1 and the arithmetic–geometric mean inequality. ∎

The number of blocks `k` does not appear: the sum over `i ≠ j` is absorbed into the sum defining `W`, whose pieces `M_A`, `M_B` have norm at most `√s_A`, `√s_B` independently of `k`. This is the point where the argument differs from the route through hiding projections in [FMT23] (Section 5.1). Non-negativity of `Γ` is used in Lemma 4.3 and in the definition of the chain (Section 4.2), and, within Lemma 4.5, exactly in the step that adds the diagonal terms.

### 4.5 The deterministic rewriting and the count

Let `F` be a De Morgan formula in the `km` variables with `s` literal leaves and depth `d`; we may assume constants have been propagated (the propagated formula is `=_3` to `F`, its projection is `=_3` to `F|_π`, and `s`, `d` do not increase). Fix a realisation of `π`. Call a node `p` of `F` simple if the subformula at `p`, projected by `π`, equals as a Boolean function a constant or a literal, and complex otherwise. All leaves are simple, so complex nodes are internal gates. Let `r` be the root.

- If `r` is simple: let `G_π` be the corresponding single leaf (a constant, with `0` literal leaves, or a literal, with `1` literal leaf).
- If `r` is complex: let `𝒯` be the set of nodes reachable from `r` through complex nodes only (`r ∈ 𝒯`). Replace every simple child of a node of `𝒯` by the corresponding constant or literal leaf, and propagate constants. The result is `G_π`. Since the root is complex, `G_π` is not a single constant, and it has no constant leaves.

Lemma 4.6. For every realisation of `π`:

(a) `G_π` is Boolean-equivalent to `F|_π`, and `(F|_π)(y) ≤_I G_π(y)` for all `y ∈ K₃^k`;
(b) if `F` is a hazard-free formula for `f ◇ g`, then `G_π` is a hazard-free formula for `f^{(c)}`, so `s(G_π) ≥ L_hf(f)`; if `F` computes `f ◇ g`, then `G_π` computes `f^{(c)}`, so `s(G_π) ≥ L(f)`;
(c) `s(G_π) ≤ (d + 1) · #{gates p = A op B of F at which birth(A, B) occurs} + 1[F|_π is a literal]`.

Proof. (a) Boolean equivalence is clear. Each replaced subformula moves up in `≤_I` by Fact 2.2; the replaced subformulas are pairwise non-nested; so `F|_π ≤_I G_π` by context monotonicity (Lemma R), and constant propagation is `=_3`.

(b) By Lemma 4.4, `F|_π` is a hazard-free formula for `f^{(c)}`, respectively computes `f^{(c)}`. In the hazard-free case apply Lemma R to `F|_π ≤_I G_π`. Then use Fact 2.4.

(c) If `r` is simple this is immediate. Let `r` be complex. Let `b_0`, `b_1` be the numbers of nodes of `𝒯` with exactly `0`, `1` complex children. A node of `𝒯` with no complex child has two simple children. If one of them were a constant, or both were literals of the same variable, the node itself would be a constant or a literal, hence simple. So both children are literals of different variables: `birth` occurs at this node, and it contributes at most `2` literal leaves. A node of `𝒯` with one complex child contributes at most `1` literal leaf, and, descending inside `𝒯` through complex children, it is a proper ancestor of a node counted by `b_0`. A node counted by `b_0` is an internal gate of `F`, so it has at most `d − 1` proper ancestors. Hence `b_1 ≤ (d − 1)b_0` and

`s(G_π) ≤ 2b_0 + b_1 ≤ (d + 1)b_0`. ∎

Proof of Theorem A′. Take expectations in Lemma 4.6(c). By Lemma 4.5(b), for a gate `p = A op B` with `s_p = s_A + s_B` literal leaves below it, `Pr[birth(A, B)] ≤ s_p / (2λ²)`. Each literal leaf has at most `d` gates above it, so `Σ_p s_p ≤ d · s`. By Lemma 4.5(a), `Pr[F|_π is a literal] ≤ √s / λ`. Hence

`E_π[s(G_π)] ≤ (d + 1) · d · s / (2λ²) + √s / λ`.

The properties of `G_π` are Lemma 4.6(a). ∎

Proof of Theorem A. Let `f` be neither constant nor a literal. Then `f ◇ g` depends on at least two blocks, so `d ≥ 1`; and for every realisation of `π`, `F|_π` computes `f^{(c)}`, which is neither constant nor a literal, so the root is complex and the last term in Lemma 4.6(c) vanishes. By Lemma 4.6(b), `L(f) ≤ s(G_π)` for every `π` (respectively `L_hf(f) ≤ s(G_π)` in the hazard-free case). Taking expectations as above gives `L(f) ≤ d(d+1)s / (2λ²)`, respectively `L_hf(f) ≤ d(d+1)s / (2λ²)`. ∎

### 4.6 Balancing and arithmetic

Proof of Theorems K1 and K2. We write the hazard-free case; the case of `L` is the same with `L` in place of `L_hf` throughout. Let `f`, `g` be non-constant. Take `Γ` attaining the maximum in the definition of `ADV_+(g)`, scaled so that `max_j ‖Γ ∘ D_j‖ = 1`; then `λ = ADV_+(g) ≥ 1`. Let `S = L_hf(f ◇ g) ≥ 1` and `T = L_hf(f) · ADV_+(g)² ≥ 1`.

Case 1: `f` is a literal. Then `L_hf(f) = 1` and `f ◇ g` is `g(x_i)` or its negation for some block `i ∈ [k]`, so by Corollary 4.2, `T = ADV_+(g)² ≤ L_hf(g) = L_hf(f ◇ g) = S`. Hence `T ≤ S < S · 2^{C√log₂(S+1)}` for every `C > 0`.

Case 2: `f` is neither constant nor a literal. Apply Lemma 2.5 to a minimal hazard-free formula for `f ◇ g` (without constant leaves). We get a formula `F` that is `=_3` to it, hence a hazard-free formula for `f ◇ g`, with `s(F) ≤ S · 2^{C_0√log₂(S+1)}` and `d(F) ≤ 2^{C_0√log₂(S+1)}`. (For `L`, start from a minimal formula computing `f ◇ g`; the balanced formula is Boolean-equivalent to it.) By Theorem A and `d(d+1)/2 ≤ d²` for `d ≥ 1`,

`L_hf(f) · λ² ≤ d(F)² · s(F) ≤ S · 2^{3C_0√log₂(S+1)}`.

So `T ≤ S · 2^{C√log₂(S+1)}` with `C = 3C_0`.

The lower bound. If `S ≥ T`, then `S > T / 2^{C√log₂(T+1)}` trivially. If `S < T`, then `log₂(S+1) < log₂(T+1)`, so `T ≤ S · 2^{C√log₂(S+1)} < S · 2^{C√log₂(T+1)}`, i.e. `S > T / 2^{C√log₂(T+1)}`. ∎

## 5. Comparison with known results

### 5.1 Theorem 8.1 of Filmus, Meir and Tal

Notation. In [FMT23] the outer function is `f : {0,1}^m → {0,1}` and the inner function is `g : {0,1}^n → {0,1}`. So the `m` in the quotations below is our `k`.

[FMT23, Definition 7.3]: "We define the soft-adversary bound of f, which we denote Adv_s, to be the maximum of the quantity sqrt( min_{a∈supp(a), i∈[n]} 1/Pr[a_i ≠ b_i | a = a] · min_{b∈supp(b), i∈[n]} 1/Pr[a_i ≠ b_i | b = b] ) over all distributions (a, b) supported on f^{-1}(1) × f^{-1}(0)."

[FMT23, Theorem 8.1]: "Let f : {0,1}^m → {0,1} and g : {0,1}^n → {0,1} be non-constant Boolean functions. Then, L(f ⋄ g)^{1+O(1/√log L(f⋄g))} ≥ (1/O(m⁴)) · L(f) · Adv_s²(g)."

[FMT23, Remark 3.14]: "Note that Theorem 3.12 loses a factor of m⁴ compared to Theorem 3.6. While this loss might be large in general, it will be of no importance in our applications. The factor m⁴ can be improved to m² in our actual applications, as discussed in Section 5.1. The following example shows that the loss of a factor of at least m² is necessary for Theorem 3.12."

Theorem K2 differs from Theorem 8.1, as stated, in two points.

(i) The measure of the inner function. `Adv_s(g) ≤ ADV_+(g)` for every non-constant `g` (Proposition 5.1 below; [FMT23, Remark 7.7] notes that the strong quantum adversary bound subsumes the soft version). The inequality can be strict (Section 5.2).

(ii) The factor in the number of outer variables. Theorem 8.1 is stated with the factor `1/O(k⁴)`; by the remark of the authors quoted above (and [FMT23, Remark 5.3] for the projections of their Section 8.1) it holds with `1/O(k²)`, and we compare with this more favourable form. Theorem K2 has no factor in `k`. The exponent `1 + O(1/√log L(f ◇ g))` in Theorem 8.1 and the factor `2^{C√log₂(S′+1)}` in Theorem K2 are of the same type; both come from balancing. Consequently the inequality `T′ ≤ S′ · 2^{C√log₂(S′+1)}` of Theorem K2, together with `Adv_s ≤ ADV_+`, implies an inequality of the form stated in Theorem 8.1.

Where the factor arises in [FMT23], and why it does not arise here. The proof of Theorem 8.1 joins `k` independent copies of the `(1/Adv_s(g))`-hiding projection of [FMT23, Lemma 7.6] and applies the shrinkage theorem for general `q`-hiding projections ([FMT23, Theorem 3.12]: "Let φ be a formula of size s and depth d, and let π be a q-hiding projection. Then E[L(φ|π)] = O(m⁴·q²·d²·s + m²·q·√s)."). That theorem is proved by converting a `q`-hiding projection into a `q′`-fixing projection with `q′ = 4m²q` ([FMT23, Lemma 5.1]; `4mq` for the projections of their Section 8.1 by [FMT23, Remark 5.3]), by composing with a random restriction of the new variables, and `q′` enters squared. In the present proof the projection is not treated as a general hiding projection. The block structure is used twice: a literal `x_{i,j}` picks up only the `i`-th summand of `W` (Lemma 4.1, step 2), and the sum over pairs of blocks is bounded by an inner product (Lemma 4.5(b)). The example in [FMT23, Remark 3.14], which shows that a loss of `m²` is necessary for general hiding projections, concerns a projection in which every input variable can be mapped to every new variable; it is not a product of independent projections of disjoint blocks. A finite instance: let `N = 32`, let `F` be the balanced formula for `Parity_N` (`s = 1024`, `d = 10`), and let `π` be the random projection of [FMT23, Example 3.11] with `n = N` and `m = k = 16`: "the projection π chooses m distinct indices i_1, …, i_m ∈ [n] and m bits τ_1, …, τ_m ∈ {0, 1} uniformly at random, sets π(x_{i_j}) = y_j^{τ_j} for every j ∈ [m], and sets all the other variables x_i to random bits" (so `x_{i_j}` is mapped to `y_j` or to `ȳ_j` according to the bit `τ_j`). It is shown there that this is a `1/(n − m + 1)`-hiding projection; here `q = 1/(N − k + 1) = 1/17`. For every realisation, `F|_π` computes `XOR_16` or its negation, so `E[L(F|_π)] = L(XOR_16) = 256` (Khrapchenko's lower bound [Khr71] and the balanced formula), whereas `d(d+1)s q²/2 + √s · q = 56864/289 ≈ 196.76`. So the inequality of Theorem A′, with its constants and without a factor in the number of new variables, fails for this non-block `q`-hiding projection; that a factor of at least `m²` is necessary in general is [FMT23, Remark 3.14].

Proposition 5.1. For every non-constant `g`, `Adv_s(g) ≤ ADV_+(g)`.

Proof. Let `p` be a distribution on `g^{-1}(1) × g^{-1}(0)` with marginals `p_A`, `p_B`, and let `q_1 = max_{a, i} Pr[a_i ≠ b_i | a]`, `q_0 = max_{b, i} Pr[a_i ≠ b_i | b]`. Let `Γ` be the symmetric bipartite matrix with block `p(a, b)/√(p_A(a) p_B(b))`. Then `⟨√p_A, Γ √p_B⟩ = Σ p(a, b) = 1`, so `‖Γ‖ ≥ 1`; and by the Schur test with weights `√p_A`, `√p_B`, `‖Γ ∘ D_j‖ ≤ √(q_1 q_0)` for every `j`. Hence `ADV_+(g) ≥ 1/√(q_1 q_0)`. ∎

### 5.2 Functions with `Adv_s(g)² < ADV_+(g)²`

For `s ≥ 2` let `h_s(x_1, …, x_s, y_1, …, y_s) = (x_1 ∧ … ∧ x_s) ∨ (y_1 ∨ … ∨ y_s)` on `m = 2s` variables. It is a read-once monotone formula, so `L(h_s) = L_hf(h_s) = 2s`.

Proposition 5.2. `ADV_+(h_s)² = 2s = L(h_s)` and `Adv_s(h_s)² = s + 1 < 2s`.

Proof. Lower bound on `ADV_+`. Let `b_i = (1^s ⊕ e_i, 0^s)` for `i ∈ [s]` (zeros of `h_s`). Put weight `1` on the pairs `(1^s, 0^s) ↔ b_i` and `(1^s ⊕ e_i, e_j) ↔ b_i` for `i, j ∈ [s]`. Each `Γ ∘ D_t` is a partial matching, so its norm is `1`. The vector `v(b_i) = 1`, `v(1^s, 0^s) = s/λ`, `v(1^s ⊕ e_i, e_j) = 1/λ` satisfies `Γv = λv` with `λ = s/λ + s · (1/λ)`, i.e. `λ² = 2s`. So `ADV_+(h_s)² ≥ 2s`, and `ADV_+(h_s)² ≤ L(h_s) = 2s` by Corollary 4.2.

Upper bound on `Adv_s`. Let `p` be a distribution on `h_s^{-1}(1) × h_s^{-1}(0)`. If the support of `p_A` contains a point `a` with `a_{y_j} = 1` for some `j`, then, since `b_{y_j} = 0` for every zero `b`, `q_1 = 1`; and for every `b` in the support of `p_B`, choosing `i` with `b_{x_i} = 0`, `Pr[a_{x_i} = 1 | b] + Σ_{j=1}^s Pr[a_{y_j} = 1 | b] ≥ 1`, so `q_0 ≥ 1/(s+1)` and `1/(q_1 q_0) ≤ s + 1`. If the support of `p_A` is `{(1^s, 0^s)}`, then `q_0 = 1` and `q_1 ≥ 1/s`, so `1/(q_1 q_0) ≤ s`.

Lower bound on `Adv_s`. The distribution that puts mass `1/(s(s+1))` on each of the pairs `((1^s, 0^s), b_i)` and `((1^s ⊕ e_i, e_j), b_i)`, `i, j ∈ [s]`, has `q_1 = 1` and `q_0 = 1/(s+1)`: conditioned on `b_i`, the point `a` differs from `b_i` in the coordinate `x_i` with probability `1/(s+1)` and in each coordinate `y_j` with probability `1/(s+1)`. So `Adv_s(h_s)² ≥ s + 1`. ∎

Computed small cases (for `Adv_s`, a parametric family of linear programs: for fixed `(q_1, q_0)` the constraints are linear in `p`; for `ADV_+`, constructions and upper bounds): `Adv_s(h_s)² = 3, 4` and `ADV_+(h_s)² = 4, 6` for `s = 2, 3`, in agreement with Proposition 5.2; for `g = x_1 ∧ (x_2 ∨ x_3)`, `Adv_s² = 2 < 3 = ADV_+² = L`; for `x_1 ∧ OR_{m−1}` with `m = 3, 4, 5`, `Adv_s² = 2, 3, 4` and `ADV_+² = 3, 4, 5`; for `Exact1_3`, `Adv_s² = 6` (computed) and `ADV_+² ≥ 7`. For the last bound, the matrix with weight `1` on the edges of the 3-cube between `g^{-1}(1)` and `g^{-1}(0) \ {111}` has `max_j ‖Γ ∘ D_j‖ = 1` (each `Γ ∘ D_j` consists of three pairwise disjoint edges) and `‖Γ‖² = 7` (the symmetric eigenvector gives `λ² = 3 + 4`).

So Theorem K2 applies with the full value `L(g)` to inner functions such as `h_s`, for which the bound with `Adv_s²` is smaller by the factor `2s/(s+1)`, which tends to `2`.

Other values used as examples: `ADV_+(XOR_m) = m` (the adjacency matrix of the `m`-cube is `m`-regular and each `Γ ∘ D_j` is a perfect matching; the upper bound is Fact 2.6(c)); `ADV_+(AND_m) = √m` (the star between `1^m` and the `m` points of weight `m − 1` has `‖Γ‖ = √m` and `‖Γ ∘ D_j‖ = 1`; the upper bound is Corollary 4.2 with `L(AND_m) = m`); `ADV_+(Maj_m)² = (⌊m/2⌋ + 1) · ⌈m/2⌉` for every `m ≥ 1`, where `Maj_m(x) = 1` if and only if more than `m/2` of the inputs are `1`. Indeed, with `θ = ⌊m/2⌋ + 1`, let `Γ` be the matrix of the cube edges between the points of weight `θ − 1` and the points of weight `θ`. Every point of weight `θ` has `θ` neighbours and every point of weight `θ − 1` has `m − θ + 1` neighbours, so `‖Γ‖ = √(θ(m − θ + 1))` (the all-ones vectors on the two sides give the lower bound, and the Schur test the upper bound), and each `Γ ∘ D_j` is a matching. The upper bound is Fact 2.6(c) with `C_1 = θ` and `C_0 = m − θ + 1`. In particular `m²/4 ≤ ADV_+(Maj_m)² ≤ m²`, and `ADV_+(Maj_3) = 2`, while `L(Maj_3) = L_hf(Maj_3) = 5`.

### 5.3 Inner functions `XOR_m` and `Maj_m`; other known statements

- Inner `XOR_m`, standard formulas. Here the composition is known up to a constant factor. [Tal14, Section 7]: "The next lemma shows that the size of h ◦ ⊕m, where ⊕m is the parity function on m variables, is equal, up to a constant factor, to the product of the formula sizes of h and ⊕m. Lemma 7.1. For any h : {0,1}^r → {0,1}, let f = h ◦ ⊕m, then L(f) = Θ(L(h) · L(⊕m)) = Θ(L(h) · m²)" (quoted from the revised ECCC version; the same statement is [Tal16, Theorem 2.6]). The proof uses a random restriction that keeps one variable in each block. See also [FMT23, Section 1.1.1]: "Håstad's result [23] and its improvement [56] show that the conjecture holds when the inner function g is the Parity function and the outer function f is any function." (these are [Hås98], [Tal14]). By a different method, Dinur and Meir [DM18, Theorem 3.1], as quoted in [LS25, Theorem 7.3]: "Let f : {0,1}^k → {0,1} be a non-constant Boolean function. Then: size_F(f ⋄ XOR_m) ≥ size_F(f) · size_F(XOR_m) / 2^{Õ(√(k + log m))}". Theorem K2 with `g = XOR_m` gives `L(f ◇ XOR_m) ≥ L(f) · m² / 2^{C√log₂(L(f)m²+1)}`. So for the inner function `XOR_m` and standard formulas the known theorem, with a constant loss, is stronger than Theorem K2, and Theorem K2 adds nothing in this case.
- Inner `Maj_m`, standard formulas. Gál, Tal and Trejo Nuñez [GTT19, Theorem 3.1]: "Let b, m ∈ N and h ∈ B_b be non-constant. Then, L(h ◦ Maj_m) ≥ L(h) · m² / polylog(b · m)"; here `B_b` is the set of Boolean functions on `b` bits, so `b` is the number of variables of `h`. Since `ADV_+(Maj_m)² ≤ m²` (Fact 2.6(c); the exact value is in Section 5.2), the bound of Theorem K2 is at most `L(h) · m² / 2^{C√log₂(T′+1)}` with `T′ ≥ L(h) · m²/4`. A function `h` that depends on all its `b` variables has `L(h) ≥ b`, so the loss `polylog(b · m)` is at most polylogarithmic in `L(h) · m`, while `2^{C√log₂(T′+1)}` grows faster than every power of `log(L(h) · m)`. (If `h` does not depend on all its variables, apply [GTT19] to `h` as a function of the variables it depends on.) So for the inner function `Maj_m` and standard formulas the known theorem is asymptotically stronger than Theorem K2, as for `XOR_m`.
- Inner `Maj_m`, hazard-free formulas. From [GTT19] and `L_hf ≥ L` one gets a lower bound on `L_hf(f ◇ Maj_m)` of the form `L(f) · m² / polylog`, in which the outer function is measured by `L(f)`. Theorem K1 gives `L_hf(f ◇ Maj_m) ≥ T / 2^{C√log₂(T+1)}` with `T = L_hf(f) · ADV_+(Maj_m)² ≥ L_hf(f) · m²/4`, in which the outer function is measured by `L_hf(f)` and the loss is larger.
- Outer function measured by the adversary bound. From `L ≥ ADV_+²` ([LLS06, Theorem 24]) and the composition property of the positive adversary bound ([HLŠ07, Theorem 12 and Corollary 14]) one gets `L(f ◇ g) ≥ ADV_+(f)² · ADV_+(g)²` without loss. For outer functions with `L(f)` of the order of `ADV_+(f)²` (for example `f = XOR_k`, where `ADV_+(f)² = k²` and `L(f) ≤ 4k²`) this known bound is of the same order as the bounds of Theorems K1 and K2 and has no loss factor.
- Hazard-free formulas. London Arazi and Shpilka [LS25] state two conjectures for all non-constant `f : {0,1}^n → {0,1}` and `g : {0,1}^m → {0,1}`. In the numbering of arXiv v3 these are Conjecture 1.28 ("Hazard-Free KRW conjecture"), `depth_F^u(f ⋄ g) ≈ depth_F^u(f) + depth_F^u(g)`, and Conjecture 1.29 ("Hazard-free strong KRW conjecture"), `size_F^u(f ⋄ g) ≈ size_F^u(f) · size_F^u(g)`, with the footnote "We use ≈ instead of ≥ as we can allow a less exact inequality". In the journal version the same two conjectures are Conjectures 1.30 and 1.31; Conjecture 1.30 of arXiv v3 is a different conjecture (the monotone KRW conjecture), so below the numbers always refer to arXiv v3. [LS25] prove depth lower bounds for compositions with monotone outer functions by rank arguments. The relation of Theorem K1 to Conjecture 1.29 is as follows (recall `L_hf = size_F^u` for non-constant functions). Theorem K1 has `ADV_+(g)²` where the conjecture has `size_F^u(g)`, and `ADV_+(g)² ≤ min(L(g), m²) ≤ size_F^u(g)` (Corollary 4.2, Fact 2.6(c)). So for general inner functions Theorem K1 is a different, weaker inequality, and Conjecture 1.29 does not follow; for example, for `g = PERM_r` on `m = r²` variables, `ADV_+(g)² ≤ m²` while `size_F^u(g) ≥ 2^{Ω(√m)}` (Section 6(v)). For inner functions with `ADV_+(g)² ≥ size_F^u(g) / 2^{c_1√log₂(size_F^u(g)+1)}` for a constant `c_1` (for example `XOR_m`, `AND_m` and `h_s`, for which `ADV_+(g)² ≥ size_F^u(g)/4`), Remark 3.1 gives, for every non-constant `f`, `size_F^u(f ⋄ g) ≥ size_F^u(f) · size_F^u(g) / 2^{(C + c_1)√(log₂(size_F^u(f)+1) + log₂(size_F^u(g)+1))}`. This is a lower bound of the shape of Conjecture 1.29 for these inner functions, with the loss factor shown; whether a loss of this size is within the meaning of `≈` in [LS25] is not addressed here. Nothing is claimed about Conjecture 1.28. For the inner function `XOR_m`, see [HFX] and Section 8.

### 5.4 Range of the literature search

Searched. (a) [FMT23] in full (arXiv v3, which matches the journal typesetting); [LLS06] (arXiv v2), [HLŠ07] (arXiv v1 and v2), [Amb06] (arXiv v4) and a survey of the general adversary bound; [GTT19]; [LS25] (arXiv v3, and Sections 1.4 and 7 of the journal version); [IKS23] (arXiv v2 and the ITCS version); [Tal14, Section 7] and [Tal16, Sections 2.1 and 4.3]. (b) The citing papers of [FMT23], [DM18], [GTT19], [LS25], [IKS23], [LLS06] and of the STOC 2017 paper of Tal on formula lower bounds via the quantum method, as listed by two citation indices (in particular [Mei23]). (c) The titles, and the excerpts of the abstracts shown in the yearly listings, of all ECCC reports of 2021–2026 (1361 reports). (d) Keyword searches of titles and abstracts on arXiv for 2024–2026. (e) Keyword searches in one repository of preprints outside arXiv and general web searches, including searches for short reports from 2026. Within this range we found no statement of the form of Theorem K1 or K2, no paper after [FMT23] that improves or extends the formula size composition bound with the inner function measured by an adversary-type quantity, no lower bound on hazard-free formula size of compositions other than the depth bounds of [LS25], and no passage in which the extension of [FMT23, Theorem 8.1] to the positive-weight adversary bound, or the removal of the factor in the number of outer variables, is posed as a question.

Not searched. The lists of citing papers in Google Scholar; the full abstracts and texts of the ECCC reports (full abstracts were opened for three reports only), and ECCC before 2021; full texts on arXiv, and the complete list of cs.CC titles for 2024–2026; the tables of contents of conference proceedings for 2024–2026; theses, lecture notes and authors' pages; the texts of the hits in the preprint repository (one record has been withdrawn and could not be read); the original paper of Špalek and Szegedy on adversary bounds; the conference version of [HLŠ07]; the full texts of [DM18], of the journal version of [Hås98], and of the conference version of [Tal14]. Until this range is covered, the statement "we are not aware of a published statement of this form" is provisional.

## 6. Sanity checks

(i) The universal upper bound. By Corollary 4.2, `T′ ≤ L(f) · L(g)` and `T ≤ L_hf(f) · L_hf(g)`. So the lower bounds of Theorems K2 and K1, which are smaller than `T′`, `T`, never exceed the upper bounds `L(f ◇ g) ≤ L(f) · L(g)` and `L_hf(f ◇ g) ≤ L_hf(f) · L_hf(g)`.

(ii) `f = XOR_k`, `g = XOR_m`. `XOR_k ◇ XOR_m = XOR_{km}`, and `L(XOR_n) = L_hf(XOR_n)` lies between `n²` and `4n²`. So `T′ ≤ 4k²m² ≤ 4 · L(XOR_{km})`: no contradiction. For Theorem A with `k = 2^a ≥ 2`, `m = 2^b`, and the balanced formula (`s = k²m²`, `d = 2(a + b) ≥ 2`): `k² ≤ [d(d+1)/2] · k²`. If the right side of Theorem A were `s/(2λ²)`, without the factor `d(d+1)`, it would read `4 ≤ 2` at `k = 2`, `m = 1`.

(iii) `g = AND_m`, `f = OR_k`. `OR_k ◇ AND_m` is a read-once formula on `km` variables, so `L = L_hf = km`, and `T = T′ = k · m`.

(iv) Monotone outer and inner functions. For monotone `f`, `L_hf(f)` equals the monotone formula size `L_+(f)` (known: [IKLLMS19] for circuits, [Juk21]; see also [HFX]). If `g` is monotone as well, for example `g = AND_m` with `ADV_+(g)² = m = L_hf(g)`, then Theorem K1 gives `L_+(f ◇ AND_m) ≥ L_+(f) · m / 2^{C√log₂(T+1)}`, which agrees up to the loss with the upper bound `L_+(f) · m`.

(v) A function with `L_hf` much larger than `L`. For `PERM_r` on `k = r²` variables (accepting exactly the permutation matrices), `L(PERM_r) ≤ 2k^{3/2}` while `L_hf(PERM_r) ≥ 2^{Ω(√k)}` (by the monotone depth lower bound for matching [RW92], applied to the upward closure of `PERM_r`; see [Juk21] and [HFX]). Theorem K1 gives `L_hf(PERM_r ◇ g) ≥ T / 2^{C√log₂(T+1)}` with `T ≥ 2^{Ω(√k)} · ADV_+(g)²`. The loss is smaller than every positive power of `T`, so this is not reachable by the trivial transfer `L_hf ≥ L` (as `L(PERM_r ◇ g) ≤ 2k^{3/2} · L(g)`), and it stays below the universal upper bound.

(vi) `m = 1`. Then `ADV_+(g) = 1` and `S = L_hf(f)`; Theorem A applied to a minimal formula reads `L_hf(f) ≤ d(d+1) · L_hf(f)/2`, true for `d ≥ 1`, with equality possible for `d = 1` (Remark 3.2).

(vii) `g = Maj_3`, `f = Maj_3`: with the 25-leaf, depth-6 formula obtained by composing 5-leaf formulas, Theorem A reads `5 ≤ 6 · 7 · 25 / (2 · 4) = 131.25`.

(viii) An inner function with a shortcut. For `g = x_1 ∨ XOR_{m−1}(x_2, …, x_m)` an adversary matrix supported on the subcube `x_1 = 0` gives `ADV_+(g) ≥ m − 1`. This is consistent: fixing variable 1 of every block to `0` turns `f ◇ g` into `f ◇ XOR_{m−1}`.

(ix) Small cases by computer. For `k = m = 2` and all `14 × 14` pairs of non-constant `f`, `g`, the maximum of `L(f) · ADV_+(g)² / L(f ◇ g)` is `1`, so even the inequality without the loss factor has no violation in this range (`verify.py` recomputes this, with exact formula sizes from an exhaustive search under `--deep`). Further randomized and exhaustive small-case checks of Lemma 4.1, Lemma 4.4, Lemma 4.5, Lemma 4.6 and Theorem A found no violation; the ratio of `Pr[birth]` to the bound `⟨M_A w, M_B w⟩/λ²` attains `1.0000`. These computations cover only small `k`, `m` and say nothing about the constant `C`.

## 7. Limits

What this note does not claim, and where the argument stops.

- The cubic barrier. Since `ADV_+(g) ≤ m` (Fact 2.6(c)), `T′ ≤ L(f) · m²`. Combined with Andreev's argument the theorems cannot give formula lower bounds beyond cubic. This is the limit stated in [FMT23, Remark 8.6]: "We note that our methods cannot prove formula lower bounds that are better than cubic. As explained in Remark 7.8, it holds that Adv²_s(f) ≤ n². Thus, one cannot expect to obtain a lower bound that is better than cubic by combining these measures with Andreev's argument."
- The inner function is measured by `ADV_+(g)²`, not by `L(g)` or `L_hf(g)`. The KRW conjecture for arbitrary inner functions, and its hazard-free form in [LS25], do not follow. The bound is close to the composition upper bound only for inner functions with `ADV_+(g)²` close to `L(g)`, respectively `L_hf(g)` (for example `XOR_m`, `AND_m`, `OR_m`, `h_s`).
- Signed adversary matrices. The proof does not extend to the general (negative-weight) adversary bound of [HLŠ07] or to `maxPI` of [LLS06]. Lemma 4.1 holds for every real symmetric `Γ` with zero diagonal, but non-negativity is needed in two places. It is used in Lemma 4.3 and in the definition of the chain: with a signed `Γ` the construction of Section 4.2 does not in general give a probability distribution `ν`. And it is used in the step of Lemma 4.5(b) that adds the diagonal terms `i = j`: for a normalised signed matrix on `XOR_3` (weight `+1` at Hamming distance 1, `−1` at distance 3) the off-diagonal sum exceeds the full inner product in computed examples.
- Circuits. The statements are about formulas (trees). For circuits with unbounded fan-out, `C(f ◇ g) ≤ C(f) + k · C(g)`, so a product lower bound is false. The tree structure is used in Lemma 4.1 (a shared gate would be charged once per path) and in the count `Σ_p s_p ≤ d · s` of Section 4.5.
- General hiding projections. The absence of a factor in the number of new variables is specific to products of independent projections of disjoint blocks. For general `q`-hiding projections a factor of at least `m²` (in the notation of [FMT23]) is necessary by [FMT23, Remark 3.14]; a finite instance in which the inequality of Theorem A′ fails is in Section 5.1.
- Inner `XOR_m` and `Maj_m`. For standard formulas and the inner function `XOR_m`, the known statement [Tal14, Lemma 7.1] has a constant loss and is stronger than Theorem K2; for the inner function `Maj_m`, the known statement [GTT19, Theorem 3.1] is asymptotically stronger (Section 5.3).
- Projections along pairs with equal values of `g` do not commute with the hazard-free extension (Section 4.3). The saturation argument of Lemma 4.4(b) also uses that `g` has a two-element range.
- The constant obtained is `C = 9` (Remark 3.3). What a constant of this size means for concrete parameters has not been examined, and nothing is claimed for parameters of practical size.
- No priority claim is made, and the literature search has the stated range (Section 5.4). The extension proved here is not posed as a question in [FMT23] or in the citing papers we read.


## 8. Relation to the note on composition with parity

The note [HFX] treats the inner function `XOR_m` for hazard-free formulas. It contains a composition bound proved without external theorems, whose loss factor `2^{C_P√(k + log₂(m+1))}` depends on the number `k` of outer variables (`C_P` an absolute constant, not the constant `C` of this note), and a composition bound with a polylogarithmic loss factor `(log₂ 2k)² (log₂ 2m)^{3/2}/c` that relies on Håstad's shrinkage theorem [Hås98, Theorem 7.1].

Since `ADV_+(XOR_m) = m`, Theorem K1 with `g = XOR_m` reads

`L_hf(f ◇ XOR_m) ≥ L_hf(f) · m² / 2^{C√log₂(L_hf(f) · m² + 1)}`.

Its loss is a function of the product `L_hf(f) · m²`. The proofs differ: [HFX] uses `q`-fixing random restrictions and conditional probabilities, and a factor depending on `k` appears there before it is absorbed into the loss; the present proof uses Perron weights and operator norms, and no factor in `k` appears. Lemma R and the three-valued balancing are the same in both notes.

(a) Theorem K1 with `g = XOR_m` contains the first bound of [HFX], up to the value of the constant. For every non-constant `f` on `k` variables, the disjunction of all prime implicants is a hazard-free formula (a classical fact; see [HFX]), so `L_hf(f) ≤ k · 3^k`. Hence, with `T = L_hf(f) · m²`,

`log₂(T+1) ≤ log₂(2 · k · 3^k · m²) = 1 + log₂ k + k log₂ 3 + 2 log₂ m ≤ 2.6 · (k + log₂(m+1))`,

using `1 + log₂ k ≤ k` for `k ≥ 1`. So `√log₂(T+1) ≤ 1.62 · √(k + log₂(m+1))`, and Theorem K1 gives a bound of the same form with the constant `1.62 · C`.

(b) The first bound of [HFX] does not contain Theorem K1 with `g = XOR_m`. For outer functions with `L_hf(f)` polynomial in `k` (for example `f = XOR_k`, or monotone `f` with small monotone formula size) the loss in Theorem K1 is `2^{O(√(log k + log m))}`, while the loss in that bound is `2^{C_P√(k + log₂(m+1))}`.

(c) The second bound of [HFX] and Theorem K1 are independent. For the inner function `XOR_m` the polylogarithmic loss is asymptotically the smaller one: `2^{C√log₂(T+1)}` grows faster than every power of `log T`, and when `f` depends on all `k` variables, `L_hf(f) ≥ k`, so `log T ≥ log k + 2 log m`. So Theorem K1 does not contain that bound. In the other direction, that bound concerns the inner function `XOR_m` only, and relies on an external theorem; it does not contain Theorem K1 for other inner functions. Since no values of the constants are compared, nothing is said here about a finite range of parameters.

## 9. Formalization status

There is no Lean formalization; the proofs are on paper only. The script `verify.py` checks small instances (Section 6(ix) and the examples of Sections 5.1–5.2), not the theorems.

## References

Theorem numbers refer to the version named in the entry.

- [Amb06] A. Ambainis. Polynomial degree vs. quantum query complexity. Journal of Computer and System Sciences 72(2) (2006), 220–238. Preliminary version: FOCS 2003. arXiv:quant-ph/0305028.
- [BB94] M. L. Bonet, S. R. Buss. Size-depth tradeoffs for Boolean formulae. Information Processing Letters 49(3) (1994), 151–155. doi:10.1016/0020-0190(94)90093-0.
- [DM18] I. Dinur, O. Meir. Toward the KRW composition conjecture: cubic formula lower bounds via communication complexity. Computational Complexity 27(3) (2018), 375–462. doi:10.1007/s00037-017-0159-x. (Quoted through [LS25, Theorem 7.3].)
- [FMT23] Y. Filmus, O. Meir, A. Tal. Shrinkage under random projections, and cubic formula lower bounds for AC0. Theory of Computing 19(7) (2023), 1–51. doi:10.4086/toc.2023.v019a007. arXiv:2012.02210 (quotations from v3).
- [GTT19] A. Gál, A. Tal, A. Trejo Nuñez. Cubic formula size lower bounds based on compositions with majority. ITCS 2019, LIPIcs 124, Article 35, pp. 35:1–35:13. doi:10.4230/LIPIcs.ITCS.2019.35.
- [Hås98] J. Håstad. The shrinkage exponent of de Morgan formulas is 2. SIAM Journal on Computing 27(1) (1998), 48–64. doi:10.1137/S0097539794261556. (Theorem numbers refer to the author's version.)
- [HFX] Y. Obuchi. Shrinkage of hazard-free De Morgan formulas, and composition with parity. Research note, 2026. Zenodo, doi 10.5281/zenodo.24968881. https://github.com/ObuchiYuki/hazard-free-xor-composition
- [HLŠ07] P. Høyer, T. Lee, R. Špalek. Negative weights make adversaries stronger. STOC 2007, pp. 526–535. doi:10.1145/1250790.1250867. arXiv:quant-ph/0611054v2 (numbering refers to this version; it differs in arXiv v1).
- [IKLLMS19] C. Ikenmeyer, B. Komarath, C. Lenzen, V. Lysikov, A. Mokhov, K. Sreenivasaiah. On the complexity of hazard-free circuits. Journal of the ACM 66(4) (2019), 1–20. doi:10.1145/3320123. Preliminary version: STOC 2018, pp. 878–889.
- [IKS23] C. Ikenmeyer, B. Komarath, N. Saurabh. Karchmer–Wigderson games for hazard-free computation. ITCS 2023, LIPIcs 251, Article 74. doi:10.4230/LIPIcs.ITCS.2023.74.
- [Juk21] S. Jukna. Notes on hazard-free circuits. SIAM Journal on Discrete Mathematics 35(2) (2021), 770–787. doi:10.1137/20M1355240. arXiv:2012.10976.
- [Khr71] V. M. Khrapchenko. Complexity of the realization of a linear function in the class of Π-circuits. Mat. Zametki 9(1) (1971), 35–40.
- [KRW95] M. Karchmer, R. Raz, A. Wigderson. Super-logarithmic depth lower bounds via the direct sum in communication complexity. Computational Complexity 5(3–4) (1995), 191–204. doi:10.1007/BF01206317. Preliminary version: Structure in Complexity Theory 1991, pp. 299–304.
- [LLS06] S. Laplante, T. Lee, M. Szegedy. The quantum adversary method and classical formula size lower bounds. Computational Complexity 15(2) (2006), 163–196. doi:10.1007/s00037-006-0212-7. Preliminary version: CCC 2005. arXiv:quant-ph/0501057v2 (numbering refers to this version, which agrees with the CCC version; in the journal version Theorem 24 is Theorem 4.5).
- [LS25] L. London Arazi, A. Shpilka. On the complexity of hazard-free formulas. ACM Transactions on Computation Theory 18(2), Article 17 (2026), 38 pp. doi:10.1145/3811821. arXiv:2411.09026v3 (Conjectures 1.28 and 1.29 and Theorem 7.3 are quoted from v3; in the journal version the two conjectures are Conjectures 1.30 and 1.31, and Conjecture 1.30 of v3 is a different conjecture).
- [Mei23] O. Meir. Toward better depth lower bounds: a KRW-like theorem for strong composition. FOCS 2023, pp. 1056–1081. doi:10.1109/FOCS57990.2023.00064. arXiv:2306.00615.
- [RW92] R. Raz, A. Wigderson. Monotone circuits for matching require linear depth. Journal of the ACM 39(3) (1992), 736–744. doi:10.1145/146637.146684.
- [Tal14] A. Tal. Shrinkage of De Morgan formulae by spectral techniques. ECCC TR14-048, Revision 1 (2016); Section 7 and Lemma 7.1 are quoted from this revision. Conference version: FOCS 2014, pp. 551–560. doi:10.1109/FOCS.2014.65.
- [Tal16] A. Tal. Computing requires larger formulas than approximating. ECCC TR16-179 (2016).
