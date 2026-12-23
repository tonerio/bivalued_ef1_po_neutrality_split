# Neutrality impossibility and recovery results for bi-valued deterministic DSIC, EF1 and PO allocation

**Author:** tonerio  
**License:** Apache-2.0  
**Toolchain:** Lean 4 `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## Overview

This standalone Lean 4 repository proves an **impossibility and several recovery results** on the
bi-valued indivisible-goods open problem of Bu and Tao (*Truthful and Almost Envy-Free Mechanism of Allocating Indivisible Goods: the Power of Randomness*, [arXiv:2407.13634v3](https://arxiv.org/abs/2407.13634), Sections 7 and 9): does
there exist a deterministic mechanism satisfying dominant-strategy incentive compatibility
(`Truthful`), envy-freeness up to one good (`EF1`), and Pareto optimality (`ParetoOptimal`) under
additive bi-valued valuations `{q, p}` (`0 < q < p`)?

Bu and Tao showed in Section 7.1 that Maximum Nash Welfare (MNW) fails truthfulness at
`n = 2, m = 6, q = 1, p = 2`, recovered `Truthful + EF1 + ex-ante PO` via randomization, and
conjectured general deterministic impossibility. The compared results are:

1. **`BivaluedEF1PO.utility_neutral_impossibility_n2_m4`** (neutrality obstruction):
   For `n = 2, m = 4` and every real `(q, p)` with `0 < q` and `2 * q < p` (`q / p < 1 / 2`),
   there is **no** deterministic mechanism satisfying `Truthful`, `EF1`, `ParetoOptimal`, and
   `UtilityNeutral` (realized utilities depending only on the demand-overlap counts
   `(|H_0 \ H_1|, |H_1 \ H_0|, |H_0 cap H_1|)`). The proof is a six-profile algebraic argument
   over `ℝ` that does not use Pareto optimality (the library lemma
   `utility_neutral_impossibility_n2_m4_no_po`, not a compared target, records this). So any
   rule whose realized utilities depend only on these counts fails at `m = 4` when `2q < p`.
2. **`BivaluedEF1PO.pair_split_swap_universal_n2_m4`** (universal non-neutral recovery at `m = 4`):
   An explicit item-identity-dependent Pair-Split + 1-for-1 Pareto-Swap deterministic mechanism on
   `n = 2, m = 4` simultaneously satisfies `Truthful`, `EF1`, and `ParetoOptimal` for **all** real
   `0 < q < p` (a single `(q, p)`-independent rule).
3. **`BivaluedEF1PO.serial_quota_universal_m_le_succ_n`** (general multi-agent universal recovery):
   For every `n >= 1` and `m <= n + 1`, lexicographic fixed-quota maximization with quotas
   `(1, ..., 1, 0, ..., 0)` (when `m <= n`) or `(1, ..., 1, 2)` (when `m = n + 1`) simultaneously
   satisfies `Truthful`, `EF1`, and `ParetoOptimal` for **all** real `0 < q < p`.
4. **`BivaluedEF1PO.balanced_high_ratio_recovery`** (utility-neutral high-ratio recovery):
   For `n = 2, m = 2 * k` (`k >= 1`), explicit balanced lexicographic allocation satisfies
   `Truthful`, `EF1`, `ParetoOptimal`, and `UtilityNeutral` whenever `(k - 1) * p <= k * q`. At
   `k = 2` (`m = 4`), together with item 1, `q / p = 1 / 2` is the exact threshold separating
   impossibility (`q / p < 1 / 2`) from utility-neutral recoverability (`q / p >= 1 / 2`).
   For `k >= 3` no matching impossibility is proved here.
5. **`BivaluedEF1PO.universal_balanced_n2_m6`** (universal non-neutral recovery at `n = 2, m = 6`):
   Directly answering the exact `(n = 2, m = 6)` setting where Bu and Tao proved MNW fails
   truthfulness, we exhibit an explicit agent-swap-symmetric balanced `(3, 3)` deterministic
   mechanism across all `4,096` valuation profiles together with its Taxation-Principle menu
   certificate, and verify purely in the Lean kernel (without `native_decide`) that this single
   `(q, p)`-independent mechanism satisfies `Truthful`, `EF1`, and `ParetoOptimal` for **all**
   real `0 < q < p`.

## Scope and open cases

This repository does not decide the general question. At general prices `0 < q < p` it leaves
open `n = 2` with `m = 5` or `m >= 7`, and `n >= 3` with `m >= n + 2`. A companion formalization,
[`bivalued_matroid_menu_rigidity`](https://github.com/tonerio/bivalued_matroid_menu_rigidity),
proves existence for every `m <= n + 2` by a different construction.

## Proof Architecture

- **`BivaluedEF1PO/Model.lean`**: Textbook model over `ℝ` (`Allocation`, `Profile`, `Mechanism`,
  `bundle`, `itemVal`, `bundleVal`, `agentUtil`, `EF1`, `ParetoOptimal`, `Truthful`,
  `DemandCounts`, `UtilityNeutral`), exact two-agent universal Pareto optimality characterization
  (`paretoOptimal_n2_of_comb`: `(H_0 \ H_1 subseteq A_0 /\ H_1 \ H_0 subseteq A_1) \/ A_0 subseteq H_0 \ H_1 \/ A_1 subseteq H_1 \ H_0`
  implies `ParetoOptimal` for all `0 < q < p`), and the universal balanced bridge theorem
  `universal_balanced_n2_of_comb`.
- **`BivaluedEF1PO/NeutralityImpossibility.lean`**: Self-contained six-profile algebraic proof over
  `ℝ`. Starting from `H = {0, 1, 2}` (where `EF1` forces a `(2, 1)` high-good split and assigns
  good `3` to the agent receiving one high good), agent symmetry, truthfulness on `({a, b}, H)`,
  utility neutrality across Venn type `(0, 1, 2)`, and truthfulness on `({a, c}, {a, c})`,
  `({a, c}, H)`, `({a, c}, {a, c, 3})`, and `(H, {a, c})` force `u_0 + u_1 >= 3p + 2q` at
  `(H, {a, c})`, contradicting the global welfare bound `u_0 + u_1 <= 3p + q`.
- **`BivaluedEF1PO/UniversalRecovery.lean`**:
  - `pair_split_swap_universal_n2_m4_proof`: pure boolean `B4` decision verification (`rfl`, zero
    `native_decide`) lifted to all `0 < q < p` via `universal_balanced_n2_of_comb`.
  - `balanced_high_ratio_recovery_proof`: constructive priority-ordered list slicing
    `L_U ++ L_W ++ L_Z ++ L_V` giving exact closed-form high counts depending only on `DemandCounts`.
  - `serial_quota_universal_m_le_succ_n_proof`: base-`(m + 1)` lexicographic maximization over
    `quotaSet n m`, proved Pareto optimal against all unbalanced allocations via an elementary
    finite bipartite augmenting-path exchange lemma (`matching_augment`).
- **`BivaluedEF1PO/UniversalN2M6.lean`**: Explicit `B3_20`-valued depth-6 decision trees and
  Taxation-Principle menus `M_0(r_1)` verified per-row via depth-6 balanced boolean trees
  (`allB6Tree`, pure kernel `rfl`, zero `native_decide`) plus agent-swap symmetry reduction for
  agent 1, lifted to all `0 < q < p` via `universal_balanced_n2_of_comb`.

## Verification

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true scripts/Audit.lean
for mod in BivaluedEF1PO.Model BivaluedEF1PO.NeutralityImpossibility BivaluedEF1PO.UniversalRecovery BivaluedEF1PO.UniversalN2M6 Solution; do
  lake env leanchecker "$mod"
done
./scripts/verify-comparator.sh --paranoid
```

All five named theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with zero
`native_decide`, zero custom axioms, and zero `sorry` outside the isolated specification
placeholders in `Challenge.lean`.
