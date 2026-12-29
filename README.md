> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-460-lean

Zero-import Lean 4.37.1 formalization of structural theorems for Erdos Problem #460 (greedy coprime shifts sequence).

## Problem Statement

For $n \ge 2$, let $a_0 = 0$ (when `includeZero = true`), $a_1 = 1$, and greedily pick the least $a_k > a_{k-1}$ with $a_k < n$ such that $\gcd(n - a_k, n - a_i) = 1$ for all previously selected $a_i$.

Erdos Problem #460 asks whether

$$\sum_{0 < a_i < n} \frac{1}{a_i} \to \infty$$

as $n \to \infty$. The full divergence conjecture remains open.

## Formalized Results (`Erdos460.lean`)

- **Toolchain:** Lean `4.37.1` (`-DautoImplicit=false`), zero imports (pure Lean core; no Mathlib or `Std`).
- **Axioms:** All `7/7` main theorems depend strictly on `[propext, Classical.choice, Quot.sound]`; both kernel sanity tests (`selected_six`, `selected_six_variant`) use `0` axioms. Zero `sorry`, zero custom axioms, zero `native_decide`.

Theorems:
1. `greedyPrefix_le`: every element of `greedyPrefix includeZero n t` is at most `t`.
2. `mem_greedyPrefix_of_rough`: every rough candidate `a` with `0 < a < n` is selected in both variants.
3. `n_sub_one_mem_selected`: for all `n >= 2`, `n - 1` is selected in both variants.
4. `prime_gt_half_forces_mem`: for every prime `p` with `n / 2 < p < n`, `n - p` is selected in both variants.
5. `selected_true_coprime_to_n`: every `a` in `selected true n` satisfies `Nat.gcd a n = 1` (via `selected_true_coprime_n_sub`).
6. `selected_pairwise_coprime`: distinct elements `a, b` in `selected includeZero n` satisfy `Nat.gcd (n - a) (n - b) = 1` for all `n >= 2`.
7. `selected_true_card_le_totient`: for all `n >= 2`, `(selected true n).length <= totient n`.
8. `selected_six` / `selected_six_variant`: kernel-decided sanity tests (`[5, 1]` and `[5, 3, 2, 1]`).

Note: header docstring line 22 of `Erdos460.lean` mentions `selected_true_nodup`; the exported theorem name is `selected_nodup`.

## Verify Locally

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos460.lean
sha256sum -c SHA256SUMS.txt
```

## License

MIT. Author: [@staccoverflow](https://x.com/staccoverflow).
