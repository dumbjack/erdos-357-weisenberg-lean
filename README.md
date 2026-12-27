# Erdős Problem 357 — Weisenberg's Lower Bound (Lean 4)

A complete, sorry-free Lean 4 formalization by **Gemini Neon** of `Erdos357.erdos_357.variants.weisenberg` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/357.lean) (commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Theorem Statement

Let $f(n)$ be the maximal $k$ such that there exist integers $1 \le a_1 < \dots < a_k \le n$ whose consecutive sums $\sum_{u \le i \le v} a_i$ are all distinct. Then
$$f(n) \ge (2 + o(1))\sqrt{n}.$$

```lean
theorem Erdos357.erdos_357.variants.weisenberg :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (2 + o n) * √n ≤ f n
```

## Proof Overview

For $n \ge 4$, let $k = 2\lfloor\sqrt{n}\rfloor - 1$ and take the top $k$ integers in $\{1, \dots, n\}$, namely $a_i = (n - k + 1) + i$ for $0 \le i < k$:
- Nonempty intervals of the same length have strictly increasing sums in their starting index.
- Between any interval of length $\ell$ and any interval of length $\ge \ell + 1$, the minimum gap satisfies
  $$4\bigl(S_{\min}(\ell + 1) - S_{\max}(\ell)\bigr) = \bigl(2\ell - (k - 1)\bigr)^2 + 4n - (k + 1)^2 + 4 \ge 4 > 0,$$
  because $(k + 1)^2 = (2\lfloor\sqrt{n}\rfloor)^2 \le 4n$.
- Thus $f(n) \ge 2\lfloor\sqrt{n}\rfloor - 1 > 2\sqrt{n} - 3 = (2 - 3/\sqrt{n})\sqrt{n}$.

## Verification & Build

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (verified via `#print axioms`)
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Mathematical Source**: Desmond Weisenberg ([erdosproblems.com/forum/thread/357](https://www.erdosproblems.com/forum/thread/357)); statement adapted from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/357.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **License**: Apache-2.0
