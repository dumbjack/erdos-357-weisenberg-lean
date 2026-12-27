/-
Copyright 2026 Hong Haomiao (formalized by Gemini Neon).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Formal Proof of Erdős Problem 357 — Weisenberg's Lower Bound

Formalized in Lean 4 by **Gemini Neon** (maintained by Hong Haomiao / `@dumbjack`)
for `Erdos357.erdos_357.variants.weisenberg` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/357.lean`, upstream commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Mathematical Overview

For any integer $n \ge 4$, set $k = 2\lfloor \sqrt{n} \rfloor - 1$ and consider the strictly
increasing sequence of the top $k$ integers in $\{1, \dots, n\}$:
$$a_i = (n - k + 1) + i \qquad (0 \le i < k).$$

Every nonempty order-connected subset $J \subseteq \mathrm{Fin}\, k$ is a closed interval
$[u, v]$ of length $\ell = v - u + 1 \ge 1$, with sum
$$\sum_{i=u}^v a_i = \ell(n - k + 1) + \frac{\ell(u + v)}{2}.$$

- The empty interval has sum $0$, whereas every nonempty interval has sum $\ge 1$.
- Two intervals of the same length $\ell$ have the same sum iff $u_1 + v_1 = u_2 + v_2$,
  which together with $v_1 - u_1 = v_2 - u_2$ forces $u_1 = u_2$ and $v_1 = v_2$.
- If $\ell_1 < \ell_2$, then $\ell_2 \ge \ell_1 + 1$, and twice the gap between the minimum
  possible sum of length $\ell_1 + 1$ and the maximum possible sum of length $\ell_1$ satisfies
  $$4\bigl(S_{\min}(\ell_1 + 1) - S_{\max}(\ell_1)\bigr)
    = \bigl(2\ell_1 - (k - 1)\bigr)^2 + 4n - (k + 1)^2 + 4 \ge 4 > 0,$$
  since $(k + 1)^2 = (2\lfloor\sqrt{n}\rfloor)^2 \le 4n$.

Hence all consecutive interval sums are distinct, so $f(n) \ge 2\lfloor\sqrt{n}\rfloor - 1 >
2\sqrt{n} - 3 = (2 - 3/\sqrt{n})\sqrt{n}$, with $o(n) = -3/\sqrt{n} = o(1)$.
-/

@[expose] public section

namespace Erdos357

open Filter Asymptotics

def HasDistinctSums {ι α : Type*} [Preorder ι] [AddCommMonoid α] (a : ι → α) : Prop :=
  {J : Finset ι | (J : Set ι).OrdConnected}.InjOn (fun J ↦ ∑ x ∈ J, a x)

/-- Let $f(n)$ be the maximal $k$ such that there exist integers $1 \le a_1 < \dotsc < a_k \le n$
such that all sums of the shape $\sum_{u \le i \le v} a_i$ are distinct. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n ∧ StrictMono a ∧ HasDistinctSums a}

private lemma ordConnected_eq_Icc {k : ℕ} {J : Finset (Fin k)} (hJ : (J : Set (Fin k)).OrdConnected)
    (hne : J.Nonempty) :
    J = Finset.Icc (J.min' hne) (J.max' hne) := by
  ext x
  simp only [Finset.mem_Icc]
  constructor
  · intro hx
    exact ⟨Finset.min'_le J x hx, Finset.le_max' J x hx⟩
  · rintro ⟨hmin, hmax⟩
    exact hJ.out (Finset.min'_mem J hne) (Finset.max'_mem J hne) ⟨hmin, hmax⟩

private lemma two_mul_sum_Icc_nat (u v : ℕ) (huv : u ≤ v) :
    2 * ∑ i ∈ Finset.Icc u v, i = (v + 1 - u) * (u + v) := by
  induction v, huv using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    have hmem : m + 1 ∉ Finset.Icc u m := by
      simp [Finset.mem_Icc]
    have hEq : Finset.Icc u (m + 1) = insert (m + 1) (Finset.Icc u m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hEq, Finset.sum_insert hmem, mul_add, ih]
    have hm1 : u ≤ m + 1 := by omega
    have hm2 : u ≤ m + 1 + 1 := by omega
    zify [hm, hm1, hm2]
    ring

private lemma two_mul_sum_topSeq {n k : ℕ} (hk : k ≤ n) (u v : Fin k) (huv : u ≤ v) :
    2 * ∑ x ∈ Finset.Icc u v, ((n - k + 1 : ℤ) + (x : ℤ)) =
      ((v.val + 1 - u.val : ℕ) : ℤ) * (2 * (n - k + 1 : ℤ) + (u.val : ℤ) + (v.val : ℤ)) := by
  have hsum_const : ∑ _x ∈ Finset.Icc u v, (n - k + 1 : ℤ) =
      ((v.val + 1 - u.val : ℕ) : ℤ) * (n - k + 1 : ℤ) := by
    rw [Finset.sum_const, Fin.card_Icc, nsmul_eq_mul]
  have hsum_val : ∑ x ∈ Finset.Icc u v, (x.val : ℤ) =
      ((∑ i ∈ Finset.Icc u.val v.val, i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨⟨i, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_Icc]
      exact ⟨hi.1, hi.2⟩
    · intro x _
      rfl
  rw [Finset.sum_add_distrib, hsum_const, hsum_val, mul_add]
  have hnat : 2 * ((∑ i ∈ Finset.Icc u.val v.val, i : ℕ) : ℤ) =
      (((v.val + 1 - u.val : ℕ) * (u.val + v.val) : ℕ) : ℤ) := by
    exact_mod_cast two_mul_sum_Icc_nat u.val v.val huv
  rw [hnat]
  push_cast
  have _ := hk
  ring

private lemma sum_topSeq_pos {n k : ℕ} (hk : k ≤ n) {J : Finset (Fin k)} (hne : J.Nonempty) :
    0 < ∑ x ∈ J, ((n - k + 1 : ℤ) + (x : ℤ)) := by
  apply Finset.sum_pos
  · intro x _
    omega
  · exact hne

private lemma topSeq_hasDistinctSums {n k : ℕ} (hk_le : k ≤ n) (hk_sq : (k + 1) ^ 2 ≤ 4 * n) :
    HasDistinctSums (fun x : Fin k ↦ (n - k + 1 : ℤ) + (x : ℤ)) := by
  intro J₁ hJ₁ J₂ hJ₂ hsum
  dsimp only [Set.mem_ofPred_eq] at hJ₁ hJ₂
  dsimp only at hsum
  by_cases h1 : J₁.Nonempty
  · by_cases h2 : J₂.Nonempty
    · rw [ordConnected_eq_Icc hJ₁ h1] at hsum ⊢
      rw [ordConnected_eq_Icc hJ₂ h2] at hsum ⊢
      set u₁ := J₁.min' h1
      set v₁ := J₁.max' h1
      set u₂ := J₂.min' h2
      set v₂ := J₂.max' h2
      have huv₁ : u₁ ≤ v₁ := Finset.min'_le J₁ v₁ (Finset.max'_mem J₁ h1)
      have huv₂ : u₂ ≤ v₂ := Finset.min'_le J₂ v₂ (Finset.max'_mem J₂ h2)
      have h2sum : 2 * ∑ x ∈ Finset.Icc u₁ v₁, ((n - k + 1 : ℤ) + (x : ℤ)) =
          2 * ∑ x ∈ Finset.Icc u₂ v₂, ((n - k + 1 : ℤ) + (x : ℤ)) := by
        rw [hsum]
      rw [two_mul_sum_topSeq hk_le u₁ v₁ huv₁, two_mul_sum_topSeq hk_le u₂ v₂ huv₂] at h2sum
      set l₁ : ℕ := v₁.val + 1 - u₁.val
      set l₂ : ℕ := v₂.val + 1 - u₂.val
      have hl₁_pos : 1 ≤ l₁ := by omega
      have hl₂_pos : 1 ≤ l₂ := by omega
      have hlen_lt_contra : ∀ (a b c d : Fin k), a ≤ b → c ≤ d →
          b.val + 1 - a.val < d.val + 1 - c.val →
          ((b.val + 1 - a.val : ℕ) : ℤ) * (2 * (n - k + 1 : ℤ) + (a.val : ℤ) + (b.val : ℤ)) ≠
          ((d.val + 1 - c.val : ℕ) : ℤ) * (2 * (n - k + 1 : ℤ) + (c.val : ℤ) + (d.val : ℤ)) := by
        intro a b c d hab hcd hlt heq
        set la : ℤ := ((b.val + 1 - a.val : ℕ) : ℤ)
        set ld : ℤ := ((d.val + 1 - c.val : ℕ) : ℤ)
        have hla_pos : 1 ≤ la := by omega
        have hld_ge : la + 1 ≤ ld := by omega
        have ha_ub : (a.val : ℤ) + (b.val : ℤ) ≤ 2 * (k : ℤ) - la - 1 := by
          have hb_lt : b.val < k := b.isLt
          have hba : (b.val : ℤ) - (a.val : ℤ) = la - 1 := by omega
          omega
        have hc_lb : ld - 1 ≤ (c.val : ℤ) + (d.val : ℤ) := by
          have hdc : (d.val : ℤ) - (c.val : ℤ) = ld - 1 := by omega
          omega
        have hLHS : la * (2 * (n - k + 1 : ℤ) + (a.val : ℤ) + (b.val : ℤ)) ≤
            la * (2 * (n : ℤ) - la + 1) := by
          have : 2 * (n - k + 1 : ℤ) + (a.val : ℤ) + (b.val : ℤ) ≤ 2 * (n : ℤ) - la + 1 := by
            linarith
          nlinarith
        have hRHS1 : ld * (2 * (n - k + 1 : ℤ) + (ld - 1)) ≤
            ld * (2 * (n - k + 1 : ℤ) + (c.val : ℤ) + (d.val : ℤ)) := by
          have : 2 * (n - k + 1 : ℤ) + (ld - 1) ≤
              2 * (n - k + 1 : ℤ) + (c.val : ℤ) + (d.val : ℤ) := by linarith
          nlinarith
        have hRHS2 : (la + 1) * (2 * (n - k + 1 : ℤ) + la) ≤
            ld * (2 * (n - k + 1 : ℤ) + (ld - 1)) := by
          have hnk : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by omega
          nlinarith
        have hgap : (la + 1) * (2 * (n - k + 1 : ℤ) + la) - la * (2 * (n : ℤ) - la + 1) > 0 := by
          have hsq : ((k : ℤ) + 1) ^ 2 ≤ 4 * (n : ℤ) := by exact_mod_cast hk_sq
          have hident : 2 * ((la + 1) * (2 * (n - k + 1 : ℤ) + la) - la * (2 * (n : ℤ) - la + 1)) =
              (2 * la - ((k : ℤ) - 1)) ^ 2 + (4 * (n : ℤ) - ((k : ℤ) + 1) ^ 2) + 4 := by
            ring
          nlinarith [sq_nonneg (2 * la - ((k : ℤ) - 1))]
        linarith
      rcases lt_trichotomy l₁ l₂ with hlt | heq_len | hgt
      · exact absurd h2sum (hlen_lt_contra u₁ v₁ u₂ v₂ huv₁ huv₂ hlt)
      · have hl_ne : ((l₁ : ℕ) : ℤ) ≠ 0 := by omega
        have hsum_uv : 2 * (n - k + 1 : ℤ) + (u₁.val : ℤ) + (v₁.val : ℤ) =
            2 * (n - k + 1 : ℤ) + (u₂.val : ℤ) + (v₂.val : ℤ) := by
          rw [heq_len] at h2sum
          exact mul_left_cancel₀ (by omega : ((l₂ : ℕ) : ℤ) ≠ 0) h2sum
        have hu_eq : u₁ = u₂ := Fin.ext (by omega)
        have hv_eq : v₁ = v₂ := Fin.ext (by omega)
        rw [hu_eq, hv_eq]
      · exact absurd h2sum.symm (hlen_lt_contra u₂ v₂ u₁ v₁ huv₂ huv₁ hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      subst h2
      simp only [Finset.sum_empty] at hsum
      have hpos := sum_topSeq_pos hk_le h1
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    subst h1
    by_cases h2 : J₂.Nonempty
    · simp only [Finset.sum_empty] at hsum
      have hpos := sum_topSeq_pos hk_le h2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h2
      exact h2.symm

private lemma bddAbove_f_set (n : ℕ) :
    BddAbove {k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n ∧ StrictMono a ∧ HasDistinctSums a} := by
  refine ⟨n, ?_⟩
  rintro k ⟨a, hrange, hmono, -⟩
  have hsub : Finset.image a Finset.univ ⊆ Finset.Icc (1 : ℤ) n := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have hmem : a i ∈ Set.Icc (1 : ℤ) n := hrange ⟨i, rfl⟩
    simpa [Finset.mem_Icc] using hmem
  have hcard1 : (Finset.image a Finset.univ).card = k := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.Icc (1 : ℤ) n).card = n := by
    rw [Int.card_Icc]
    omega
  calc
    k = (Finset.image a Finset.univ).card := hcard1.symm
    _ ≤ (Finset.Icc (1 : ℤ) n).card := Finset.card_le_card hsub
    _ = n := hcard2

private lemma two_mul_sqrt_sub_one_le_f (n : ℕ) (hn : 4 ≤ n) :
    2 * Nat.sqrt n - 1 ≤ f n := by
  set s := Nat.sqrt n
  set k := 2 * s - 1
  have hs_ge : 2 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hs_sq : s * s ≤ n := Nat.sqrt_le n
  have hk_le : k ≤ n := by
    have : 2 * s ≤ s * s := by nlinarith
    omega
  have hk_sq : (k + 1) ^ 2 ≤ 4 * n := by
    have hk1 : k + 1 = 2 * s := by omega
    rw [hk1]
    nlinarith
  apply le_csSup (bddAbove_f_set n)
  refine ⟨fun x : Fin k ↦ (n - k + 1 : ℤ) + (x : ℤ), ?_, ?_, topSeq_hasDistinctSums hk_le hk_sq⟩
  · rintro y ⟨x, rfl⟩
    simp only [Set.mem_Icc]
    have hx := x.isLt
    omega
  · intro x y hxy
    have : (x.val : ℤ) < (y.val : ℤ) := Int.ofNat_lt.mpr hxy
    linarith

/-- Let $f(n)$ be the maximal $k$ such that there exist integers $1 \le a_1 < \dotsc < a_k \le n$
such that all sums of the shape $\sum_{u \le i \le v} a_i$ are distinct.
It is known that $f(n) \geq (2+o(1))\sqrt{n}$.
Source: See comment by Desmond Weisenberg here: https://www.erdosproblems.com/forum/thread/357.
-/
theorem erdos_357.variants.weisenberg : ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n in atTop, (2 + o n) * √n ≤ f n := by
  refine ⟨fun n : ℕ ↦ -3 / √(n : ℝ), ?_, ?_⟩
  · change (fun n : ℕ ↦ -3 / √(n : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff]
    have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have hmul : Tendsto (fun n : ℕ ↦ (-3 : ℝ) * (√(n : ℝ))⁻¹) atTop (nhds ((-3 : ℝ) * 0)) :=
      hinv.const_mul (-3 : ℝ)
    simpa [div_eq_mul_inv] using hmul
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn ↦ ?_⟩
    have hsqrt_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_ne : √(n : ℝ) ≠ 0 := hsqrt_pos.ne'
    have hLHS : (2 + -3 / √(n : ℝ)) * √(n : ℝ) = 2 * √(n : ℝ) - 3 := by
      field_simp [hsqrt_ne]
      ring
    rw [hLHS]
    have hlt_succ : √(n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
      have hnat : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hreal : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
        have : (n : ℝ) < (((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at this
        linarith
      have hnn : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by positivity
      calc
        √(n : ℝ) < √(((Nat.sqrt n : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hreal
        _ = (Nat.sqrt n : ℝ) + 1 := Real.sqrt_sq hnn
    have hf : ((2 * Nat.sqrt n - 1 : ℕ) : ℝ) ≤ (f n : ℝ) := by
      exact_mod_cast two_mul_sqrt_sub_one_le_f n hn
    have hs_ge : 1 ≤ 2 * Nat.sqrt n := by
      have : 2 ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        omega
      omega
    have hcast : ((2 * Nat.sqrt n - 1 : ℕ) : ℝ) = 2 * (Nat.sqrt n : ℝ) - 1 := by
      rw [Nat.cast_sub hs_ge]
      push_cast
      ring
    linarith

end Erdos357
