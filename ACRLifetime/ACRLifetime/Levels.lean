import Mathlib

/-!
# Costs, levels and depth (Section 2.2 of arXiv:2612.00935, Lemma 2.1)

A chain with idealized rates `Q₀` and added reverse rates `Q₁`. A step `y → z` has cost `0` if
`Q₀(y,z) > 0` and cost `1` if `Q₀(y,z) = 0 < Q₁(y,z)`. `Lev C j y` says that `y` can be reached
from the committed set `C` along a path of cost at most `j`, i.e. `y ∈ S_j`.
-/

namespace ACR.Lifetime

variable {σ : Type*} (Q₀ Q₁ : σ → σ → ℝ) (C : Set σ)

/-- `y ∈ S_j`: reachable from `C` with cost at most `j`. -/
inductive Lev : ℕ → σ → Prop
  | base {y} : y ∈ C → Lev 0 y
  | step0 {j y z} : Lev j y → 0 < Q₀ y z → Lev j z
  | step1 {j y z} : Lev j y → 0 < Q₁ y z → Lev (j + 1) z
  | mono {j y} : Lev j y → Lev (j + 1) y

variable {Q₀ Q₁ C}

lemma Lev.mono' {j j' : ℕ} {y : σ} (h : Lev Q₀ Q₁ C j y) (hj : j ≤ j') : Lev Q₀ Q₁ C j' y := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih.mono

/-- **Lemma 2.1.** A cost-0 step does not leave `S_j`; every step raises the level by at most one.
In particular each `S_j` is closed under `Q₀`. -/
theorem levels {j : ℕ} {y z : σ} (hy : Lev Q₀ Q₁ C j y) :
    (0 < Q₀ y z → Lev Q₀ Q₁ C j z) ∧ (0 < Q₁ y z → Lev Q₀ Q₁ C (j + 1) z) :=
  ⟨fun h => hy.step0 h, fun h => hy.step1 h⟩

variable (Q₀ Q₁ C) in
/-- Paths from `C`, with their cost. -/
inductive PathCost : ℕ → σ → Prop
  | start {y} : y ∈ C → PathCost 0 y
  | step0 {c y z} : PathCost c y → 0 < Q₀ y z → PathCost c z
  | step1 {c y z} : PathCost c y → 0 < Q₁ y z → PathCost (c + 1) z

/-- The endpoint of a path of cost `c` lies in `S_c`. Consequently every path from `C` to the
complement of `S_{k-1}` has at least `k` steps of cost one. -/
theorem path_cost_ge {c : ℕ} {y : σ} (h : PathCost Q₀ Q₁ C c y) : Lev Q₀ Q₁ C c y := by
  induction h with
  | start hy => exact Lev.base hy
  | step0 _ h ih => exact ih.step0 h
  | step1 _ h ih => exact ih.step1 h

theorem depth_needed {k c : ℕ} {y : σ} (h : PathCost Q₀ Q₁ C c y)
    (hy : ¬ Lev Q₀ Q₁ C (k - 1) y) (hk : 1 ≤ k) : k ≤ c := by
  by_contra hc; push_neg at hc
  exact hy ((path_cost_ge h).mono' (by omega))

end ACR.Lifetime
