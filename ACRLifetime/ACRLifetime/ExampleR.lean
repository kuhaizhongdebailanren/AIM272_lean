import ACRLifetime.Potential

/-!
# Example 3.7 of arXiv:2612.00935: failure of condition (R)

A four-state switch `B, J, I, A` with `J → B`, `J → I`, `A → I` at rate `1` and the reverses at
rate `ε`. The committed set is `C = {B}`, and the least cost from `B` to `A` is `2`, but `I` has no
`Q₀`-path to `B` (both moves out of `I` are reverse reactions). Killing at `A`, the mean exit time
from `B` is `2 + 4/ε`: the exponent is `1`, not the depth `2`.

States `0 = B`, `1 = J`, `2 = I`; the jump `I → A` (rate `ε`) is the killing rate.
-/

open Finset

namespace ACR.ExampleR

open ACR.Lifetime

/-- Jump rates among `B, J, I`. -/
def q (ε : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 1 => ε
  | 1, 0 => 1
  | 1, 2 => 1
  | 2, 1 => ε
  | _, _ => 0

/-- Killing (exit to `A`) rates. -/
def r (ε : ℝ) : Fin 3 → ℝ
  | 2 => ε
  | _ => 0

/-- The `Q₀`-rates (`ε = 0`): from `I` there is no move at all, so `I` cannot reach `B`. -/
lemma I_stuck (z : Fin 3) : q 0 2 z = 0 := by fin_cases z <;> rfl

lemma transient {ε : ℝ} (he : 0 < ε) : Transient (q ε) (r ε) := by
  intro y
  refine ⟨2, ?_, by simp [r, he]⟩
  fin_cases y
  · -- `B → J → I`
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (by simp [q, he] : 0 < q ε 0 1))
      (by simp [q] : 0 < q ε 1 2)
  · exact Relation.ReflTransGen.single (by simp [q] : 0 < q ε 1 2)
  · exact Relation.ReflTransGen.refl

/-- The mean exit time is the unique solution of the Poisson equation `L h = -1`. -/
theorem meanExit_existsUnique {ε : ℝ} (he : 0 < ε) :
    ∃! h : Fin 3 → ℝ, ∀ y, gen (q ε) (r ε) h y = -1 :=
  poisson_existsUnique (q := q ε) (r := r ε)
    (fun a b => by fin_cases a <;> fin_cases b <;> simp [q, he.le])
    (fun a => by fin_cases a <;> simp [r, he.le]) (transient he) (fun _ => -1)

/-- **Example 3.7.** The mean exit time from `B` equals `2 + 4/ε`. -/
theorem meanExit_B_value {ε : ℝ} (he : 0 < ε) {h : Fin 3 → ℝ}
    (hh : ∀ y, gen (q ε) (r ε) h y = -1) : h 0 = 2 + 4 / ε := by
  have e0 := hh 0; have e1 := hh 1; have e2 := hh 2
  simp [gen, Fin.sum_univ_three, q, r] at e0 e1 e2
  -- `ε(t_B - t_J) = 1`, `2 t_J - t_B - t_I = 1`, `ε(2 t_I - t_J) = 1`
  have hB : ε * (h 0 - h 1) = 1 := by linarith
  have hI : ε * (2 * h 2 - h 1) = 1 := by linarith
  have h2 : 2 * h 2 = h 0 := by
    have : ε * (2 * h 2 - h 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have : h 0 - h 1 = 1 / ε := by field_simp; linarith
  field_simp
  nlinarith

end ACR.ExampleR
