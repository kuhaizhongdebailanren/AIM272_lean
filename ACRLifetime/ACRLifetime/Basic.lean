import Mathlib

/-!
# Mass-action reaction networks, completions and windows

Basic definitions for the formalization of
*How far does absolute concentration robustness survive weak reverse reactions?*
(Peng, Deng, Zou, Li; arXiv:2612.01996), Section 2.
-/

open Finset

namespace ACR

/-- A reaction `src → tgt` with a real rate constant. Species are indexed by `Fin n`. -/
structure Reaction (n : ℕ) where
  src : Fin n → ℕ
  tgt : Fin n → ℕ
  rate : ℝ

variable {n : ℕ}

/-- The monomial `x^y = ∏ᵢ xᵢ^{yᵢ}`. -/
def mono (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ := ∏ i, x i ^ y i

/-- The mass-action vector field `ẋ = Σ_r κ_r x^{s_r} (t_r - s_r)`. -/
def field (N : List (Reaction n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (N.map fun r => r.rate * mono x r.src * ((r.tgt i : ℝ) - (r.src i : ℝ))).sum

/-- Strict positivity of a concentration vector. -/
def IsPos (x : Fin n → ℝ) : Prop := ∀ i, 0 < x i

/-- A positive steady state. -/
def IsPosSteady (N : List (Reaction n)) (x : Fin n → ℝ) : Prop :=
  IsPos x ∧ ∀ i, field N x i = 0

/-- The reaction vector `t_r - s_r`. -/
def Reaction.vec (r : Reaction n) : Fin n → ℝ := fun i => (r.tgt i : ℝ) - (r.src i : ℝ)

/-- The stoichiometric subspace `S = span {t_r - s_r}`. -/
def stoich (N : List (Reaction n)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ r ∈ N, v = r.vec}

/-- Absolute concentration robustness in species `i` with value `a` (Definition 2.1). -/
def HasACR (N : List (Reaction n)) (i : Fin n) (a : ℝ) : Prop :=
  (∃ x, IsPosSteady N x) ∧ ∀ x, IsPosSteady N x → x i = a

/-- The ACR is nontrivial if `eᵢ ∉ S`. -/
def NontrivialIn (N : List (Reaction n)) (i : Fin n) : Prop :=
  (Pi.single i 1 : Fin n → ℝ) ∉ stoich N

/-- Whether the reverse of `r` is a reaction of `N`. -/
def hasReverse (N : List (Reaction n)) (r : Reaction n) : Prop :=
  ∃ r' ∈ N, r'.src = r.tgt ∧ r'.tgt = r.src

instance (N : List (Reaction n)) (r : Reaction n) : Decidable (hasReverse N r) := by
  unfold hasReverse; infer_instance

/-- The completion (Definition 2.2): for each reaction `r` whose reverse is not a reaction,
add the reverse with rate constant `ε μ_r`. -/
def completion (N : List (Reaction n)) (μ : Reaction n → ℝ) (ε : ℝ) : List (Reaction n) :=
  N ++ (N.filter fun r => ¬ hasReverse N r).map fun r => ⟨r.tgt, r.src, ε * μ r⟩

/-- A linear functional `w` is a conservation law if `w · (t_r - s_r) = 0` for all reactions. -/
def IsConservation (N : List (Reaction n)) (w : Fin n → ℝ) : Prop :=
  ∀ r ∈ N, ∑ i, w i * r.vec i = 0

lemma field_eq_sum_vec (N : List (Reaction n)) (x : Fin n → ℝ) (i : Fin n) :
    field N x i = (N.map fun r => r.rate * mono x r.src * r.vec i).sum := rfl

/-- Conservation laws are orthogonal to the vector field. -/
lemma conservation_field {N : List (Reaction n)} {w : Fin n → ℝ} (hw : IsConservation N w)
    (x : Fin n → ℝ) : ∑ i, w i * field N x i = 0 := by
  induction N with
  | nil => simp [field]
  | cons r N ih =>
    have hr : ∑ i, w i * r.vec i = 0 := hw r (by simp)
    have hN : IsConservation N w := fun r' hr' => hw r' (by simp [hr'])
    have := ih hN
    simp only [field, List.map_cons, List.sum_cons] at this ⊢
    rw [show (∑ i, w i * (r.rate * mono x r.src * ((r.tgt i : ℝ) - (r.src i : ℝ)) +
        (List.map (fun r => r.rate * mono x r.src * ((r.tgt i : ℝ) - (r.src i : ℝ))) N).sum))
        = r.rate * mono x r.src * ∑ i, w i * r.vec i +
          ∑ i, w i * (List.map (fun r => r.rate * mono x r.src *
            ((r.tgt i : ℝ) - (r.src i : ℝ))) N).sum by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Reaction.vec]; ring]
    rw [hr, this]; ring

/-- A conservation law with `wᵢ ≠ 0` shows `eᵢ ∉ S`, i.e. ACR in `i` is nontrivial. -/
lemma nontrivial_of_conservation {N : List (Reaction n)} {w : Fin n → ℝ}
    (hw : IsConservation N w) {i : Fin n} (hi : w i ≠ 0) : NontrivialIn N i := by
  intro hmem
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j, w j * v j
      map_add' := by intro u v; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c v; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hspan : stoich N ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨r, hr, rfl⟩
    simpa [f] using hw r hr
  have := hspan hmem
  simp [f, Pi.single_apply] at this
  exact hi this

/-! ## Windows (Definition 2.3)

`Adm λ` is the statement that the total `λ c₀` is admissible. We record windows through
characterising predicates, which avoids a choice of value for `sup`.
-/

/-- `Λ` is the (finite) window along the ray starting at `l₁`: admissibility holds on
`[l₁, Λ]` and fails on every longer interval. -/
def IsFiniteWindow (Adm : ℝ → Prop) (l₁ Λ : ℝ) : Prop :=
  l₁ ≤ Λ ∧ (∀ l ∈ Set.Icc l₁ Λ, Adm l) ∧ ∀ Λ' > Λ, ¬ ∀ l ∈ Set.Icc l₁ Λ', Adm l

/-- The window is infinite: every total on the ray beyond `l₁` is admissible. -/
def IsInfiniteWindow (Adm : ℝ → Prop) (l₁ : ℝ) : Prop := ∀ l ≥ l₁, Adm l

/-- There is no window: `l₁` itself is not admissible. -/
def NoWindow (Adm : ℝ → Prop) (l₁ : ℝ) : Prop := ¬ Adm l₁

lemma IsFiniteWindow.unique {Adm : ℝ → Prop} {l₁ Λ Λ' : ℝ}
    (h : IsFiniteWindow Adm l₁ Λ) (h' : IsFiniteWindow Adm l₁ Λ') : Λ = Λ' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.2.2 Λ' hlt h'.2.1
  · exact h'.2.2 Λ hlt h.2.1

end ACR
