import Mathlib

/-!
# Potential theory for finite continuous-time Markov chains with killing

A finite set of states `α`, jump rates `q y z ≥ 0` and killing (exit) rates `r y ≥ 0`. The
generator with exit to a cemetery state at which functions vanish is
`L f (y) = Σ_z q y z (f z - f y) - r y f y`.

By the classical theory (Norris, *Markov Chains*, Theorem 3.3.3), the mean exit time `h` of the
chain is the minimal nonnegative solution of `L h = -1`; when every state can reach a state with
positive exit rate, this solution is unique (proved here), so `h` is *the* solution.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ACR.Lifetime

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The generator with killing. -/
def gen (q : α → α → ℝ) (r : α → ℝ) (f : α → ℝ) (y : α) : ℝ :=
  ∑ z, q y z * (f z - f y) - r y * f y

/-- Every state reaches, along positive jump rates, a state with positive exit rate. -/
def Transient (q : α → α → ℝ) (r : α → ℝ) : Prop :=
  ∀ y, ∃ z, Relation.ReflTransGen (fun a b => 0 < q a b) y z ∧ 0 < r z

variable {q : α → α → ℝ} {r : α → ℝ}

lemma gen_add (f g : α → ℝ) (y : α) : gen q r (f + g) y = gen q r f y + gen q r g y := by
  simp only [gen, Pi.add_apply]
  have : ∑ z, q y z * (f z + g z - (f y + g y)) = ∑ z, q y z * (f z - f y) +
      ∑ z, q y z * (g z - g y) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

lemma gen_smul (c : ℝ) (f : α → ℝ) (y : α) : gen q r (c • f) y = c * gen q r f y := by
  simp only [gen, Pi.smul_apply, smul_eq_mul]
  have : ∑ z, q y z * (c * f z - c * f y) = c * ∑ z, q y z * (f z - f y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

lemma gen_neg (f : α → ℝ) (y : α) : gen q r (-f) y = - gen q r f y := by
  have := gen_smul (q := q) (r := r) (-1) f y
  simpa using this

lemma gen_sub (f g : α → ℝ) (y : α) : gen q r (f - g) y = gen q r f y - gen q r g y := by
  rw [sub_eq_add_neg, gen_add, gen_neg]; ring

/-- **Maximum principle.** If `L f ≥ 0` everywhere and the chain is transient, then `f ≤ 0`. -/
lemma max_principle (hq : ∀ a b, 0 ≤ q a b) (hr : ∀ a, 0 ≤ r a) (ht : Transient q r)
    {f : α → ℝ} (hf : ∀ y, 0 ≤ gen q r f y) : ∀ y, f y ≤ 0 := by
  by_contra hneg; push_neg at hneg
  obtain ⟨y₀, hy₀⟩ := hneg
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ f ⟨y₀, mem_univ _⟩
  set M := f m
  have hM : 0 < M := lt_of_lt_of_le hy₀ (hm y₀ (mem_univ _))
  -- at a maximum point the generator forces equality along jumps and no exit
  have key : ∀ a, f a = M → (∀ b, 0 < q a b → f b = M) ∧ r a = 0 := by
    intro a ha
    have h := hf a
    unfold gen at h
    rw [ha] at h
    have hle : ∀ b ∈ univ, q a b * (f b - M) ≤ 0 := fun b _ =>
      mul_nonpos_of_nonneg_of_nonpos (hq a b) (by linarith [hm b (mem_univ _)])
    have hs : ∑ b, q a b * (f b - M) ≤ 0 := Finset.sum_nonpos hle
    have hrm : 0 ≤ r a * M := mul_nonneg (hr a) hM.le
    have hs0 : ∑ b, q a b * (f b - M) = 0 := by linarith
    have hr0 : r a * M = 0 := by linarith
    refine ⟨fun b hb => ?_, ?_⟩
    · have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hs0 b (mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    · rcases mul_eq_zero.1 hr0 with h | h
      · exact h
      · linarith
  obtain ⟨z, hz, hrz⟩ := ht m
  have : f z = M := by
    clear hrz
    induction hz with
    | refl => rfl
    | tail _ hab ih => exact (key _ ih).1 _ hab
  exact absurd (key z this).2 hrz.ne'

/-- **Comparison principle.** If `L f ≤ L g` everywhere, then `g ≤ f`. -/
lemma comparison (hq : ∀ a b, 0 ≤ q a b) (hr : ∀ a, 0 ≤ r a) (ht : Transient q r)
    {f g : α → ℝ} (hfg : ∀ y, gen q r f y ≤ gen q r g y) : ∀ y, g y ≤ f y := by
  intro y
  have := max_principle hq hr ht (f := g - f) fun y => by rw [gen_sub]; linarith [hfg y]
  simpa [sub_nonpos] using this y

/-- The generator as a linear map. -/
def genLin (q : α → α → ℝ) (r : α → ℝ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun f := fun y => gen q r f y
  map_add' f g := by funext y; exact gen_add f g y
  map_smul' c f := by funext y; exact gen_smul c f y

/-- **Existence and uniqueness for the Poisson equation** `L f = g`. -/
lemma poisson_existsUnique (hq : ∀ a b, 0 ≤ q a b) (hr : ∀ a, 0 ≤ r a) (ht : Transient q r)
    (g : α → ℝ) : ∃! f : α → ℝ, ∀ y, gen q r f y = g y := by
  have hinj : Function.Injective (genLin q r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 : ∀ y, gen q r f y = 0 := fun y => congrFun hf y
    funext y
    have h1 := max_principle hq hr ht (f := f) fun y => (h0 y).ge
    have h2 := max_principle hq hr ht (f := -f) fun y => by rw [gen_neg, h0 y, neg_zero]
    have := h2 y; simp at this
    exact le_antisymm (h1 y) this
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨f, hf⟩ := hsurj g
  refine ⟨f, fun y => congrFun hf y, fun f' hf' => ?_⟩
  apply hinj
  funext y
  exact (hf' y).trans (congrFun hf y).symm

/-- The mean exit time is nonnegative. -/
lemma poisson_nonneg (hq : ∀ a b, 0 ≤ q a b) (hr : ∀ a, 0 ≤ r a) (ht : Transient q r)
    {h : α → ℝ} (hh : ∀ y, gen q r h y = -1) : ∀ y, 0 ≤ h y := by
  intro y
  have := max_principle hq hr ht (f := -h) fun y => by rw [gen_neg, hh y]; norm_num
  simpa using this y

end ACR.Lifetime
