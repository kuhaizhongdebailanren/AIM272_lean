import Mathlib

/-!
# First-order definable sets in `(ℝ, +, ·, <)`

`Def k S` says that `S ⊆ ℝ^k` is definable by a first-order formula of the ordered field `ℝ`
with real parameters: the smallest class containing the polynomial atoms `P = 0` and `P > 0` and
closed under intersection, complement and projection along the last coordinate. By the
Tarski–Seidenberg theorem these are exactly the semialgebraic sets.
-/

open MvPolynomial Set

namespace ACR

/-- First-order definable subsets of `ℝ^k`. -/
inductive Def : (k : ℕ) → Set (Fin k → ℝ) → Prop
  | zero {k : ℕ} (P : MvPolynomial (Fin k) ℝ) : Def k {x | eval x P = 0}
  | pos {k : ℕ} (P : MvPolynomial (Fin k) ℝ) : Def k {x | 0 < eval x P}
  | inter {k : ℕ} {S T : Set (Fin k → ℝ)} : Def k S → Def k T → Def k (S ∩ T)
  | compl {k : ℕ} {S : Set (Fin k → ℝ)} : Def k S → Def k Sᶜ
  | proj {k : ℕ} {S : Set (Fin (k + 1) → ℝ)} : Def (k + 1) S → Def k {x | ∃ t, Fin.snoc x t ∈ S}

namespace Def

variable {k : ℕ}

lemma union {S T : Set (Fin k → ℝ)} (hS : Def k S) (hT : Def k T) : Def k (S ∪ T) := by
  have := (hS.compl.inter hT.compl).compl
  simpa [compl_inter, compl_compl] using this

lemma univ : Def k (Set.univ) := by
  have := (Def.zero (k := k) 0)
  simpa using this

lemma empty : Def k (∅ : Set (Fin k → ℝ)) := by simpa using (univ (k := k)).compl

lemma nonneg (P : MvPolynomial (Fin k) ℝ) : Def k {x | 0 ≤ eval x P} := by
  have := (pos P).union (zero P)
  convert this using 1; ext x; simp [le_iff_lt_or_eq, eq_comm]

lemma allproj {S : Set (Fin (k + 1) → ℝ)} (hS : Def (k + 1) S) :
    Def k {x | ∀ t, Fin.snoc x t ∈ S} := by
  have := hS.compl.proj.compl
  convert this using 1; ext x; simp

lemma iInter_fin {m : ℕ} {S : Fin m → Set (Fin k → ℝ)} (h : ∀ j, Def k (S j)) :
    Def k (⋂ j, S j) := by
  induction m with
  | zero => simpa using (univ (k := k))
  | succ m ih =>
    have := (ih (S := fun j => S j.castSucc) fun j => h _).inter (h (Fin.last m))
    convert this using 1
    ext x; simp only [mem_iInter, mem_inter_iff]
    exact ⟨fun hx => ⟨fun j => hx _, hx _⟩, fun ⟨h1, h2⟩ j => Fin.lastCases h2 h1 j⟩

/-- Closure under preimages by coordinate maps `x ↦ x ∘ σ`. -/
lemma preimage {S : Set (Fin k → ℝ)} (hS : Def k S) :
    ∀ {k' : ℕ} (σ : Fin k → Fin k'), Def k' {x | x ∘ σ ∈ S} := by
  induction hS with
  | zero P =>
    intro k' σ
    convert Def.zero (rename σ P) using 1
    ext x; simp [eval_rename]
  | pos P =>
    intro k' σ
    convert Def.pos (rename σ P) using 1
    ext x; simp [eval_rename]
  | inter _ _ ih1 ih2 => intro k' σ; exact (ih1 σ).inter (ih2 σ)
  | compl _ ih => intro k' σ; exact (ih σ).compl
  | @proj k S _ ih =>
    intro k' σ
    let σ' : Fin (k + 1) → Fin (k' + 1) := Fin.lastCases (Fin.last k') fun i => (σ i).castSucc
    have h := (ih σ').proj
    convert h using 1
    ext x
    simp only [mem_setOf_eq]
    have : ∀ t, (Fin.snoc x t : Fin (k' + 1) → ℝ) ∘ σ' = Fin.snoc (x ∘ σ) t := by
      intro t; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [σ']
      · simp [σ']
    simp only [this]

lemma append_snoc {k n : ℕ} (x : Fin k → ℝ) (z : Fin n → ℝ) (t : ℝ) :
    Fin.append x (Fin.snoc z t : Fin (n + 1) → ℝ) = Fin.snoc (Fin.append x z) t := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    have h := Fin.append_right x (Fin.snoc z t : Fin (n + 1) → ℝ) (Fin.last n)
    rw [Fin.snoc_last] at h
    convert h using 2
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · have : (Fin.castSucc (Fin.castAdd n a) : Fin (k + (n + 1))) = Fin.castAdd (n + 1) a := by
        ext; simp
      rw [this, Fin.append_left, Fin.append_left]
    · have : (Fin.castSucc (Fin.natAdd k b) : Fin (k + (n + 1))) = Fin.natAdd k b.castSucc := by
        ext; simp
      rw [this, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

/-- Universal quantification over `n` further variables preserves definability. -/
lemma allN {k : ℕ} : ∀ {n : ℕ} {S : Set (Fin (k + n) → ℝ)}, Def (k + n) S →
    Def k {x | ∀ z : Fin n → ℝ, Fin.append x z ∈ S}
  | 0, S, hS => by
    convert hS using 1
    ext x
    have : ∀ z : Fin 0 → ℝ, Fin.append x z = x := fun z => by
      funext i; exact Fin.append_left x z i
    simp [this]
  | n + 1, S, hS => by
    have h := allN (n := n) (Def.allproj (k := k + n) hS)
    convert h using 1
    ext x
    simp only [mem_setOf_eq]
    constructor
    · intro hx z t; rw [← append_snoc]; exact hx _
    · intro hx z
      have := hx (Fin.init z) (z (Fin.last n))
      rwa [← append_snoc, Fin.snoc_init_self] at this

end Def

end ACR
