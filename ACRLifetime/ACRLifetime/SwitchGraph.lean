import ACRLifetime.Levels

/-!
# Proposition 3.4 of arXiv:2612.00935: depth and condition (R) on the switch graph

States `(s, u)` with a switch configuration `s` and free counts `u` in one class `Γ`.
Hypotheses (from (S1)–(S3)):
* expression transitions are cost-zero and connect all of `Γ` in every configuration;
* every `Q₀`-transition keeps `s` (expression) or keeps `u` (switch);
* every `Q₁`-transition is a switch transition (keeps `u`);
* `C` is closed under `Q₀`.

The switch graph has an edge `s → s'` of cost `0` if some `Q₀` switch transition `s → s'` is
enabled at some `u ∈ Γ`, and of cost `1` if some `Q₁` one is. Then the levels `S_j` are unions of
fibres and `d_C(s, u)` is the `0`–`1` distance in the switch graph (`lev_iff`), and (R) holds iff
every configuration of `S` reaches the configurations of `C` along cost-0 edges (`reach_iff`).
-/

namespace ACR.Switch

open ACR.Lifetime Relation

variable {𝒮 Γ : Type*} (Q0 Q1 : 𝒮 × Γ → 𝒮 × Γ → ℝ) (C : Set (𝒮 × Γ))

/-- Structural hypotheses. -/
structure Hyp : Prop where
  expr_conn : ∀ s u u', ReflTransGen (fun a b => 0 < Q0 (s, a) (s, b)) u u'
  q0_shape : ∀ y z, 0 < Q0 y z → y.1 = z.1 ∨ y.2 = z.2
  q1_switch : ∀ y z, 0 < Q1 y z → y.2 = z.2
  C_closed : ∀ y z, y ∈ C → 0 < Q0 y z → z ∈ C

/-- Cost-0 edges of the switch graph. -/
def E0 (s s' : 𝒮) : Prop := ∃ u, 0 < Q0 (s, u) (s', u)
/-- Cost-1 edges of the switch graph. -/
def E1 (s s' : 𝒮) : Prop := ∃ u, 0 < Q1 (s, u) (s', u)

open Classical in
/-- The switch graph as a pair of rate matrices. -/
noncomputable def Q0S (s s' : 𝒮) : ℝ := if E0 Q0 s s' then 1 else 0
open Classical in
noncomputable def Q1S (s s' : 𝒮) : ℝ := if E1 Q1 s s' then 1 else 0

/-- Configurations of `C`. -/
def CS : Set 𝒮 := {s | ∃ u, (s, u) ∈ C}

variable {Q0 Q1 C}

lemma Q0S_pos {s s' : 𝒮} : 0 < Q0S Q0 s s' ↔ E0 Q0 s s' := by
  unfold Q0S; split_ifs with h <;> simp [h]

lemma Q1S_pos {s s' : 𝒮} : 0 < Q1S Q1 s s' ↔ E1 Q1 s s' := by
  unfold Q1S; split_ifs with h <;> simp [h]

/-- Expression moves inside a fibre do not change the level. -/
lemma lev_fibre (h : Hyp Q0 Q1 C) {j : ℕ} {s : 𝒮} {u u' : Γ} (hl : Lev Q0 Q1 C j (s, u)) :
    Lev Q0 Q1 C j (s, u') := by
  induction h.expr_conn s u u' with
  | refl => exact hl
  | tail _ hab ih => exact ih.step0 hab

/-- `C` is a union of fibres. -/
lemma C_fibre (h : Hyp Q0 Q1 C) {s : 𝒮} {u u' : Γ} (hC : (s, u) ∈ C) : (s, u') ∈ C := by
  induction h.expr_conn s u u' with
  | refl => exact hC
  | tail _ hab ih => exact h.C_closed _ _ ih hab

/-- **Proposition 3.4, distances.** `(s, u) ∈ S_j` iff `s` is within `0`–`1` distance `j` of the
configurations of `C` in the switch graph. In particular `S_j` is a union of fibres. -/
theorem lev_iff (h : Hyp Q0 Q1 C) (j : ℕ) (s : 𝒮) (u : Γ) :
    Lev Q0 Q1 C j (s, u) ↔ Lev (Q0S Q0) (Q1S Q1) (CS C) j s := by
  constructor
  · -- projection
    have key : ∀ j y, Lev Q0 Q1 C j y → Lev (Q0S Q0) (Q1S Q1) (CS C) j y.1 := by
      intro j y hy
      induction hy with
      | base hy => exact Lev.base ⟨_, hy⟩
      | @step0 j y z _ hyz ih =>
        rcases h.q0_shape y z hyz with h1 | h2
        · rw [← h1]; exact ih
        · refine ih.step0 (Q0S_pos.2 ⟨y.2, ?_⟩)
          have : z = (z.1, y.2) := by ext <;> simp [h2]
          rw [this] at hyz; exact hyz
      | @step1 j y z _ hyz ih =>
        have h2 := h.q1_switch y z hyz
        refine ih.step1 (Q1S_pos.2 ⟨y.2, ?_⟩)
        have : z = (z.1, y.2) := by ext <;> simp [h2]
        rw [this] at hyz; exact hyz
      | mono _ ih => exact ih.mono
    exact key j (s, u)
  · -- lifting
    intro hs
    induction hs generalizing u with
    | base hs =>
      obtain ⟨u0, hu0⟩ := hs
      exact lev_fibre h (Lev.base hu0)
    | step0 _ hE ih =>
      obtain ⟨ue, hue⟩ := Q0S_pos.1 hE
      exact lev_fibre h ((ih (u := ue)).step0 hue)
    | step1 _ hE ih =>
      obtain ⟨ue, hue⟩ := Q1S_pos.1 hE
      exact lev_fibre h ((ih (u := ue)).step1 hue)
    | mono _ ih => exact (ih (u := u)).mono

/-- **Proposition 3.4, condition (R).** A state `(s, u)` has a `Q₀`-path into `C` iff `s` reaches a
configuration of `C` along cost-0 edges of the switch graph. -/
theorem reach_iff (h : Hyp Q0 Q1 C) (s : 𝒮) (u : Γ) :
    (∃ z ∈ C, ReflTransGen (fun a b => 0 < Q0 a b) (s, u) z) ↔
      ∃ s' ∈ CS C, ReflTransGen (E0 Q0) s s' := by
  constructor
  · rintro ⟨z, hz, hpath⟩
    have proj : ∀ y, ReflTransGen (fun a b => 0 < Q0 a b) (s, u) y →
        ReflTransGen (E0 Q0) s y.1 := by
      intro y hy
      induction hy with
      | refl => exact ReflTransGen.refl
      | @tail y z _ hyz ih =>
        rcases h.q0_shape y z hyz with h1 | h2
        · rw [← h1]; exact ih
        · refine ih.tail ⟨y.2, ?_⟩
          have : z = (z.1, y.2) := by ext <;> simp [h2]
          rw [this] at hyz; exact hyz
    exact ⟨z.1, ⟨z.2, hz⟩, proj z hpath⟩
  · rintro ⟨s', ⟨u', hu'⟩, hpath⟩
    -- lift: from `(s, u)` every point of the fibre of `s'` is reachable
    have lift : ∀ t, ReflTransGen (E0 Q0) s t → ∀ v,
        ReflTransGen (fun a b => 0 < Q0 a b) (s, u) (t, v) := by
      intro t ht
      induction ht with
      | refl =>
        intro v
        induction h.expr_conn s u v with
        | refl => exact ReflTransGen.refl
        | tail _ hab ih => exact ih.tail hab
      | @tail t t' _ hE ih =>
        intro v
        obtain ⟨ue, hue⟩ := hE
        have h1 := (ih ue).tail hue
        induction h.expr_conn t' ue v with
        | refl => exact h1
        | tail _ hab ih' => exact ih'.tail hab
    exact ⟨(s', u'), hu', lift s' hpath u'⟩

end ACR.Switch
