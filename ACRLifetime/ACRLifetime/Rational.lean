import ACRLifetime.Basic
import ACRLifetime.Definable

/-!
# Windows are eventually rational powers (Theorem 5.1 of arXiv:2612.01996)

The theorem rests on two classical facts about semialgebraic sets, which we take as hypotheses
(the paper cites [BCR98, BPR06, vdD98]):

* `OMinimal`: a definable subset of `ℝ` is a finite union of points and intervals
  (Tarski–Seidenberg);
* `PuiseuxProp`: a definable function of one variable is given near `0⁺` by a convergent Puiseux
  series `f(ε) = ε^{j₀/q} φ(ε^{1/q})`, with `φ(t) = Σ c_{j₀+l} t^l` a convergent power series,
  so `φ` is continuous at `0` with `φ(0) = c_{j₀} ≠ 0` (unless `f` vanishes near `0`).

Everything else — that admissibility is first-order, the three-way dichotomy, and the passage from
the Puiseux expansion to `Λ_δ(ε) ∼ K ε^{-γ}` with rational `γ` — is proved here.
-/

open MvPolynomial Set Filter Topology

namespace ACR

/-! ### The cited facts -/

/-- Definable subsets of `ℝ` are finite unions of points and intervals. -/
def OMinimal : Prop :=
  ∀ S : Set (Fin 1 → ℝ), Def 1 S → ∃ F : Finset ℝ, ∀ a b : ℝ, a < b →
    (∀ x ∈ F, x ∉ Ioo a b) →
    (∀ x ∈ Ioo a b, (fun _ => x) ∈ S) ∨ (∀ x ∈ Ioo a b, (fun _ => x) ∉ S)

/-- Puiseux expansion of definable functions of one variable near `0⁺`. -/
def PuiseuxProp : Prop :=
  ∀ (f : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ →
    Def 2 {p | 0 < p 0 ∧ p 0 < ε₀ ∧ p 1 = f (p 0)} →
    ∃ ε₁ > 0, (∀ ε ∈ Ioo 0 ε₁, f ε = 0) ∨
      ∃ q : ℕ, 0 < q ∧ ∃ j₀ : ℤ, ∃ φ : ℝ → ℝ, ContinuousAt φ 0 ∧ φ 0 ≠ 0 ∧
        ∀ ε ∈ Ioo 0 ε₁, f ε = ε ^ ((j₀ : ℝ) / q) * φ (ε ^ ((1 : ℝ) / q))

/-! ### Networks with polynomial rate constants -/

/-- A reaction whose rate constant is a polynomial in `ε`. -/
structure PReaction (n : ℕ) where
  src : Fin n → ℕ
  tgt : Fin n → ℕ
  rate : Polynomial ℝ

variable {n m : ℕ}

def PReaction.at (r : PReaction n) (ε : ℝ) : Reaction n := ⟨r.src, r.tgt, r.rate.eval ε⟩

/-- The network at parameter `ε`. -/
def netAt (N : List (PReaction n)) (ε : ℝ) : List (Reaction n) := N.map (·.at ε)

/-- Admissibility of the total `λ c₀` at `ε`. -/
def PAdm (N : List (PReaction n)) (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ) (i : Fin n)
    (a δ ε l : ℝ) : Prop :=
  ∀ z, IsPosSteady (netAt N ε) z → W.mulVec z = l • c₀ → z i ∈ Icc ((1 - δ) * a) ((1 + δ) * a)

/-! ### Admissibility is first-order -/

section Formula

/-- Coordinates of `ℝ^{2+n}`: `ε`, `λ`, then `z`. -/
noncomputable def vE : MvPolynomial (Fin (2 + n)) ℝ := X (Fin.castAdd n 0)
noncomputable def vL : MvPolynomial (Fin (2 + n)) ℝ := X (Fin.castAdd n 1)
noncomputable def vZ (j : Fin n) : MvPolynomial (Fin (2 + n)) ℝ := X (Fin.natAdd 2 j)

noncomputable def rateP (P : Polynomial ℝ) : MvPolynomial (Fin (2 + n)) ℝ := Polynomial.aeval vE P

noncomputable def monoP (s : Fin n → ℕ) : MvPolynomial (Fin (2 + n)) ℝ := ∏ j, vZ j ^ s j

noncomputable def fieldP (N : List (PReaction n)) (i : Fin n) : MvPolynomial (Fin (2 + n)) ℝ :=
  (N.map fun r => rateP r.rate * monoP r.src * C ((r.tgt i : ℝ) - (r.src i : ℝ))).sum

noncomputable def totP (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ) (r : Fin m) :
    MvPolynomial (Fin (2 + n)) ℝ :=
  ∑ j, C (W r j) * vZ j - vL * C (c₀ r)

variable (ε l : ℝ) (z : Fin n → ℝ)

/-- The point `(ε, λ, z)`. -/
def pt : Fin (2 + n) → ℝ := Fin.append ![ε, l] z

lemma eval_vE : eval (pt ε l z) vE = ε := by simp [vE, pt, Fin.append_left]
lemma eval_vL : eval (pt ε l z) vL = l := by simp [vL, pt, Fin.append_left]
lemma eval_vZ (j : Fin n) : eval (pt ε l z) (vZ j) = z j := by simp [vZ, pt, Fin.append_right]

lemma eval_rateP (P : Polynomial ℝ) : eval (pt ε l z) (rateP P) = P.eval ε := by
  unfold rateP
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_vE]
  have : (eval (pt ε l z)).comp (algebraMap ℝ (MvPolynomial (Fin (2 + n)) ℝ)) = RingHom.id ℝ := by
    ext x; simp
  rw [this]; rfl

lemma eval_monoP (s : Fin n → ℕ) : eval (pt ε l z) (monoP s) = mono z s := by
  simp [monoP, mono, eval_vZ]

lemma eval_fieldP (N : List (PReaction n)) (i : Fin n) :
    eval (pt ε l z) (fieldP N i) = field (netAt N ε) z i := by
  induction N with
  | nil => simp [fieldP, field, netAt]
  | cons r N ih =>
    simp only [fieldP, field, netAt, List.map_cons, List.sum_cons, map_add, map_mul] at ih ⊢
    rw [ih, eval_rateP, eval_monoP, eval_C]; rfl

lemma eval_totP (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ) (r : Fin m) :
    eval (pt ε l z) (totP W c₀ r) = W.mulVec z r - l * c₀ r := by
  simp [totP, eval_vZ, eval_vL, Matrix.mulVec, dotProduct]

/-- The admissibility predicate as a subset of `ℝ^{2+n}`. -/
def AdmBody (N : List (PReaction n)) (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ) (i : Fin n)
    (a δ : ℝ) : Set (Fin (2 + n) → ℝ) :=
  ((⋂ j, {p | 0 < eval p (vZ j)}) ∩ (⋂ j, {p | eval p (fieldP N j) = 0}) ∩
      (⋂ r, {p | eval p (totP W c₀ r) = 0}))ᶜ ∪
    ({p | 0 ≤ eval p (vZ i - C ((1 - δ) * a))} ∩ {p | 0 ≤ eval p (C ((1 + δ) * a) - vZ i)})

lemma AdmBody_def (N : List (PReaction n)) (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ)
    (i : Fin n) (a δ : ℝ) : Def (2 + n) (AdmBody N W c₀ i a δ) := by
  unfold AdmBody
  refine Def.union (Def.compl ((Def.iInter_fin fun j => Def.pos _).inter
    (Def.iInter_fin fun j => Def.zero _) |>.inter (Def.iInter_fin fun r => Def.zero _)))
    ((Def.nonneg _).inter (Def.nonneg _))

/-- The admissibility set in `ℝ²` (coordinates `ε, λ`). -/
def AdmSet (N : List (PReaction n)) (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ) (i : Fin n)
    (a δ : ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∀ z : Fin n → ℝ, Fin.append x z ∈ AdmBody N W c₀ i a δ}

lemma AdmSet_def (N : List (PReaction n)) (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ)
    (i : Fin n) (a δ : ℝ) : Def 2 (AdmSet N W c₀ i a δ) :=
  Def.allN (AdmBody_def N W c₀ i a δ)

lemma mem_AdmSet (N : List (PReaction n)) (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ)
    (i : Fin n) (a δ : ℝ) (x : Fin 2 → ℝ) :
    x ∈ AdmSet N W c₀ i a δ ↔ PAdm N W c₀ i a δ (x 0) (x 1) := by
  have hx : x = ![x 0, x 1] := by funext j; fin_cases j <;> rfl
  simp only [AdmSet, mem_setOf_eq, PAdm]
  refine forall_congr' fun z => ?_
  have hp : Fin.append x z = pt (x 0) (x 1) z := by rw [pt, ← hx]
  rw [hp]
  simp only [AdmBody, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter, mem_setOf_eq,
    eval_vZ, eval_fieldP, eval_totP, map_sub, eval_C, sub_nonneg, mem_Icc]
  constructor
  · rintro h ⟨hpos, hf⟩ hW
    rcases h with h | h
    · exact absurd ⟨⟨hpos, hf⟩, fun r => by rw [hW]; simp⟩ h
    · exact h
  · intro h
    by_cases hc : ((∀ j, 0 < z j) ∧ ∀ j, field (netAt N (x 0)) z j = 0) ∧
        ∀ r, W.mulVec z r - x 1 * c₀ r = 0
    · right; exact h ⟨hc.1.1, hc.1.2⟩ (funext fun r => by
        have := hc.2 r; simp only [Pi.smul_apply, smul_eq_mul]; linarith)
    · left; exact hc

end Formula

/-! ### The window as a supremum -/

/-- `Λ_δ(ε) = sup {Λ ≥ λ₁ : every total λ c₀, λ ∈ [λ₁, Λ], is admissible}` (Definition 2.3). -/
noncomputable def windowSup (Adm : ℝ → Prop) (l₁ : ℝ) : ℝ :=
  sSup {Λ | l₁ ≤ Λ ∧ ∀ l ∈ Icc l₁ Λ, Adm l}

/-- First-order characterization of the window in the finite case. -/
lemma windowSup_iff {Adm : ℝ → Prop} {l₁ : ℝ} (h1 : Adm l₁) (h2 : ∃ l ≥ l₁, ¬ Adm l) (x : ℝ) :
    x = windowSup Adm l₁ ↔ l₁ ≤ x ∧ (∀ l, l₁ ≤ l → l < x → Adm l) ∧
      ∀ L, x < L → ∃ l, l₁ ≤ l ∧ l ≤ L ∧ ¬ Adm l := by
  set T := {Λ | l₁ ≤ Λ ∧ ∀ l ∈ Icc l₁ Λ, Adm l}
  obtain ⟨l₀, hl₀, hn⟩ := h2
  have hne : T.Nonempty := ⟨l₁, le_rfl, fun l hl => by rw [le_antisymm hl.2 hl.1]; exact h1⟩
  have hbdd : BddAbove T := ⟨l₀, fun Λ hΛ => by
    by_contra h; push_neg at h; exact hn (hΛ.2 l₀ ⟨hl₀, h.le⟩)⟩
  have hW1 : l₁ ≤ windowSup Adm l₁ := le_csSup hbdd ⟨le_rfl, fun l hl => by
    rw [le_antisymm hl.2 hl.1]; exact h1⟩
  have below : ∀ l, l₁ ≤ l → l < windowSup Adm l₁ → Adm l := by
    intro l hl hlt
    obtain ⟨Λ, hΛ, hlΛ⟩ := (lt_csSup_iff hbdd hne).1 hlt
    exact hΛ.2 l ⟨hl, hlΛ.le⟩
  have above : ∀ L, windowSup Adm l₁ < L → ∃ l, l₁ ≤ l ∧ l ≤ L ∧ ¬ Adm l := by
    intro L hL
    by_contra h; push_neg at h
    have : L ∈ T := ⟨hW1.trans hL.le, fun l hl => h l hl.1 hl.2⟩
    exact absurd (le_csSup hbdd this) (not_le.2 hL)
  constructor
  · rintro rfl; exact ⟨hW1, below, above⟩
  · rintro ⟨hx1, hxb, hxa⟩
    apply le_antisymm
    · by_contra h; push_neg at h
      obtain ⟨l, hl1, hlL, hl⟩ := above ((windowSup Adm l₁ + x) / 2) (by linarith)
      exact hl (hxb l hl1 (by linarith))
    · by_contra h; push_neg at h
      obtain ⟨l, hl1, hlL, hl⟩ := hxa ((windowSup Adm l₁ + x) / 2) (by linarith)
      exact hl (below l hl1 (by linarith))

/-! ### Derived definable sets -/

lemma snoc2_0 (e : Fin 1 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 2 → ℝ) 0 = e 0 := rfl
lemma snoc2_1 (e : Fin 1 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 2 → ℝ) 1 = t := rfl
lemma snoc3_0 (e : Fin 2 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 3 → ℝ) 0 = e 0 := rfl
lemma snoc3_1 (e : Fin 2 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 3 → ℝ) 1 = e 1 := rfl
lemma snoc3_2 (e : Fin 2 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 3 → ℝ) 2 = t := rfl
lemma snoc4_0 (e : Fin 3 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 4 → ℝ) 0 = e 0 := rfl
lemma snoc4_1 (e : Fin 3 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 4 → ℝ) 1 = e 1 := rfl
lemma snoc4_2 (e : Fin 3 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 4 → ℝ) 2 = e 2 := rfl
lemma snoc4_3 (e : Fin 3 → ℝ) (t : ℝ) : (Fin.snoc e t : Fin 4 → ℝ) 3 = t := rfl

section Derived

variable {P : ℝ → ℝ → Prop} (hP : Def 2 {x : Fin 2 → ℝ | P (x 0) (x 1)})
include hP

omit hP in
lemma def_atom_eq {k : ℕ} (j : Fin k) (c : ℝ) : Def k {x | x j = c} := by
  convert Def.zero (X j - C c) using 1; ext x; simp [sub_eq_zero]

omit hP in
lemma def_atom_le {k : ℕ} (j : Fin k) (c : ℝ) : Def k {x | c ≤ x j} := by
  convert Def.nonneg (X j - C c) using 1; ext x; simp

omit hP in
lemma def_atom_lt {k : ℕ} (j j' : Fin k) : Def k {x | x j < x j'} := by
  convert Def.pos (X j' - X j) using 1; ext x; simp

omit hP in
lemma def_atom_le' {k : ℕ} (j j' : Fin k) : Def k {x | x j ≤ x j'} := by
  convert Def.nonneg (X j' - X j) using 1; ext x; simp

omit hP in
lemma def_atom_lt_c {k : ℕ} (j : Fin k) (c : ℝ) : Def k {x | x j < c} := by
  convert Def.pos (C c - X j) using 1; ext x; simp

omit hP in
lemma def_atom_gt_c {k : ℕ} (j : Fin k) (c : ℝ) : Def k {x | c < x j} := by
  convert Def.pos (X j - C c) using 1; ext x; simp

lemma def_noWindow (l₁ : ℝ) : Def 1 {e | ¬ P (e 0) l₁} := by
  have := ((def_atom_eq (1 : Fin 2) l₁).inter hP.compl).proj
  convert this using 1; ext e
  simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
  exact ⟨fun h => ⟨l₁, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩

lemma def_infWindow (l₁ : ℝ) : Def 1 {e | ∀ l, l₁ ≤ l → P (e 0) l} := by
  have := (((def_atom_le (1 : Fin 2) l₁).compl).union hP).allproj
  convert this using 1; ext e
  simp only [mem_setOf_eq, mem_union, mem_compl_iff]
  exact forall_congr' fun t => by tauto

lemma def_finWindow (l₁ : ℝ) : Def 1 {e | P (e 0) l₁ ∧ ∃ l, l₁ ≤ l ∧ ¬ P (e 0) l} := by
  have h1 : Def 1 {e | P (e 0) l₁} := by
    have := (def_noWindow hP l₁).compl; convert this using 1; ext e; simp only [mem_setOf_eq,
      mem_compl_iff, not_not]
  have h2 := ((def_atom_le (1 : Fin 2) l₁).inter hP.compl).proj
  convert h1.inter h2 using 1

/-- The graph of the window, by `windowSup_iff`. -/
lemma def_graph (l₁ ε₀ : ℝ) : Def 2 {p | 0 < p 0 ∧ p 0 < ε₀ ∧ l₁ ≤ p 1 ∧
    (∀ l, l₁ ≤ l → l < p 1 → P (p 0) l) ∧ ∀ L, p 1 < L → ∃ l, l₁ ≤ l ∧ l ≤ L ∧ ¬ P (p 0) l} := by
  -- `P (p 0) l` with `l` in coordinate 2 of `ℝ³` and in coordinate 3 of `ℝ⁴`
  have hP3 : Def 3 {y : Fin 3 → ℝ | P (y 0) (y 2)} := by
    have := hP.preimage (k' := 3) ![0, 2]; convert this using 1
  have hP4 : Def 4 {y : Fin 4 → ℝ | P (y 0) (y 3)} := by
    have := hP.preimage (k' := 4) ![0, 3]; convert this using 1
  have A : Def 2 {p : Fin 2 → ℝ | ∀ l, l₁ ≤ l → l < p 1 → P (p 0) l} := by
    have := ((((def_atom_le (2 : Fin 3) l₁).inter (def_atom_lt (2 : Fin 3) 1)).compl).union
      hP3).allproj
    convert this using 1; ext p
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]
    exact forall_congr' fun t => by tauto
  have B : Def 2 {p : Fin 2 → ℝ | ∀ L, p 1 < L → ∃ l, l₁ ≤ l ∧ l ≤ L ∧ ¬ P (p 0) l} := by
    have inner : Def 3 {y : Fin 3 → ℝ | ∃ l, l₁ ≤ l ∧ l ≤ y 2 ∧ ¬ P (y 0) l} := by
      have := (((def_atom_le (3 : Fin 4) l₁).inter (def_atom_le' (3 : Fin 4) 2)).inter
        hP4.compl).proj
      convert this using 1; ext y
      simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨l, h1, h2, h3⟩ => ⟨l, ⟨h1, h2⟩, h3⟩, fun ⟨l, ⟨h1, h2⟩, h3⟩ => ⟨l, h1, h2, h3⟩⟩
    have := (((def_atom_lt (1 : Fin 3) 2).compl).union inner).allproj
    convert this using 1; ext p
    simp only [mem_setOf_eq, mem_union, mem_compl_iff]
    exact forall_congr' fun t => by tauto
  have := ((((def_atom_gt_c (0 : Fin 2) 0).inter (def_atom_lt_c (0 : Fin 2) ε₀)).inter
    (def_atom_le (1 : Fin 2) l₁)).inter A).inter B
  convert this using 1; ext p
  simp only [mem_setOf_eq, mem_inter_iff]; tauto

end Derived

/-- Germ dichotomy at `0⁺` for definable subsets of `ℝ`. -/
lemma germ (hOM : OMinimal) {S : Set (Fin 1 → ℝ)} (hS : Def 1 S) :
    ∃ ε₀ > 0, (∀ e ∈ Ioo 0 ε₀, (fun _ => e) ∈ S) ∨ (∀ e ∈ Ioo 0 ε₀, (fun _ => e) ∉ S) := by
  classical
  obtain ⟨F, hF⟩ := hOM S hS
  set Fp := F.filter (0 < ·)
  set ε₀ := if h : Fp.Nonempty then Fp.min' h else 1
  have hε₀ : 0 < ε₀ := by
    simp only [ε₀]; split_ifs with h
    · exact (Finset.mem_filter.1 (Fp.min'_mem h)).2
    · norm_num
  refine ⟨ε₀, hε₀, hF 0 ε₀ hε₀ fun x hx hxI => ?_⟩
  have hxp : x ∈ Fp := Finset.mem_filter.2 ⟨hx, hxI.1⟩
  have hne : Fp.Nonempty := ⟨x, hxp⟩
  have : ε₀ ≤ x := by simp only [ε₀, dif_pos hne]; exact Fp.min'_le x hxp
  linarith [hxI.2]

/-- From a Puiseux expansion of a function bounded below by `l₁ > 0` to the two asymptotic
regimes of Theorem 5.1. -/
lemma puiseux_asymptotics {f : ℝ → ℝ} {l₁ ε₁ : ℝ} (hl₁ : 0 < l₁) (hε₁ : 0 < ε₁)
    (hf : ∀ ε ∈ Ioo 0 ε₁, l₁ ≤ f ε) {q : ℕ} (hq : 0 < q) {j₀ : ℤ} {φ : ℝ → ℝ}
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 ≠ 0)
    (hexp : ∀ ε ∈ Ioo 0 ε₁, f ε = ε ^ ((j₀ : ℝ) / q) * φ (ε ^ ((1 : ℝ) / q))) :
    (∃ L, l₁ ≤ L ∧ Tendsto f (𝓝[>] 0) (𝓝 L)) ∨
      (Tendsto f (𝓝[>] 0) atTop ∧
        ∃ K > 0, ∃ γ : ℚ, 0 < γ ∧ Tendsto (fun ε => ε ^ (γ : ℝ) * f ε) (𝓝[>] 0) (𝓝 K)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₁ := Ioo_mem_nhdsGT hε₁
  -- `t = ε^{1/q} → 0` and `φ(t) → φ(0)`
  have ht : Tendsto (fun ε : ℝ => ε ^ ((1 : ℝ) / q)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 ((1 : ℝ) / q) (Or.inr (by positivity))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow (inv_ne_zero hq'.ne')] using this
  have hφt : Tendsto (fun ε : ℝ => φ (ε ^ ((1 : ℝ) / q))) (𝓝[>] 0) (𝓝 (φ 0)) :=
    hφ.tendsto.comp ht
  have hfl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), l₁ ≤ f ε := hev.mono fun ε h => hf ε h
  rcases lt_trichotomy j₀ 0 with hj | hj | hj
  · -- `j₀ < 0`: `Λ ~ φ(0) ε^{-γ}`, `γ = -j₀/q`
    right
    set γ : ℚ := (-j₀ : ℚ) / q
    have hγ : 0 < γ := div_pos (by exact_mod_cast neg_pos.2 hj) (by exact_mod_cast hq)
    have hγr : (γ : ℝ) = -(j₀ : ℝ) / q := by simp [γ]
    have hprod : Tendsto (fun ε => ε ^ (γ : ℝ) * f ε) (𝓝[>] 0) (𝓝 (φ 0)) := by
      refine hφt.congr' ?_
      filter_upwards [hev] with ε hε
      rw [hexp ε hε, ← mul_assoc, ← Real.rpow_add hε.1, hγr]
      rw [show -(j₀ : ℝ) / q + j₀ / q = 0 by ring, Real.rpow_zero, one_mul]
    have hK : 0 < φ 0 := by
      have h0 : 0 ≤ φ 0 := ge_of_tendsto hprod (by
        filter_upwards [hev] with ε hε
        exact mul_nonneg (Real.rpow_nonneg hε.1.le _) (hl₁.le.trans (hf ε hε)))
      exact lt_of_le_of_ne h0 (Ne.symm hφ0)
    refine ⟨?_, φ 0, hK, γ, hγ, hprod⟩
    have hneg : Tendsto (fun ε : ℝ => ε ^ (-(γ : ℝ))) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop (by exact_mod_cast hγ : (0 : ℝ) < γ)).comp
        tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Function.comp, Real.inv_rpow (le_of_lt hε), Real.rpow_neg (le_of_lt hε)]
    refine (hneg.atTop_mul_pos hK hprod).congr' ?_
    filter_upwards [hev] with ε hε
    rw [← mul_assoc, ← Real.rpow_add hε.1, neg_add_cancel, Real.rpow_zero, one_mul]
  · -- `j₀ = 0`: finite limit
    left
    subst hj
    refine ⟨φ 0, ge_of_tendsto (hφt.congr' ?_) hfl, hφt.congr' ?_⟩ <;>
    · filter_upwards [hev] with ε hε
      rw [hexp ε hε]; simp
  · -- `j₀ > 0` is impossible: `Λ → 0`
    exfalso
    have hz : Tendsto (fun ε : ℝ => ε ^ ((j₀ : ℝ) / q)) (𝓝[>] 0) (𝓝 0) := by
      have hc := Real.continuousAt_rpow_const 0 ((j₀ : ℝ) / q) (Or.inr (by
        have : (0 : ℝ) < j₀ := by exact_mod_cast hj
        positivity))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow (by
        have : (0 : ℝ) < j₀ := by exact_mod_cast hj
        positivity : (j₀ : ℝ) / q ≠ 0)] using this
    have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (0 * φ 0)) := by
      refine (hz.mul hφt).congr' ?_
      filter_upwards [hev] with ε hε; rw [hexp ε hε]
    rw [zero_mul] at hf0
    have := ge_of_tendsto hf0 hfl
    linarith

/-- **Theorem 5.1.** Fix a mass-action network whose rate constants are polynomials in `ε`,
a species `i`, `a* > 0`, `δ`, `c₀` and `λ₁ > 0`. Assuming the two classical facts `OMinimal` and
`PuiseuxProp`, there is `ε₀ > 0` such that on `(0, ε₀)` the ray has no window for every `ε`,
an infinite window for every `ε`, or a finite window for every `ε`. In the finite case
`Λ_δ(ε)` has a limit in `[λ₁, ∞]`, and if the limit is `∞` there are `K > 0` and a positive
rational `γ` with `Λ_δ(ε) = K ε^{-γ}(1 + o(1))`. -/
theorem rational_window (hOM : OMinimal) (hPu : PuiseuxProp) (N : List (PReaction n))
    (W : Matrix (Fin m) (Fin n) ℝ) (c₀ : Fin m → ℝ) (i : Fin n) {a δ l₁ : ℝ} (hl₁ : 0 < l₁) :
    ∃ ε₀ > 0,
      (∀ ε ∈ Ioo 0 ε₀, NoWindow (PAdm N W c₀ i a δ ε) l₁) ∨
      (∀ ε ∈ Ioo 0 ε₀, IsInfiniteWindow (PAdm N W c₀ i a δ ε) l₁) ∨
      ((∀ ε ∈ Ioo 0 ε₀, PAdm N W c₀ i a δ ε l₁ ∧ ∃ l ≥ l₁, ¬ PAdm N W c₀ i a δ ε l) ∧
        ((∃ L, l₁ ≤ L ∧
            Tendsto (fun ε => windowSup (PAdm N W c₀ i a δ ε) l₁) (𝓝[>] 0) (𝓝 L)) ∨
          (Tendsto (fun ε => windowSup (PAdm N W c₀ i a δ ε) l₁) (𝓝[>] 0) atTop ∧
            ∃ K > 0, ∃ γ : ℚ, 0 < γ ∧
              Tendsto (fun ε => ε ^ (γ : ℝ) * windowSup (PAdm N W c₀ i a δ ε) l₁)
                (𝓝[>] 0) (𝓝 K)))) := by
  set P : ℝ → ℝ → Prop := PAdm N W c₀ i a δ
  have hP : Def 2 {x : Fin 2 → ℝ | P (x 0) (x 1)} := by
    convert AdmSet_def N W c₀ i a δ using 1
    ext x; exact (mem_AdmSet N W c₀ i a δ x).symm
  obtain ⟨e1, he1, h1⟩ := germ hOM (def_noWindow hP l₁)
  obtain ⟨e2, he2, h2⟩ := germ hOM (def_infWindow hP l₁)
  obtain ⟨e3, he3, h3⟩ := germ hOM (def_finWindow hP l₁)
  set ε₀ := min e1 (min e2 e3)
  have hε₀ : 0 < ε₀ := lt_min he1 (lt_min he2 he3)
  have s1 : ∀ ε ∈ Ioo 0 ε₀, ε ∈ Ioo 0 e1 := fun ε h => ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
  have s2 : ∀ ε ∈ Ioo 0 ε₀, ε ∈ Ioo 0 e2 := fun ε h =>
    ⟨h.1, h.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have s3 : ∀ ε ∈ Ioo 0 ε₀, ε ∈ Ioo 0 e3 := fun ε h =>
    ⟨h.1, h.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have mid : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨by linarith, by linarith⟩
  rcases h1 with h1 | h1
  · exact ⟨ε₀, hε₀, Or.inl fun ε hε => h1 ε (s1 ε hε)⟩
  rcases h2 with h2 | h2
  · exact ⟨ε₀, hε₀, Or.inr (Or.inl fun ε hε => h2 ε (s2 ε hε))⟩
  rcases h3 with h3 | h3
  swap
  · -- all three germs empty: impossible
    exfalso
    have a1 := h1 _ (s1 _ mid); have a2 := h2 _ (s2 _ mid); have a3 := h3 _ (s3 _ mid)
    have a1' : P (ε₀ / 2) l₁ := by by_contra h; exact a1 h
    have a2' : ∃ l, l₁ ≤ l ∧ ¬ P (ε₀ / 2) l := by
      by_contra h; push_neg at h; exact a2 h
    exact a3 ⟨a1', a2'⟩
  -- finite windows near `0`
  have hfin : ∀ ε ∈ Ioo 0 ε₀, P ε l₁ ∧ ∃ l ≥ l₁, ¬ P ε l := fun ε hε => by
    obtain ⟨ha, l, hl, hnl⟩ := h3 ε (s3 ε hε)
    exact ⟨ha, l, hl, hnl⟩
  refine ⟨ε₀, hε₀, Or.inr (Or.inr ⟨hfin, ?_⟩)⟩
  set f : ℝ → ℝ := fun ε => windowSup (P ε) l₁
  have hgraph : Def 2 {p : Fin 2 → ℝ | 0 < p 0 ∧ p 0 < ε₀ ∧ p 1 = f (p 0)} := by
    convert def_graph hP l₁ ε₀ using 1
    ext p
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨ha, hb⟩ := hfin (p 0) ⟨h0, h1⟩
      exact ⟨h0, h1, (windowSup_iff ha hb (p 1)).1 h2⟩
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨ha, hb⟩ := hfin (p 0) ⟨h0, h1⟩
      exact ⟨h0, h1, (windowSup_iff ha hb (p 1)).2 h2⟩
  have hlow : ∀ ε ∈ Ioo 0 ε₀, l₁ ≤ f ε := fun ε hε => by
    obtain ⟨ha, hb⟩ := hfin ε hε
    exact ((windowSup_iff ha hb (f ε)).1 rfl).1
  obtain ⟨ε₁, hε₁, hcase⟩ := hPu f ε₀ hε₀ hgraph
  set ε₂ := min ε₀ ε₁
  have hε₂ : 0 < ε₂ := lt_min hε₀ hε₁
  have sub0 : ∀ ε ∈ Ioo 0 ε₂, ε ∈ Ioo 0 ε₀ := fun ε h => ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
  have sub1 : ∀ ε ∈ Ioo 0 ε₂, ε ∈ Ioo 0 ε₁ := fun ε h => ⟨h.1, h.2.trans_le (min_le_right _ _)⟩
  rcases hcase with hzero | ⟨q, hq, j₀, φ, hφ, hφ0, hexp⟩
  · exfalso
    have := hlow (ε₂ / 2) (sub0 _ ⟨by linarith, by linarith⟩)
    rw [hzero _ (sub1 _ ⟨by linarith, by linarith⟩)] at this
    linarith
  · exact puiseux_asymptotics hl₁ hε₂ (fun ε h => hlow ε (sub0 ε h)) hq hφ hφ0
      (fun ε h => hexp ε (sub1 ε h))

end ACR
