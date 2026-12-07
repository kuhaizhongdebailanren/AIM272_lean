import ACRLifetime.Potential

/-!
# The finite case (Theorem 2.3 of arXiv:2612.00935)

The neighbourhood `S = S_{k-1}` is finite; we index its states by a finite type `α`. The idealized
rates `q₀` never leave `S` (Lemma 2.1), the added reverse rates are `ε q₁` inside `S` and
`ε r₁` out of `S`. The level function `d` and the committed set `C` satisfy the conclusions of
Lemma 2.1. The mean exit time `E_x T` is the solution `h` of the Poisson equation
`L_ε h = -1` (Norris, Theorem 3.3.3; the solution is unique by `poisson_existsUnique`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ACR.Lifetime

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Rates and levels of the neighbourhood `S`. -/
structure FinData (α : Type*) where
  q₀ : α → α → ℝ
  q₁ : α → α → ℝ
  r₁ : α → ℝ
  C : Set α
  d : α → ℕ
  k : ℕ

/-- `y` can leave `S` along a path with at most `j` steps of cost one. -/
inductive ExitCost (D : FinData α) : ℕ → α → Prop
  | exit {j y} : 0 < D.r₁ y → 1 ≤ j → ExitCost D j y
  | step0 {j y z} : 0 < D.q₀ y z → ExitCost D j z → ExitCost D j y
  | step1 {j y z} : 0 < D.q₁ y z → ExitCost D j z → ExitCost D (j + 1) y

/-- The hypotheses of Theorem 2.3, in the form provided by Lemma 2.1. -/
structure FinData.Hyp (D : FinData α) : Prop where
  q0nn : ∀ a b, 0 ≤ D.q₀ a b
  q1nn : ∀ a b, 0 ≤ D.q₁ a b
  r1nn : ∀ a, 0 ≤ D.r₁ a
  k1 : 1 ≤ D.k
  d0 : ∀ y, D.d y = 0 ↔ y ∈ D.C
  dle : ∀ y, D.d y ≤ D.k - 1
  L0 : ∀ y z, 0 < D.q₀ y z → D.d z ≤ D.d y
  L1 : ∀ y z, 0 < D.q₁ y z → D.d z ≤ D.d y + 1
  Lexit : ∀ y, 0 < D.r₁ y → D.k ≤ D.d y + 1
  /-- `C` is the only closed class of `Q₀` in `S`: everything reaches `C` … -/
  reach : ∀ y, ∃ c ∈ D.C, Relation.ReflTransGen (fun a b => 0 < D.q₀ a b) y c
  /-- … and `C` is irreducible under `Q₀`. -/
  irr : ∀ c ∈ D.C, ∀ c' ∈ D.C, Relation.ReflTransGen (fun a b => 0 < D.q₀ a b) c c'
  /-- `S_k ≠ S_{k-1}`: some path leaves `S` with `k` steps of cost one. -/
  exitPath : ∃ c ∈ D.C, ExitCost D D.k c

namespace FinData

variable (D : FinData α)

/-- The rates of the completed chain inside `S`. -/
def qε (ε : ℝ) (y z : α) : ℝ := D.q₀ y z + ε * D.q₁ y z
/-- The exit rates of the completed chain. -/
def rε (ε : ℝ) (y : α) : ℝ := ε * D.r₁ y

variable {D} (hD : D.Hyp)
include hD

lemma qε_nn {ε : ℝ} (he : 0 ≤ ε) (a b : α) : 0 ≤ D.qε ε a b := by
  have := hD.q0nn a b; have := hD.q1nn a b; unfold qε; positivity
lemma rε_nn {ε : ℝ} (he : 0 ≤ ε) (a : α) : 0 ≤ D.rε ε a := by
  have := hD.r1nn a; unfold rε; positivity

lemma exitCost_of_reach {j : ℕ} {y c : α}
    (h : Relation.ReflTransGen (fun a b => 0 < D.q₀ a b) y c) (hc : ExitCost D j c) :
    ExitCost D j y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hc
  | head hab _ ih => exact ExitCost.step0 hab ih

/-- From every state some path leaves `S` with at most `k` steps of cost one. -/
lemma exitCost_all (y : α) : ExitCost D D.k y := by
  obtain ⟨c₀, hc₀, hpath⟩ := hD.exitPath
  obtain ⟨c, hc, hyc⟩ := hD.reach y
  exact exitCost_of_reach hD hyc (exitCost_of_reach hD (hD.irr c hc c₀ hc₀) hpath)

lemma transient {ε : ℝ} (he : 0 < ε) : Transient (D.qε ε) (D.rε ε) := by
  intro y
  have : ∀ j y, ExitCost D j y → ∃ z, Relation.ReflTransGen (fun a b => 0 < D.qε ε a b) y z ∧
      0 < D.rε ε z := by
    intro j y h
    induction h with
    | exit hr _ => exact ⟨_, .refl, by unfold rε; positivity⟩
    | @step0 j y z' hq _ ih =>
      obtain ⟨z, hz, hr⟩ := ih
      refine ⟨z, Relation.ReflTransGen.head ?_ hz, hr⟩
      have := hD.q1nn y z'; unfold qε; nlinarith
    | @step1 j y z' hq _ ih =>
      obtain ⟨z, hz, hr⟩ := ih
      refine ⟨z, Relation.ReflTransGen.head ?_ hz, hr⟩
      have := hD.q0nn y z'; unfold qε; nlinarith
  exact this _ y (exitCost_all hD y)

/-! ### Upper bound -/

/-- A uniform bound for the total rate out of a state, `ε ≤ 1`. -/
def Qbar : ℝ := ∑ y, (∑ z, (D.q₀ y z + D.q₁ y z) + D.r₁ y) + 1

lemma Qbar_pos : 0 < D.Qbar := by
  unfold Qbar
  have : 0 ≤ ∑ y, (∑ z, (D.q₀ y z + D.q₁ y z) + D.r₁ y) :=
    Finset.sum_nonneg fun y _ => add_nonneg (Finset.sum_nonneg fun z _ =>
      add_nonneg (hD.q0nn y z) (hD.q1nn y z)) (hD.r1nn y)
  linarith

lemma qt_le {ε : ℝ} (he1 : ε ≤ 1) (y : α) :
    ∑ z, D.qε ε y z + D.rε ε y ≤ D.Qbar := by
  have h1 : ∑ z, D.qε ε y z + D.rε ε y ≤ ∑ z, (D.q₀ y z + D.q₁ y z) + D.r₁ y := by
    unfold qε rε
    apply add_le_add
    · exact Finset.sum_le_sum fun z _ => by
        have := hD.q1nn y z; nlinarith
    · have := hD.r1nn y; nlinarith
  have h2 : ∑ z, (D.q₀ y z + D.q₁ y z) + D.r₁ y ≤
      ∑ y, (∑ z, (D.q₀ y z + D.q₁ y z) + D.r₁ y) :=
    Finset.single_le_sum (f := fun y => ∑ z, (D.q₀ y z + D.q₁ y z) + D.r₁ y)
      (fun y _ => add_nonneg (Finset.sum_nonneg fun z _ =>
        add_nonneg (hD.q0nn y z) (hD.q1nn y z)) (hD.r1nn y)) (mem_univ y)
  unfold Qbar; linarith

omit hD in
/-- The key inequality from the Poisson equation: with `g = H - h`,
`q_tot(y) g(y) ≥ q(y,z₀) g(z₀) + r(y) H - 1`. -/
lemma key_ineq {q : α → α → ℝ} {r : α → ℝ} (hq : ∀ a b, 0 ≤ q a b) {h : α → ℝ}
    (hh : ∀ y, gen q r h y = -1) {H : ℝ} (hH : ∀ y, h y ≤ H) (y z₀ : α) :
    q y z₀ * (H - h z₀) + r y * H - 1 ≤ (∑ z, q y z + r y) * (H - h y) := by
  have e := hh y
  unfold gen at e
  have : (∑ z, q y z + r y) * (H - h y) = r y * H + ∑ z, q y z * (H - h z) - 1 := by
    have : ∑ z, q y z * (H - h z) = ∑ z, q y z * H - ∑ z, q y z * h z := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e' : ∑ z, q y z * (h z - h y) = ∑ z, q y z * h z - (∑ z, q y z) * h y := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, ← Finset.sum_mul]; rw [e'] at e; linarith
  rw [this]
  have hle : q y z₀ * (H - h z₀) ≤ ∑ z, q y z * (H - h z) :=
    Finset.single_le_sum (f := fun z => q y z * (H - h z))
      (fun z _ => mul_nonneg (hq y z) (by linarith [hH z])) (mem_univ z₀)
  linarith

omit hD in
lemma div_helper {g X qt Q : ℝ} (hg : 0 ≤ g) (hqt : 0 < qt) (hQ : qt ≤ Q) (h : X ≤ qt * g) :
    X / Q ≤ g := by
  have hQ0 : 0 < Q := hqt.trans_le hQ
  rcases le_or_gt X 0 with hX | hX
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hX hQ0.le) hg
  · rw [div_le_iff₀ hQ0]
    calc X ≤ qt * g := h
      _ ≤ Q * g := mul_le_mul_of_nonneg_right hQ hg
      _ = g * Q := by ring

/-- The invariant along an exit path: `g(y) ≥ a ε^j H - b`. -/
lemma upper_inv {j : ℕ} {y : α} (hy : ExitCost D j y) :
    ∃ a > 0, ∃ b ≥ 0, ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : α → ℝ,
      (∀ y, gen (D.qε ε) (D.rε ε) h y = -1) → ∀ H, (∀ y, h y ≤ H) → 0 ≤ H →
      a * ε ^ j * H - b ≤ H - h y := by
  have hQ := Qbar_pos hD
  induction hy with
  | @exit j y hr hj =>
    refine ⟨D.r₁ y / D.Qbar, div_pos hr hQ, 1 / D.Qbar, by positivity, ?_⟩
    intro ε he he1 h hh H hH hH0
    have hk := key_ineq (hq := qε_nn hD he.le) hh hH y y
    have hg : 0 ≤ H - h y := by linarith [hH y]
    have hqt : 0 < ∑ z, D.qε ε y z + D.rε ε y := by
      have := Finset.sum_nonneg fun z (_ : z ∈ univ) => qε_nn hD he.le y z
      have : 0 < D.rε ε y := by unfold rε; positivity
      linarith
    have h1 : D.rε ε y * H - 1 ≤ (∑ z, D.qε ε y z + D.rε ε y) * (H - h y) := by
      have := mul_nonneg (qε_nn hD he.le y y) hg; linarith
    have h2 := div_helper hg hqt (qt_le hD he1 y) h1
    have hεj : ε ^ j ≤ ε := by
      calc ε ^ j ≤ ε ^ 1 := pow_le_pow_of_le_one he.le he1 hj
        _ = ε := pow_one ε
    calc D.r₁ y / D.Qbar * ε ^ j * H - 1 / D.Qbar
        ≤ D.r₁ y / D.Qbar * ε * H - 1 / D.Qbar := by
          have : 0 ≤ D.r₁ y / D.Qbar * H := by positivity
          nlinarith
      _ = (D.rε ε y * H - 1) / D.Qbar := by unfold rε; field_simp
      _ ≤ H - h y := h2
  | @step0 j y z hq _ ih =>
    obtain ⟨a, ha, b, hb, hinv⟩ := ih
    refine ⟨D.q₀ y z * a / D.Qbar, by positivity, (D.q₀ y z * b + 1) / D.Qbar, by positivity, ?_⟩
    intro ε he he1 h hh H hH hH0
    have hk := key_ineq (hq := qε_nn hD he.le) hh hH y z
    have hgz := hinv ε he he1 h hh H hH hH0
    have hg : 0 ≤ H - h y := by linarith [hH y]
    have hgz0 : 0 ≤ H - h z := by linarith [hH z]
    have hqz : D.q₀ y z ≤ D.qε ε y z := by
      have := hD.q1nn y z; unfold qε; nlinarith
    have hqt : 0 < ∑ z, D.qε ε y z + D.rε ε y := by
      have h1 := Finset.single_le_sum (f := fun z => D.qε ε y z)
        (fun z _ => qε_nn hD he.le y z) (mem_univ z)
      have := rε_nn hD he.le y; simp only at h1; linarith
    have h1 : D.q₀ y z * (H - h z) - 1 ≤ (∑ z, D.qε ε y z + D.rε ε y) * (H - h y) := by
      have := mul_le_mul_of_nonneg_right hqz hgz0
      have := mul_nonneg (rε_nn hD he.le y) hH0
      linarith
    have h2 := div_helper hg hqt (qt_le hD he1 y) h1
    calc D.q₀ y z * a / D.Qbar * ε ^ j * H - (D.q₀ y z * b + 1) / D.Qbar
        = (D.q₀ y z * (a * ε ^ j * H - b) - 1) / D.Qbar := by ring
      _ ≤ (D.q₀ y z * (H - h z) - 1) / D.Qbar := by
          apply div_le_div_of_nonneg_right _ hQ.le
          have := mul_le_mul_of_nonneg_left hgz hq.le
          linarith
      _ ≤ H - h y := h2
  | @step1 j y z hq _ ih =>
    obtain ⟨a, ha, b, hb, hinv⟩ := ih
    refine ⟨D.q₁ y z * a / D.Qbar, by positivity, (D.q₁ y z * b + 1) / D.Qbar, by positivity, ?_⟩
    intro ε he he1 h hh H hH hH0
    have hk := key_ineq (hq := qε_nn hD he.le) hh hH y z
    have hgz := hinv ε he he1 h hh H hH hH0
    have hg : 0 ≤ H - h y := by linarith [hH y]
    have hgz0 : 0 ≤ H - h z := by linarith [hH z]
    have hqz : ε * D.q₁ y z ≤ D.qε ε y z := by
      have := hD.q0nn y z; unfold qε; linarith
    have hqt : 0 < ∑ z, D.qε ε y z + D.rε ε y := by
      have h1 := Finset.single_le_sum (f := fun z => D.qε ε y z)
        (fun z _ => qε_nn hD he.le y z) (mem_univ z)
      have := rε_nn hD he.le y
      have : 0 < ε * D.q₁ y z := by positivity
      simp only at h1; linarith
    have h1 : ε * D.q₁ y z * (H - h z) - 1 ≤ (∑ z, D.qε ε y z + D.rε ε y) * (H - h y) := by
      have := mul_le_mul_of_nonneg_right hqz hgz0
      have := mul_nonneg (rε_nn hD he.le y) hH0
      linarith
    have h2 := div_helper hg hqt (qt_le hD he1 y) h1
    calc D.q₁ y z * a / D.Qbar * ε ^ (j + 1) * H - (D.q₁ y z * b + 1) / D.Qbar
        = (ε * D.q₁ y z * (a * ε ^ j * H) - (D.q₁ y z * b + 1)) / D.Qbar := by
          rw [pow_succ]; ring
      _ ≤ (ε * D.q₁ y z * (a * ε ^ j * H - b) - 1) / D.Qbar := by
          have : ε * D.q₁ y z * b ≤ D.q₁ y z * b := by
            have : 0 ≤ D.q₁ y z * b := by positivity
            nlinarith
          apply div_le_div_of_nonneg_right _ hQ.le
          nlinarith
      _ ≤ (ε * D.q₁ y z * (H - h z) - 1) / D.Qbar := by
          apply div_le_div_of_nonneg_right _ hQ.le
          have := mul_le_mul_of_nonneg_left hgz (by positivity : 0 ≤ ε * D.q₁ y z)
          linarith
      _ ≤ H - h y := h2

lemma nonempty : Nonempty α := by
  obtain ⟨c, -, -⟩ := hD.exitPath; exact ⟨c⟩

/-- **Theorem 2.3, upper bound.** `E_x T ≤ C' ε^{-k}` for all `x` and `0 < ε ≤ 1`. -/
theorem upper_bound : ∃ Cu > 0, ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : α → ℝ,
    (∀ y, gen (D.qε ε) (D.rε ε) h y = -1) → ∀ y, h y ≤ Cu / ε ^ D.k := by
  classical
  haveI := nonempty hD
  have hinv := fun y => upper_inv hD (exitCost_all hD y)
  choose a ha b hb hab using hinv
  set amin := univ.inf' univ_nonempty a
  set bmax := univ.sup' univ_nonempty b
  have hamin : 0 < amin := by
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' univ_nonempty a
    show 0 < univ.inf' univ_nonempty a
    rw [hy]; exact ha y
  have hbmax : 0 ≤ bmax := le_trans (hb (Classical.arbitrary α))
    (Finset.le_sup' b (mem_univ _))
  refine ⟨bmax / amin + 1, by positivity, ?_⟩
  intro ε he he1 h hh y
  have hnn := poisson_nonneg (qε_nn hD he.le) (rε_nn hD he.le) (transient hD he) hh
  obtain ⟨ys, -, hys⟩ := Finset.exists_max_image univ h univ_nonempty
  set H := h ys
  have hH : ∀ y, h y ≤ H := fun y => hys y (mem_univ y)
  have hH0 : 0 ≤ H := hnn ys
  have key := hab ys ε he he1 h hh H hH hH0
  have h1 : amin * ε ^ D.k * H ≤ bmax := by
    have : amin ≤ a ys := Finset.inf'_le a (mem_univ _)
    have : b ys ≤ bmax := Finset.le_sup' b (mem_univ _)
    have : amin * ε ^ D.k * H ≤ a ys * ε ^ D.k * H := by
      apply mul_le_mul_of_nonneg_right _ hH0
      exact mul_le_mul_of_nonneg_right ‹amin ≤ a ys› (by positivity)
    simp only [H, sub_self] at key
    linarith
  have hεk : 0 < ε ^ D.k := by positivity
  calc h y ≤ H := hH y
    _ ≤ bmax / amin / ε ^ D.k := by
        rw [le_div_iff₀ hεk, le_div_iff₀ hamin]; linarith
    _ ≤ (bmax / amin + 1) / ε ^ D.k := by
        apply div_le_div_of_nonneg_right _ hεk.le; linarith

/-! ### Lower bound -/

/-- The idealized chain killed on `C`. -/
noncomputable def qC (y z : α) : ℝ := by classical exact if y ∈ D.C then 0 else D.q₀ y z
noncomputable def rC (y : α) : ℝ := by classical exact if y ∈ D.C then 1 else 0
noncomputable def gC (y : α) : ℝ := by classical exact if y ∈ D.C then 0 else -1

lemma transient_C : Transient D.qC D.rC := by
  classical
  intro y
  obtain ⟨c, hc, hyc⟩ := hD.reach y
  induction hyc using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨c, .refl, by simp [rC, hc]⟩
  | @head y y' hyy' _ ih =>
    by_cases hy : y ∈ D.C
    · exact ⟨y, .refl, by simp [rC, hy]⟩
    · obtain ⟨z, hz, hr⟩ := ih
      exact ⟨z, Relation.ReflTransGen.head (by simp [qC, hy, hyy']) hz, hr⟩

/-- `m(y) = E⁰_y τ_C`, the mean time of the idealized chain to reach `C`. -/
lemma exists_m : ∃ m : α → ℝ, (∀ y, 0 ≤ m y) ∧ (∀ y ∈ D.C, m y = 0) ∧
    ∀ y, y ∉ D.C → ∑ z, D.q₀ y z * (m z - m y) = -1 := by
  classical
  have hqC : ∀ a b, 0 ≤ D.qC a b := fun a b => by
    unfold qC; split_ifs <;> simp [hD.q0nn]
  have hrC : ∀ a, 0 ≤ D.rC a := fun a => by unfold rC; split_ifs <;> norm_num
  obtain ⟨m, hm, -⟩ := poisson_existsUnique hqC hrC (transient_C hD) D.gC
  have hmC : ∀ y ∈ D.C, m y = 0 := fun y hy => by
    have := hm y; simp [gen, qC, rC, gC, hy] at this; exact this
  refine ⟨m, fun y => ?_, hmC, fun y hy => ?_⟩
  · have := max_principle hqC hrC (transient_C hD) (f := -m) fun y => by
      rw [gen_neg, hm y]; unfold gC; split_ifs <;> norm_num
    simpa using this y
  · have := hm y; simp [gen, qC, rC, gC, hy] at this; exact this

/-- **Theorem 2.3, lower bound.** `E_x T ≥ c ε^{-k}` for `x ∈ C` and small `ε`. -/
theorem lower_bound : ∃ cl > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ h : α → ℝ,
    (∀ y, gen (D.qε ε) (D.rε ε) h y = -1) → ∀ x ∈ D.C, cl / ε ^ D.k ≤ h x := by
  classical
  haveI := nonempty hD
  obtain ⟨m, hm0, hmC, hmeq⟩ := exists_m hD
  set mbar := univ.sup' univ_nonempty m + 1
  have hmb : ∀ y, m y + 1 ≤ mbar := fun y => by
    have := Finset.le_sup' m (mem_univ y); simp only [mbar]; linarith
  have hmbar : 0 < mbar := by linarith [hmb (Classical.arbitrary α), hm0 (Classical.arbitrary α)]
  set q1bar := ∑ y, (∑ z, D.q₁ y z + D.r₁ y) + 1
  have hq1 : ∀ y, ∑ z, D.q₁ y z + D.r₁ y ≤ q1bar := fun y => by
    have := Finset.single_le_sum (f := fun y => ∑ z, D.q₁ y z + D.r₁ y)
      (fun y _ => add_nonneg (Finset.sum_nonneg fun z _ => hD.q1nn y z) (hD.r1nn y)) (mem_univ y)
    simp only [q1bar]; simp only at this; linarith
  have hq1pos : 0 < q1bar := by
    have := Finset.sum_nonneg fun y (_ : y ∈ univ) =>
      add_nonneg (Finset.sum_nonneg fun z (_ : z ∈ univ) => hD.q1nn y z) (hD.r1nn y)
    simp only [q1bar]; linarith
  set M := 2 * q1bar * mbar
  have hM : 0 < M := by positivity
  set k := D.k
  have hk := hD.k1
  refine ⟨1 / (4 * q1bar * M ^ (k - 1)), by positivity, min 1 (1 / (2 * M)),
    lt_min one_pos (by positivity), ?_⟩
  intro ε he heps h hh x hx
  have he1 : ε ≤ 1 := (lt_of_lt_of_le heps (min_le_left _ _)).le
  set e := M * ε
  have he0 : 0 < e := by positivity
  have he2 : 2 * e ≤ 1 := by
    have : ε ≤ 1 / (2 * M) := (lt_of_lt_of_le heps (min_le_right _ _)).le
    simp only [e]; rw [le_div_iff₀ (by positivity)] at this; linarith
  have hele1 : e ≤ 1 := by linarith
  -- the test function
  set W : α → ℝ := fun y => e ^ (k - D.d y) * (1 + m y / mbar)
  have hW0 : ∀ y, 0 ≤ W y := fun y => by have := hm0 y; positivity
  have hW2 : ∀ y, W y ≤ 2 * e ^ (k - D.d y) := fun y => by
    have : m y / mbar ≤ 1 := by rw [div_le_one hmbar]; linarith [hmb y]
    simp only [W]; nlinarith [pow_nonneg he0.le (k - D.d y)]
  have hpow_mono : ∀ a b : ℕ, a ≤ b → e ^ b ≤ e ^ a := fun a b hab =>
    pow_le_pow_of_le_one he0.le hele1 hab
  -- the generator of `W` with boundary value `1`
  have hgenW : ∀ y, gen (D.qε ε) (D.rε ε) W y + D.rε ε y ≤
      (if y ∈ D.C then 2 * q1bar * M ^ (k - 1) * ε ^ k else 0) := by
    intro y
    set j := D.d y
    have hj := hD.dle y
    -- split the generator
    have hsplit : gen (D.qε ε) (D.rε ε) W y + D.rε ε y =
        ∑ z, D.q₀ y z * (W z - W y) +
          ε * (∑ z, D.q₁ y z * (W z - W y) + D.r₁ y * (1 - W y)) := by
      have e1 : ∑ z, D.qε ε y z * (W z - W y) = ∑ z, D.q₀ y z * (W z - W y) +
          ε * ∑ z, D.q₁ y z * (W z - W y) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by simp only [qε]; ring
      simp only [gen, rε]; rw [e1]; ring
    rw [hsplit]
    -- the `Q₁` and exit terms
    have hT1 : ∑ z, D.q₁ y z * (W z - W y) + D.r₁ y * (1 - W y) ≤
        2 * e ^ (k - j - 1) * q1bar := by
      have h1 : ∀ z, D.q₁ y z * (W z - W y) ≤ D.q₁ y z * (2 * e ^ (k - j - 1)) := by
        intro z
        rcases (hD.q1nn y z).lt_or_eq with hq | hq
        · apply mul_le_mul_of_nonneg_left _ (hD.q1nn y z)
          have := hD.L1 y z hq
          have := hW2 z; have := hW0 y
          have := hpow_mono (k - j - 1) (k - D.d z) (by omega)
          linarith
        · rw [← hq]; simp
      have h2 : D.r₁ y * (1 - W y) ≤ D.r₁ y * (2 * e ^ (k - j - 1)) := by
        rcases (hD.r1nn y).lt_or_eq with hr | hr
        · apply mul_le_mul_of_nonneg_left _ (hD.r1nn y)
          have := hD.Lexit y hr
          have : k - j - 1 = 0 := by omega
          rw [this, pow_zero]; have := hW0 y; linarith
        · rw [← hr]; simp
      calc ∑ z, D.q₁ y z * (W z - W y) + D.r₁ y * (1 - W y)
          ≤ ∑ z, D.q₁ y z * (2 * e ^ (k - j - 1)) + D.r₁ y * (2 * e ^ (k - j - 1)) :=
            add_le_add (Finset.sum_le_sum fun z _ => h1 z) h2
        _ = 2 * e ^ (k - j - 1) * (∑ z, D.q₁ y z + D.r₁ y) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 2 * e ^ (k - j - 1) * q1bar :=
            mul_le_mul_of_nonneg_left (hq1 y) (by positivity)
    have hεe : ε * (2 * e ^ (k - j - 1) * q1bar) = e ^ (k - j) / mbar := by
      rw [show e ^ (k - j) = e ^ (k - j - 1) * e by rw [← pow_succ]; congr 1; omega]
      generalize e ^ (k - j - 1) = E
      rw [eq_div_iff hmbar.ne']; simp only [e, M]; ring
    by_cases hyC : y ∈ D.C
    · -- `y ∈ C`: the `Q₀` terms vanish
      have hj0 : j = 0 := (hD.d0 y).2 hyC
      have hT0 : ∑ z, D.q₀ y z * (W z - W y) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        rcases (hD.q0nn y z).lt_or_eq with hq | hq
        · have := hD.L0 y z hq
          have hzC : z ∈ D.C := (hD.d0 z).1 (by omega)
          simp [W, hmC z hzC, hmC y hyC, (hD.d0 z).2 hzC, (hD.d0 y).2 hyC]
        · rw [← hq]; simp
      rw [hT0, if_pos hyC, zero_add]
      calc ε * (∑ z, D.q₁ y z * (W z - W y) + D.r₁ y * (1 - W y))
          ≤ ε * (2 * e ^ (k - j - 1) * q1bar) := mul_le_mul_of_nonneg_left hT1 he.le
        _ = 2 * q1bar * M ^ (k - 1) * ε ^ k := by
            rw [hj0, Nat.sub_zero, show e = M * ε from rfl, mul_pow]
            have : ε ^ k = ε * ε ^ (k - 1) := by
              rw [← pow_succ']; congr 1; omega
            rw [this]; ring
    · -- `y ∉ C`
      have hj1 : 1 ≤ j := by
        by_contra h0; push_neg at h0; exact hyC ((hD.d0 y).1 (by omega))
      have hT0 : ∑ z, D.q₀ y z * (W z - W y) ≤ - (e ^ (k - j) / mbar) := by
        have hterm : ∀ z, D.q₀ y z * (W z - W y) ≤
            D.q₀ y z * (e ^ (k - j) * (m z - m y) / mbar) := by
          intro z
          rcases (hD.q0nn y z).lt_or_eq with hq | hq
          · apply mul_le_mul_of_nonneg_left _ (hD.q0nn y z)
            have hdz := hD.L0 y z hq
            rcases hdz.lt_or_eq with hlt | heq
            · -- lower level
              have h1 := hW2 z
              have h2 : e ^ (k - D.d z) ≤ e * e ^ (k - j) := by
                calc e ^ (k - D.d z) ≤ e ^ ((k - j) + 1) := hpow_mono _ _ (by omega)
                  _ = e * e ^ (k - j) := by rw [pow_succ]; ring
              have h4 : 0 ≤ e ^ (k - j) := by positivity
              have hWz : W z ≤ e ^ (k - j) := by nlinarith
              have hWy : W y = e ^ (k - j) + e ^ (k - j) * m y / mbar := by
                simp only [W, j]; ring
              have h5 : 0 ≤ e ^ (k - j) * m z / mbar := by have := hm0 z; positivity
              have h6 : e ^ (k - j) * (m z - m y) / mbar =
                  e ^ (k - j) * m z / mbar - e ^ (k - j) * m y / mbar := by ring
              rw [h6]; linarith
            · simp only [W, heq]; field_simp; ring_nf; rfl
          · rw [← hq]; simp
        calc ∑ z, D.q₀ y z * (W z - W y)
            ≤ ∑ z, D.q₀ y z * (e ^ (k - j) * (m z - m y) / mbar) :=
              Finset.sum_le_sum fun z _ => hterm z
          _ = e ^ (k - j) / mbar * ∑ z, D.q₀ y z * (m z - m y) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = -(e ^ (k - j) / mbar) := by rw [hmeq y hyC]; ring
      rw [if_neg hyC]
      have := mul_le_mul_of_nonneg_left hT1 he.le
      linarith
  -- comparison: `a h ≥ 1 - W`
  set a := 2 * q1bar * M ^ (k - 1) * ε ^ k
  have ha : 0 < a := by positivity
  have hcomp : ∀ y, 1 - W y ≤ a * h y := by
    have hgu : ∀ y, 0 ≤ gen (D.qε ε) (D.rε ε) (fun y => (1 - W y) - a * h y) y := by
      intro y
      have e1 : gen (D.qε ε) (D.rε ε) (fun y => (1 - W y) - a * h y) y =
          -D.rε ε y - gen (D.qε ε) (D.rε ε) W y - a * gen (D.qε ε) (D.rε ε) h y := by
        simp only [gen]
        rw [show ∑ z, D.qε ε y z * (1 - W z - a * h z - (1 - W y - a * h y)) =
          -∑ z, D.qε ε y z * (W z - W y) - a * ∑ z, D.qε ε y z * (h z - h y) by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring]
        ring
      rw [e1, hh y]
      have := hgenW y
      split_ifs at this <;> nlinarith
    have := max_principle (qε_nn hD he.le) (rε_nn hD he.le) (transient hD he) hgu
    exact fun y => by linarith [this y]
  have hx1 := hcomp x
  have hWx : W x ≤ 1 / 2 := by
    have hd0 : D.d x = 0 := (hD.d0 x).2 hx
    simp only [W, hd0, Nat.sub_zero, hmC x hx, zero_div, add_zero, mul_one]
    calc e ^ k ≤ e ^ 1 := hpow_mono 1 k hk
      _ = e := pow_one e
      _ ≤ 1 / 2 := by linarith
  have hεk : 0 < ε ^ k := by positivity
  rw [div_le_iff₀ hεk]
  have : 1 / 2 ≤ a * h x := by linarith
  simp only [a] at this
  have e2 : 1 / (4 * q1bar * M ^ (k - 1)) = (1 / 2) / (2 * q1bar * M ^ (k - 1)) := by
    field_simp; ring
  rw [e2, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Theorem 2.3 (the finite case).** Assume `S = S_{k-1}` is finite and `C` is the only closed
class of `Q₀` in `S`. For each small `ε > 0` the Poisson equation `L_ε h = -1` has a unique
solution `h = E^ε T`, and there are `0 < c ≤ C'` and `ε₀ > 0` with
`c ε^{-k} ≤ E^ε_x T ≤ C' ε^{-k}` for `x ∈ C`, `0 < ε < ε₀`. -/
theorem finite_case :
    ∃ c > 0, ∃ C' > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃! h : α → ℝ, (∀ y, gen (D.qε ε) (D.rε ε) h y = -1) ∧
        ∀ x ∈ D.C, c / ε ^ D.k ≤ h x ∧ h x ≤ C' / ε ^ D.k := by
  obtain ⟨cl, hcl, ε₁, hε₁, hlow⟩ := lower_bound hD
  obtain ⟨Cu, hCu, hup⟩ := upper_bound hD
  refine ⟨cl, hcl, Cu, hCu, min ε₁ 1, lt_min hε₁ one_pos, fun ε he heps => ?_⟩
  have he1 : ε ≤ 1 := (lt_of_lt_of_le heps (min_le_right _ _)).le
  have heps1 : ε < ε₁ := lt_of_lt_of_le heps (min_le_left _ _)
  obtain ⟨h, hh, huniq⟩ := poisson_existsUnique (qε_nn hD he.le) (rε_nn hD he.le)
    (transient hD he) (fun _ => -1)
  refine ⟨h, ⟨hh, fun x hx => ⟨hlow ε he heps1 h hh x hx, hup ε he he1 h hh x⟩⟩, ?_⟩
  rintro h' ⟨hh', -⟩
  exact huniq h' hh'

end FinData

end ACR.Lifetime
