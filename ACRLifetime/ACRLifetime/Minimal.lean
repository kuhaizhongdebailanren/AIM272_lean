import ACRLifetime.Basic

/-!
# The minimal Shinar–Feinberg network (Theorem 3.1 of arXiv:2612.01996)

Species `A = 0`, `B = 1`. Reactions `B → A` (κ₁) and `A + B → 2B` (κ₂), completed with
`A → B` (ε μ₁) and `2B → A + B` (ε μ₂).
-/

open Filter Topology Set

namespace ACR.Minimal

/-- `B → A`. -/
def r1 (κ₁ : ℝ) : Reaction 2 := ⟨![0, 1], ![1, 0], κ₁⟩
/-- `A + B → 2B`. -/
def r2 (κ₂ : ℝ) : Reaction 2 := ⟨![1, 1], ![0, 2], κ₂⟩

/-- The original network. -/
def net (κ₁ κ₂ : ℝ) : List (Reaction 2) := [r1 κ₁, r2 κ₂]

/-- The weights `μ_r` of the completion. -/
def μw (μ₁ μ₂ : ℝ) (r : Reaction 2) : ℝ := if r.src = ![0, 1] then μ₁ else μ₂

/-- The completed network. -/
def comp (κ₁ κ₂ μ₁ μ₂ ε : ℝ) : List (Reaction 2) := completion (net κ₁ κ₂) (μw μ₁ μ₂) ε

lemma comp_eq (κ₁ κ₂ μ₁ μ₂ ε : ℝ) :
    comp κ₁ κ₂ μ₁ μ₂ ε =
      [r1 κ₁, r2 κ₂, ⟨![1, 0], ![0, 1], ε * μ₁⟩, ⟨![0, 2], ![1, 1], ε * μ₂⟩] := by
  simp [comp, completion, net, hasReverse, r1, r2, μw]

/-- Net production rate of `A`. -/
def g (κ₁ κ₂ μ₁ μ₂ ε a b : ℝ) : ℝ := κ₁ * b - ε * μ₁ * a - κ₂ * a * b + ε * μ₂ * b ^ 2

lemma field_comp (κ₁ κ₂ μ₁ μ₂ ε : ℝ) (x : Fin 2 → ℝ) :
    field (comp κ₁ κ₂ μ₁ μ₂ ε) x 0 = g κ₁ κ₂ μ₁ μ₂ ε (x 0) (x 1) ∧
    field (comp κ₁ κ₂ μ₁ μ₂ ε) x 1 = - g κ₁ κ₂ μ₁ μ₂ ε (x 0) (x 1) := by
  rw [comp_eq]
  simp [field, mono, r1, r2, g, Fin.prod_univ_two]
  constructor <;> ring

lemma field_net (κ₁ κ₂ : ℝ) (x : Fin 2 → ℝ) :
    field (net κ₁ κ₂) x 0 = g κ₁ κ₂ 0 0 0 (x 0) (x 1) ∧
    field (net κ₁ κ₂) x 1 = - g κ₁ κ₂ 0 0 0 (x 0) (x 1) := by
  simp [net, field, mono, r1, r2, g, Fin.prod_univ_two]
  constructor <;> ring

/-- `A + B` is conserved, and it contains `A`; hence ACR in `A` is nontrivial. -/
lemma nontrivial (κ₁ κ₂ : ℝ) : NontrivialIn (net κ₁ κ₂) 0 := by
  refine nontrivial_of_conservation (w := ![1, 1]) ?_ (by simp)
  intro r hr
  simp [net] at hr
  rcases hr with rfl | rfl
  · simp [Reaction.vec, r1, Fin.sum_univ_two]
  · simp [Reaction.vec, r2, Fin.sum_univ_two]; norm_num

section Analysis

variable {κ₁ κ₂ μ₁ μ₂ ε δ : ℝ}

/-- The steady-state value of `a` as a function of `b`. -/
noncomputable def aOf (κ₁ κ₂ μ₁ μ₂ ε b : ℝ) : ℝ := b * (κ₁ + ε * μ₂ * b) / (ε * μ₁ + κ₂ * b)

/-- The total `a + b` along the steady-state curve. -/
noncomputable def TOf (κ₁ κ₂ μ₁ μ₂ ε b : ℝ) : ℝ := aOf κ₁ κ₂ μ₁ μ₂ ε b + b

structure Params (κ₁ κ₂ μ₁ μ₂ ε : ℝ) : Prop where
  k1 : 0 < κ₁
  k2 : 0 < κ₂
  m1 : 0 < μ₁
  m2 : 0 < μ₂
  e : 0 < ε

variable (hp : Params κ₁ κ₂ μ₁ μ₂ ε)
include hp

lemma den_pos {b : ℝ} (hb : 0 ≤ b) : 0 < ε * μ₁ + κ₂ * b := by
  have := hp.e; have := hp.m1; have := hp.k2; positivity

lemma g_eq_zero_iff {a b : ℝ} (hb : 0 ≤ b) :
    g κ₁ κ₂ μ₁ μ₂ ε a b = 0 ↔ a = aOf κ₁ κ₂ μ₁ μ₂ ε b := by
  have hd := den_pos hp hb
  unfold g aOf
  rw [eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

lemma aOf_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ aOf κ₁ κ₂ μ₁ μ₂ ε b := by
  have := den_pos hp hb; have := hp.k1; have := hp.e; have := hp.m2
  unfold aOf; positivity

lemma aOf_pos {b : ℝ} (hb : 0 < b) : 0 < aOf κ₁ κ₂ μ₁ μ₂ ε b := by
  have := den_pos hp hb.le; have := hp.k1; have := hp.e; have := hp.m2
  unfold aOf; positivity

lemma aOf_strictMonoOn : StrictMonoOn (aOf κ₁ κ₂ μ₁ μ₂ ε) (Ici 0) := by
  intro b hb b' hb' hlt
  simp only [mem_Ici] at hb hb'
  have hd := den_pos hp hb; have hd' := den_pos hp hb'
  unfold aOf
  rw [div_lt_div_iff₀ hd hd']
  have := hp.k1; have := hp.k2; have := hp.m1; have := hp.m2; have := hp.e
  have key : b' * (κ₁ + ε * μ₂ * b') * (ε * μ₁ + κ₂ * b) - b * (κ₁ + ε * μ₂ * b) *
      (ε * μ₁ + κ₂ * b') = (b' - b) * (κ₁ * (ε * μ₁) + ε * μ₂ * (ε * μ₁) * (b + b') +
        ε * μ₂ * κ₂ * b * b') := by ring
  have : 0 < (b' - b) * (κ₁ * (ε * μ₁) + ε * μ₂ * (ε * μ₁) * (b + b') +
        ε * μ₂ * κ₂ * b * b') := by
    apply mul_pos (by linarith); positivity
  linarith

lemma TOf_strictMonoOn : StrictMonoOn (TOf κ₁ κ₂ μ₁ μ₂ ε) (Ici 0) := by
  intro b hb b' hb' hlt
  unfold TOf
  have := aOf_strictMonoOn hp hb hb' hlt
  linarith

lemma aOf_continuousOn : ContinuousOn (aOf κ₁ κ₂ μ₁ μ₂ ε) (Ici 0) := by
  unfold aOf
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro b hb; exact (den_pos hp hb).ne'

lemma TOf_continuousOn : ContinuousOn (TOf κ₁ κ₂ μ₁ μ₂ ε) (Ici 0) := by
  unfold TOf; exact (aOf_continuousOn hp).add continuousOn_id

omit hp in
lemma TOf_zero : TOf κ₁ κ₂ μ₁ μ₂ ε 0 = 0 := by simp [TOf, aOf]

lemma exists_TOf {T : ℝ} (hT : 0 < T) : ∃ b, 0 < b ∧ TOf κ₁ κ₂ μ₁ μ₂ ε b = T := by
  have hc : ContinuousOn (TOf κ₁ κ₂ μ₁ μ₂ ε) (Icc 0 T) :=
    (TOf_continuousOn hp).mono (fun x hx => hx.1)
  have hT' : T ≤ TOf κ₁ κ₂ μ₁ μ₂ ε T := by
    unfold TOf; have := aOf_nonneg hp hT.le; linarith
  obtain ⟨b, hb, hbT⟩ := intermediate_value_Icc hT.le hc
    (show T ∈ Icc (TOf κ₁ κ₂ μ₁ μ₂ ε 0) (TOf κ₁ κ₂ μ₁ μ₂ ε T) by
      rw [TOf_zero]; exact ⟨hT.le, hT'⟩)
  refine ⟨b, ?_, hbT⟩
  rcases hb.1.eq_or_lt with h | h
  · subst h; rw [TOf_zero] at hbT; linarith
  · exact h

/-- Positive steady states of the completion are the points `(aOf b, b)`, `b > 0`. -/
lemma steady_iff (z : Fin 2 → ℝ) :
    IsPosSteady (comp κ₁ κ₂ μ₁ μ₂ ε) z ↔ 0 < z 1 ∧ z 0 = aOf κ₁ κ₂ μ₁ μ₂ ε (z 1) := by
  constructor
  · rintro ⟨hpos, hf⟩
    have := (field_comp κ₁ κ₂ μ₁ μ₂ ε z).1
    rw [hf 0] at this
    exact ⟨hpos 1, (g_eq_zero_iff hp (hpos 1).le).1 this.symm⟩
  · rintro ⟨h1, h0⟩
    have hg : g κ₁ κ₂ μ₁ μ₂ ε (z 0) (z 1) = 0 := (g_eq_zero_iff hp h1.le).2 h0
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; rw [h0]; exact aOf_pos hp h1
      · exact h1
    · intro i; fin_cases i
      · simp [(field_comp κ₁ κ₂ μ₁ μ₂ ε z).1, hg]
      · simp [(field_comp κ₁ κ₂ μ₁ μ₂ ε z).2, hg]

/-- **Theorem 3.1, existence and uniqueness.** Every class `a + b = T > 0` contains exactly one
positive steady state of the completion. -/
theorem existsUnique_steady {T : ℝ} (hT : 0 < T) :
    ∃! z : Fin 2 → ℝ, IsPosSteady (comp κ₁ κ₂ μ₁ μ₂ ε) z ∧ z 0 + z 1 = T := by
  obtain ⟨b, hb, hbT⟩ := exists_TOf hp hT
  refine ⟨![aOf κ₁ κ₂ μ₁ μ₂ ε b, b], ⟨(steady_iff hp _).2 ⟨by simpa using hb, by simp⟩,
    by simpa [TOf] using hbT⟩, ?_⟩
  rintro z ⟨hz, hzT⟩
  obtain ⟨h1, h0⟩ := (steady_iff hp z).1 hz
  have : TOf κ₁ κ₂ μ₁ μ₂ ε (z 1) = TOf κ₁ κ₂ μ₁ μ₂ ε b := by
    rw [hbT, ← hzT, TOf, h0]
  have hb1 := (TOf_strictMonoOn hp).injOn (show z 1 ∈ Ici (0:ℝ) from h1.le)
    (show b ∈ Ici (0:ℝ) from hb.le) this
  ext i; fin_cases i
  · simp [h0, hb1]
  · simp [hb1]

/-- **Theorem 3.1, monotonicity.** The `a`-coordinate of the steady state increases strictly with
the total. -/
theorem steady_strictMono {z z' : Fin 2 → ℝ} (hz : IsPosSteady (comp κ₁ κ₂ μ₁ μ₂ ε) z)
    (hz' : IsPosSteady (comp κ₁ κ₂ μ₁ μ₂ ε) z') (hlt : z 0 + z 1 < z' 0 + z' 1) :
    z 0 < z' 0 := by
  obtain ⟨h1, h0⟩ := (steady_iff hp z).1 hz
  obtain ⟨h1', h0'⟩ := (steady_iff hp z').1 hz'
  have hb : z 1 < z' 1 := by
    by_contra hge; push_neg at hge
    have := (TOf_strictMonoOn hp).monotoneOn (show z' 1 ∈ Ici (0:ℝ) from h1'.le)
      (show z 1 ∈ Ici (0:ℝ) from h1.le) hge
    simp only [TOf] at this; rw [← h0, ← h0'] at this; linarith
  rw [h0, h0']; exact aOf_strictMonoOn hp h1.le h1'.le hb

end Analysis

section Window

/-- The ACR value `a* = κ₁/κ₂`. -/
noncomputable def astar (κ₁ κ₂ : ℝ) : ℝ := κ₁ / κ₂

/-- Admissibility of the total `T` at `ε`: every positive steady state in the class has `a` in
the band `[(1-δ)a*, (1+δ)a*]`. -/
def Adm (κ₁ κ₂ μ₁ μ₂ δ ε T : ℝ) : Prop :=
  ∀ z, IsPosSteady (comp κ₁ κ₂ μ₁ μ₂ ε) z → z 0 + z 1 = T →
    z 0 ∈ Icc ((1 - δ) * astar κ₁ κ₂) ((1 + δ) * astar κ₁ κ₂)

/-- `b₊` from (3.1). -/
noncomputable def bplus (κ₁ κ₂ μ₁ μ₂ δ ε : ℝ) : ℝ :=
  (δ * κ₁ + Real.sqrt (δ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * ((1 + δ) * astar κ₁ κ₂))) /
    (2 * ε * μ₂)

/-- `b₋` from (3.1). -/
noncomputable def bminus (κ₁ κ₂ μ₁ μ₂ δ ε : ℝ) : ℝ :=
  (-(δ * κ₁) + Real.sqrt (δ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * ((1 - δ) * astar κ₁ κ₂))) /
    (2 * ε * μ₂)

/-- `T₊ = a₊ + b₊`. -/
noncomputable def Tplus (κ₁ κ₂ μ₁ μ₂ δ ε : ℝ) : ℝ :=
  (1 + δ) * astar κ₁ κ₂ + bplus κ₁ κ₂ μ₁ μ₂ δ ε

/-- `T₋ = a₋ + b₋`. -/
noncomputable def Tminus (κ₁ κ₂ μ₁ μ₂ δ ε : ℝ) : ℝ :=
  (1 - δ) * astar κ₁ κ₂ + bminus κ₁ κ₂ μ₁ μ₂ δ ε

variable {κ₁ κ₂ μ₁ μ₂ ε δ : ℝ}

/-- A root `b` of `ε μ₂ b² ∓ δ κ₁ b - ε μ₁ a = 0` written as `(σ δ κ₁ + √D)/(2 ε μ₂)`. -/
private lemma quad_root {σ a b : ℝ} (hε : 0 < ε) (hμ₂ : 0 < μ₂) (hD : 0 ≤ σ ^ 2 * κ₁ ^ 2 +
    4 * ε ^ 2 * μ₁ * μ₂ * a)
    (hb : b = (σ * κ₁ + Real.sqrt (σ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * a)) / (2 * ε * μ₂)) :
    ε * μ₂ * b ^ 2 - σ * κ₁ * b - ε * μ₁ * a = 0 := by
  set s := Real.sqrt (σ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * a)
  have hs : s ^ 2 = σ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * a := Real.sq_sqrt hD
  have h1 : 2 * ε * μ₂ * b - σ * κ₁ = s := by
    rw [hb]; field_simp; ring
  have h2 : 4 * ε * μ₂ * (ε * μ₂ * b ^ 2 - σ * κ₁ * b - ε * μ₁ * a) =
      (2 * ε * μ₂ * b - σ * κ₁) ^ 2 - (σ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * a) := by ring
  rw [h1, hs, sub_self] at h2
  have : (4 * ε * μ₂) ≠ 0 := by positivity
  exact (mul_eq_zero.1 h2).resolve_left this

variable (hp : Params κ₁ κ₂ μ₁ μ₂ ε) (hδ : 0 < δ) (hδ1 : δ < 1)
include hp hδ hδ1

omit hδ hδ1 in
lemma astar_pos : 0 < astar κ₁ κ₂ := div_pos hp.k1 hp.k2

omit hδ1 in
lemma bplus_quad : ε * μ₂ * bplus κ₁ κ₂ μ₁ μ₂ δ ε ^ 2 - δ * κ₁ * bplus κ₁ κ₂ μ₁ μ₂ δ ε
    - ε * μ₁ * ((1 + δ) * astar κ₁ κ₂) = 0 := by
  have := astar_pos hp; have := hp.m1; have := hp.m2; have := hp.e
  exact quad_root (σ := δ) hp.e hp.m2 (by positivity) rfl

omit hδ in
lemma bminus_quad : ε * μ₂ * bminus κ₁ κ₂ μ₁ μ₂ δ ε ^ 2 - (-δ) * κ₁ * bminus κ₁ κ₂ μ₁ μ₂ δ ε
    - ε * μ₁ * ((1 - δ) * astar κ₁ κ₂) = 0 := by
  have := astar_pos hp; have := hp.m1; have := hp.m2; have := hp.e
  have h1d : 0 < 1 - δ := by linarith
  refine quad_root (σ := -δ) hp.e hp.m2 (by positivity) ?_
  simp [bminus, neg_mul]

omit hδ1 in
lemma bplus_pos : 0 < bplus κ₁ κ₂ μ₁ μ₂ δ ε := by
  have := hp.k1; have := hp.m2; have := hp.e
  unfold bplus; positivity

lemma bminus_pos : 0 < bminus κ₁ κ₂ μ₁ μ₂ δ ε := by
  have ha := astar_pos hp; have := hp.k1; have := hp.m1; have := hp.m2; have := hp.e
  have h1d : 0 < 1 - δ := by linarith
  unfold bminus
  apply div_pos _ (by positivity)
  have : δ * κ₁ < Real.sqrt (δ ^ 2 * κ₁ ^ 2 + 4 * ε ^ 2 * μ₁ * μ₂ * ((1 - δ) * astar κ₁ κ₂)) := by
    rw [Real.lt_sqrt (by positivity)]
    have : 0 < 4 * ε ^ 2 * μ₁ * μ₂ * ((1 - δ) * astar κ₁ κ₂) := by positivity
    nlinarith
  linarith

omit hδ1 in
lemma aOf_bplus : aOf κ₁ κ₂ μ₁ μ₂ ε (bplus κ₁ κ₂ μ₁ μ₂ δ ε) = (1 + δ) * astar κ₁ κ₂ := by
  have hb := bplus_pos hp hδ
  refine ((g_eq_zero_iff hp hb.le).1 ?_).symm
  have hq := bplus_quad hp hδ
  have hk : κ₂ * astar κ₁ κ₂ = κ₁ := by unfold astar; field_simp [hp.k2.ne']
  unfold g; linear_combination hq - (bplus κ₁ κ₂ μ₁ μ₂ δ ε) * (1 + δ) * hk

lemma aOf_bminus : aOf κ₁ κ₂ μ₁ μ₂ ε (bminus κ₁ κ₂ μ₁ μ₂ δ ε) = (1 - δ) * astar κ₁ κ₂ := by
  have hb := bminus_pos hp hδ hδ1
  refine ((g_eq_zero_iff hp hb.le).1 ?_).symm
  have hq := bminus_quad hp hδ1
  have hk : κ₂ * astar κ₁ κ₂ = κ₁ := by unfold astar; field_simp [hp.k2.ne']
  unfold g; linear_combination hq - (bminus κ₁ κ₂ μ₁ μ₂ δ ε) * (1 - δ) * hk

/-- **Theorem 3.1, admissible totals.** For `T > 0`, the total `T` is admissible iff
`T₋ ≤ T ≤ T₊`. -/
theorem adm_iff {T : ℝ} (hT : 0 < T) :
    Adm κ₁ κ₂ μ₁ μ₂ δ ε T ↔ T ∈ Icc (Tminus κ₁ κ₂ μ₁ μ₂ δ ε) (Tplus κ₁ κ₂ μ₁ μ₂ δ ε) := by
  obtain ⟨z, ⟨hz, hzT⟩, huniq⟩ := existsUnique_steady hp hT
  obtain ⟨h1, h0⟩ := (steady_iff hp z).1 hz
  have hbp := bplus_pos hp hδ
  have hbm := bminus_pos hp hδ hδ1
  have hA := (aOf_strictMonoOn (κ₁ := κ₁) (κ₂ := κ₂) (μ₁ := μ₁) (μ₂ := μ₂) hp)
  have hTm := (TOf_strictMonoOn (κ₁ := κ₁) (κ₂ := κ₂) (μ₁ := μ₁) (μ₂ := μ₂) hp)
  have mz : z 1 ∈ Ici (0:ℝ) := h1.le
  have mp : bplus κ₁ κ₂ μ₁ μ₂ δ ε ∈ Ici (0:ℝ) := hbp.le
  have mm : bminus κ₁ κ₂ μ₁ μ₂ δ ε ∈ Ici (0:ℝ) := hbm.le
  have eT : T = TOf κ₁ κ₂ μ₁ μ₂ ε (z 1) := by rw [← hzT, TOf, h0]
  have eTp : Tplus κ₁ κ₂ μ₁ μ₂ δ ε = TOf κ₁ κ₂ μ₁ μ₂ ε (bplus κ₁ κ₂ μ₁ μ₂ δ ε) := by
    rw [Tplus, TOf, aOf_bplus hp hδ]
  have eTm : Tminus κ₁ κ₂ μ₁ μ₂ δ ε = TOf κ₁ κ₂ μ₁ μ₂ ε (bminus κ₁ κ₂ μ₁ μ₂ δ ε) := by
    rw [Tminus, TOf, aOf_bminus hp hδ hδ1]
  constructor
  · intro h
    obtain ⟨hlo, hhi⟩ := h z hz hzT
    rw [h0, ← aOf_bminus hp hδ hδ1] at hlo
    rw [h0, ← aOf_bplus hp hδ] at hhi
    rw [eT, eTp, eTm]
    exact ⟨hTm.monotoneOn mm mz ((hA.le_iff_le mm mz).1 hlo),
      hTm.monotoneOn mz mp ((hA.le_iff_le mz mp).1 hhi)⟩
  · rintro ⟨hlo, hhi⟩ z' hz' hz'T
    have hzz : z' = z := huniq z' ⟨hz', hz'T⟩
    subst hzz
    rw [eT, eTm] at hlo; rw [eT, eTp] at hhi
    refine ⟨?_, ?_⟩
    · rw [h0, ← aOf_bminus hp hδ hδ1]
      exact hA.monotoneOn mm mz ((hTm.le_iff_le mm mz).1 hlo)
    · rw [h0, ← aOf_bplus hp hδ]
      exact hA.monotoneOn mz mp ((hTm.le_iff_le mz mp).1 hhi)

omit hδ1 in
/-- **Theorem 3.1:** `b₊ - δκ₁/(εμ₂) = μ₁ a₊ /(μ₂ b₊)`. -/
theorem bplus_sub : bplus κ₁ κ₂ μ₁ μ₂ δ ε - δ * κ₁ / (ε * μ₂) =
    μ₁ * ((1 + δ) * astar κ₁ κ₂) / (μ₂ * bplus κ₁ κ₂ μ₁ μ₂ δ ε) := by
  have hb := bplus_pos hp hδ; have hq := bplus_quad hp hδ
  have := hp.e; have := hp.m2
  field_simp
  linear_combination hq

/-- **Theorem 3.1:** `b₋ ≤ ε μ₁ a₋ / (δ κ₁)`. -/
theorem bminus_le : bminus κ₁ κ₂ μ₁ μ₂ δ ε ≤ ε * μ₁ * ((1 - δ) * astar κ₁ κ₂) / (δ * κ₁) := by
  have hb := bminus_pos hp hδ hδ1; have hq := bminus_quad hp hδ1
  have := hp.e; have := hp.m2; have := hp.k1
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ε * μ₂ * bminus κ₁ κ₂ μ₁ μ₂ δ ε ^ 2 := by positivity
  nlinarith

end Window

section Limits

lemma tendsto_right_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hf.tendsto 0).mono_left nhdsWithin_le_nhds

variable {κ₁ κ₂ μ₁ μ₂ δ : ℝ}

/-- Positive constants, uniformly in `ε`. -/
structure Consts (κ₁ κ₂ μ₁ μ₂ δ : ℝ) : Prop where
  k1 : 0 < κ₁
  k2 : 0 < κ₂
  m1 : 0 < μ₁
  m2 : 0 < μ₂
  d0 : 0 < δ
  d1 : δ < 1

lemma Consts.params (hc : Consts κ₁ κ₂ μ₁ μ₂ δ) {ε : ℝ} (he : 0 < ε) :
    Params κ₁ κ₂ μ₁ μ₂ ε := ⟨hc.k1, hc.k2, hc.m1, hc.m2, he⟩

variable (hc : Consts κ₁ κ₂ μ₁ μ₂ δ)
include hc

/-- Two-sided bounds on `ε T₊`. -/
lemma eps_Tplus_bounds {ε : ℝ} (he : 0 < ε) :
    δ * κ₁ / μ₂ + ε * ((1 + δ) * astar κ₁ κ₂) ≤ ε * Tplus κ₁ κ₂ μ₁ μ₂ δ ε ∧
    ε * Tplus κ₁ κ₂ μ₁ μ₂ δ ε ≤ δ * κ₁ / μ₂ + ε * ((1 + δ) * astar κ₁ κ₂) +
      ε ^ 2 * (μ₁ * ((1 + δ) * astar κ₁ κ₂)) / (δ * κ₁) := by
  have hp := hc.params he
  have hb := bplus_pos hp hc.d0
  have hs := bplus_sub hp hc.d0
  have ha := astar_pos hp
  have := hc.k1; have := hc.m1; have := hc.m2; have := hc.d0
  set b := bplus κ₁ κ₂ μ₁ μ₂ δ ε
  set A := (1 + δ) * astar κ₁ κ₂
  have hA : 0 < A := by positivity
  have hq : 0 < μ₁ * A / (μ₂ * b) := by positivity
  have hbge : δ * κ₁ / (ε * μ₂) ≤ b := by linarith
  have e1 : ε * Tplus κ₁ κ₂ μ₁ μ₂ δ ε = δ * κ₁ / μ₂ + ε * A + ε * (μ₁ * A / (μ₂ * b)) := by
    have : b = δ * κ₁ / (ε * μ₂) + μ₁ * A / (μ₂ * b) := by linarith
    change ε * (A + b) = _
    conv_lhs => rw [this]
    field_simp; ring
  have e2 : ε * (μ₁ * A / (μ₂ * b)) ≤ ε ^ 2 * (μ₁ * A) / (δ * κ₁) := by
    have hpos : 0 < δ * κ₁ / (ε * μ₂) := by positivity
    have : μ₁ * A / (μ₂ * b) ≤ μ₁ * A / (μ₂ * (δ * κ₁ / (ε * μ₂))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hbge hc.m2.le
    calc ε * (μ₁ * A / (μ₂ * b)) ≤ ε * (μ₁ * A / (μ₂ * (δ * κ₁ / (ε * μ₂)))) :=
          mul_le_mul_of_nonneg_left this he.le
      _ = ε ^ 2 * (μ₁ * A) / (δ * κ₁) := by field_simp
  constructor
  · rw [e1]; have : 0 ≤ ε * (μ₁ * A / (μ₂ * b)) := by positivity
    linarith
  · rw [e1]; linarith

/-- **Theorem 3.1:** `T₊ ∼ δκ₁/(εμ₂)`, that is `ε T₊ → δκ₁/μ₂` as `ε ↓ 0`. -/
theorem tendsto_eps_Tplus :
    Tendsto (fun ε => ε * Tplus κ₁ κ₂ μ₁ μ₂ δ ε) (𝓝[>] 0) (𝓝 (δ * κ₁ / μ₂)) := by
  have hlo : Tendsto (fun ε : ℝ => δ * κ₁ / μ₂ + ε * ((1 + δ) * astar κ₁ κ₂)) (𝓝[>] 0)
      (𝓝 (δ * κ₁ / μ₂)) := by
    simpa using tendsto_right_of_continuous (f := fun ε : ℝ => δ * κ₁ / μ₂ + ε * ((1 + δ) * astar κ₁ κ₂)) (by fun_prop)
  have hhi : Tendsto (fun ε : ℝ => δ * κ₁ / μ₂ + ε * ((1 + δ) * astar κ₁ κ₂) +
      ε ^ 2 * (μ₁ * ((1 + δ) * astar κ₁ κ₂)) / (δ * κ₁)) (𝓝[>] 0) (𝓝 (δ * κ₁ / μ₂)) := by
    convert tendsto_right_of_continuous (f := fun ε : ℝ => δ * κ₁ / μ₂ + ε * ((1 + δ) * astar κ₁ κ₂) +
        ε ^ 2 * (μ₁ * ((1 + δ) * astar κ₁ κ₂)) / (δ * κ₁)) (by fun_prop) using 2
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (eps_Tplus_bounds hc he).1
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (eps_Tplus_bounds hc he).2

/-- **Theorem 3.1:** `T₋ = (1-δ)a* + O(ε)`; in particular `T₋ → (1-δ)a*`. -/
theorem Tminus_bounds {ε : ℝ} (he : 0 < ε) :
    (1 - δ) * astar κ₁ κ₂ < Tminus κ₁ κ₂ μ₁ μ₂ δ ε ∧
    Tminus κ₁ κ₂ μ₁ μ₂ δ ε ≤ (1 - δ) * astar κ₁ κ₂ +
      ε * (μ₁ * ((1 - δ) * astar κ₁ κ₂) / (δ * κ₁)) := by
  have hp := hc.params he
  have h1 := bminus_pos hp hc.d0 hc.d1
  have h2 := bminus_le hp hc.d0 hc.d1
  unfold Tminus
  constructor
  · linarith
  · have : ε * μ₁ * ((1 - δ) * astar κ₁ κ₂) / (δ * κ₁) =
        ε * (μ₁ * ((1 - δ) * astar κ₁ κ₂) / (δ * κ₁)) := by ring
    linarith

theorem tendsto_Tminus :
    Tendsto (Tminus κ₁ κ₂ μ₁ μ₂ δ) (𝓝[>] 0) (𝓝 ((1 - δ) * astar κ₁ κ₂)) := by
  have hhi : Tendsto (fun ε : ℝ => (1 - δ) * astar κ₁ κ₂ +
      ε * (μ₁ * ((1 - δ) * astar κ₁ κ₂) / (δ * κ₁))) (𝓝[>] 0) (𝓝 ((1 - δ) * astar κ₁ κ₂)) := by
    simpa using tendsto_right_of_continuous (f := fun ε : ℝ => (1 - δ) * astar κ₁ κ₂ +
        ε * (μ₁ * ((1 - δ) * astar κ₁ κ₂) / (δ * κ₁))) (by fun_prop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (Tminus_bounds hc he).1.le
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (Tminus_bounds hc he).2

/-- **Theorem 3.1, the window.** For a fixed starting total `T₁ > a*` and all small `ε > 0`,
the window along the total is exactly `T₊`. -/
theorem window_eq_Tplus {T₁ : ℝ} (hT₁ : astar κ₁ κ₂ < T₁) :
    ∀ᶠ ε in 𝓝[>] 0, IsFiniteWindow (Adm κ₁ κ₂ μ₁ μ₂ δ ε) T₁ (Tplus κ₁ κ₂ μ₁ μ₂ δ ε) := by
  have ha : 0 < astar κ₁ κ₂ := div_pos hc.k1 hc.k2
  have hT1pos : 0 < T₁ := ha.trans hT₁
  have hlow : ∀ᶠ ε in 𝓝[>] 0, Tminus κ₁ κ₂ μ₁ μ₂ δ ε < T₁ := by
    have : (1 - δ) * astar κ₁ κ₂ < T₁ := by nlinarith [hc.d0]
    exact (tendsto_Tminus hc).eventually (gt_mem_nhds this)
  have hup : ∀ᶠ ε in 𝓝[>] 0, T₁ < Tplus κ₁ κ₂ μ₁ μ₂ δ ε := by
    have hlim : Tendsto (fun ε => ε * Tplus κ₁ κ₂ μ₁ μ₂ δ ε - ε * T₁) (𝓝[>] 0)
        (𝓝 (δ * κ₁ / μ₂ - 0 * T₁)) := by
      refine (tendsto_eps_Tplus hc).sub ?_
      exact tendsto_right_of_continuous (f := fun ε : ℝ => ε * T₁) (by fun_prop)
    have hpos : 0 < δ * κ₁ / μ₂ - 0 * T₁ := by
      have := hc.d0; have := hc.k1; have := hc.m2; simp; positivity
    filter_upwards [hlim.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with ε h he
    have : 0 < ε * (Tplus κ₁ κ₂ μ₁ μ₂ δ ε - T₁) := by linarith [mul_sub ε (Tplus κ₁ κ₂ μ₁ μ₂ δ ε) T₁]
    have := (pos_iff_pos_of_mul_pos this).1 he
    linarith
  filter_upwards [hlow, hup, self_mem_nhdsWithin] with ε hl hu he
  have hp := hc.params he
  refine ⟨hu.le, ?_, ?_⟩
  · intro l hl'
    exact (adm_iff hp hc.d0 hc.d1 (hT1pos.trans_le hl'.1)).2 ⟨by linarith [hl'.1], hl'.2⟩
  · intro Λ' hΛ' hall
    have hΛ'T : T₁ ≤ Λ' := le_trans hu.le hΛ'.le
    have := (adm_iff hp hc.d0 hc.d1 (hT1pos.trans_le hΛ'T)).1 (hall Λ' ⟨hΛ'T, le_rfl⟩)
    linarith [this.2]

end Limits

/-- The original network has nontrivial ACR in `A` with value `κ₁/κ₂`. -/
theorem original_acr {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    HasACR (net κ₁ κ₂) 0 (astar κ₁ κ₂) ∧ NontrivialIn (net κ₁ κ₂) 0 := by
  refine ⟨⟨⟨![κ₁ / κ₂, 1], ?_, ?_⟩, ?_⟩, nontrivial κ₁ κ₂⟩
  · intro i; fin_cases i <;> simp [div_pos h1 h2]
  · intro i; fin_cases i
    · simp [(field_net κ₁ κ₂ _).1, g]; field_simp; ring
    · simp [(field_net κ₁ κ₂ _).2, g]; field_simp; ring
  · rintro x ⟨hpos, hf⟩
    have h := (field_net κ₁ κ₂ x).1
    rw [hf 0] at h
    unfold g at h
    have hb := hpos 1
    have : x 1 * (κ₁ - κ₂ * x 0) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hb.ne'
    unfold astar; field_simp; linarith

/-- The exact entry of the table after Theorem 3.1: with `κ₁ = μ₁ = μ₂ = 1`, `κ₂ = δ = 1/10`
and `ε = 10⁻²`, `T₊ = 22`. -/
theorem table_Tplus : Tplus 1 (1 / 10) 1 1 (1 / 10) (1 / 100) = 22 := by
  have ha : astar 1 (1 / 10) = 10 := by norm_num [astar]
  have hs : Real.sqrt ((1 / 10) ^ 2 * 1 ^ 2 + 4 * (1 / 100) ^ 2 * 1 * 1 * ((1 + 1 / 10) * 10))
      = 3 / 25 := by
    rw [show ((1 / 10 : ℝ) ^ 2 * 1 ^ 2 + 4 * (1 / 100) ^ 2 * 1 * 1 * ((1 + 1 / 10) * 10))
      = (3 / 25) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [Tplus, bplus, ha, hs]; norm_num

end ACR.Minimal
