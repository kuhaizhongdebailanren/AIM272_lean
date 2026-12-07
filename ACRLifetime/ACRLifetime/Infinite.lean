import ACRLifetime.Minimal

/-!
# An infinite window (Theorem 4.5 of arXiv:2612.01996)

Species `A = 0`, `B = 1`, `Y = 2`, `C = 3`. Network `B → A`, `A + B → 2B`, `A + Y ⇄ C`,
all rate constants `1`, completed with rate constant `ε` on the reverses of the first two.
-/

open Filter Topology Set

namespace ACR.Infinite

def rBA : Reaction 4 := ⟨![0, 1, 0, 0], ![1, 0, 0, 0], 1⟩
def rAB : Reaction 4 := ⟨![1, 1, 0, 0], ![0, 2, 0, 0], 1⟩
def rbind : Reaction 4 := ⟨![1, 0, 1, 0], ![0, 0, 0, 1], 1⟩
def runbind : Reaction 4 := ⟨![0, 0, 0, 1], ![1, 0, 1, 0], 1⟩

def net : List (Reaction 4) := [rBA, rAB, rbind, runbind]

def comp (ε : ℝ) : List (Reaction 4) := completion net (fun _ => 1) ε

lemma comp_eq (ε : ℝ) : comp ε = net ++
    [⟨![1, 0, 0, 0], ![0, 1, 0, 0], ε * 1⟩, ⟨![0, 2, 0, 0], ![1, 1, 0, 0], ε * 1⟩] := by
  simp [comp, completion, net, hasReverse, rBA, rAB, rbind, runbind]

lemma field_comp (ε : ℝ) (x : Fin 4 → ℝ) :
    field (comp ε) x 0 = Minimal.g 1 1 1 1 ε (x 0) (x 1) - x 0 * x 2 + x 3 ∧
    field (comp ε) x 1 = -Minimal.g 1 1 1 1 ε (x 0) (x 1) ∧
    field (comp ε) x 2 = -(x 0 * x 2) + x 3 ∧
    field (comp ε) x 3 = x 0 * x 2 - x 3 := by
  rw [comp_eq]
  simp [field, mono, net, rBA, rAB, rbind, runbind, Minimal.g, Fin.prod_univ_four]
  (repeat' constructor) <;> ring

lemma field_net (x : Fin 4 → ℝ) :
    field net x 0 = Minimal.g 1 1 1 1 0 (x 0) (x 1) - x 0 * x 2 + x 3 ∧
    field net x 1 = -Minimal.g 1 1 1 1 0 (x 0) (x 1) ∧
    field net x 2 = -(x 0 * x 2) + x 3 ∧
    field net x 3 = x 0 * x 2 - x 3 := by
  simp [field, mono, net, rBA, rAB, rbind, runbind, Minimal.g, Fin.prod_univ_four]
  (repeat' constructor) <;> ring

/-- `T = a + b + c` is conserved and contains `A`, so the ACR in `A` is nontrivial. -/
lemma nontrivial : NontrivialIn net 0 := by
  refine nontrivial_of_conservation (w := ![1, 1, 0, 1]) ?_ (by simp)
  intro r hr
  simp [net] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Reaction.vec, rBA, rAB, rbind, runbind,
    Fin.sum_univ_four]
  all_goals norm_num

/-- `U = y + c` is a conservation law. -/
lemma conservation_U : IsConservation net ![0, 0, 1, 1] := by
  intro r hr
  simp [net] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Reaction.vec, rBA, rAB, rbind, runbind,
    Fin.sum_univ_four]

/-- The original network has ACR in `A` with value `1`. -/
theorem original_acr : HasACR net 0 1 ∧ NontrivialIn net 0 := by
  refine ⟨⟨⟨![1, 1, 1, 1], fun i => by fin_cases i <;> simp, fun i => ?_⟩, ?_⟩, nontrivial⟩
  · fin_cases i <;> simp [(field_net _).1, (field_net _).2.1, (field_net _).2.2.1,
      (field_net _).2.2.2, Minimal.g]
  · rintro x ⟨hpos, hf⟩
    have h := (field_net x).2.1
    rw [hf 1] at h
    unfold Minimal.g at h
    have : x 1 * (1 - x 0) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (hpos 1).ne'
    linarith

/-- The totals at which the original system has a positive steady state:
`U > 0` and `T > 1 + U/2`. -/
theorem original_feasible (T U : ℝ) :
    (∃ x, IsPosSteady net x ∧ x 0 + x 1 + x 3 = T ∧ x 2 + x 3 = U) ↔ 0 < U ∧ 1 + U / 2 < T := by
  constructor
  · rintro ⟨x, ⟨hpos, hf⟩, hT, hU⟩
    have hA := original_acr.1.2 x ⟨hpos, hf⟩
    have h2 := (field_net x).2.2.1
    rw [hf 2, hA] at h2
    have := hpos 1; have := hpos 2; have := hpos 3
    constructor <;> linarith
  · rintro ⟨hU, hT⟩
    refine ⟨![1, T - 1 - U / 2, U / 2, U / 2], ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp
      all_goals linarith
    · fin_cases i <;> simp [(field_net _).1, (field_net _).2.1, (field_net _).2.2.1,
        (field_net _).2.2.2, Minimal.g]
    · simp
      ring
    · simp

section Completion

variable {ε : ℝ}

/-- Shorthand for the steady-state curve `a(b)` with all constants `1`. -/
noncomputable abbrev A (ε b : ℝ) : ℝ := Minimal.aOf 1 1 1 1 ε b

/-- The total `T` as a function of `b` on the class with conserved `U`. -/
noncomputable def F (ε U b : ℝ) : ℝ := A ε b + b + U * (A ε b / (1 + A ε b))

lemma params (he : 0 < ε) : Minimal.Params 1 1 1 1 ε :=
  ⟨one_pos, one_pos, one_pos, one_pos, he⟩

lemma steady_iff (he : 0 < ε) (z : Fin 4 → ℝ) :
    IsPosSteady (comp ε) z ↔
      0 < z 1 ∧ 0 < z 2 ∧ z 0 = A ε (z 1) ∧ z 3 = z 0 * z 2 := by
  have hp := params he
  constructor
  · rintro ⟨hpos, hf⟩
    have h1 := (field_comp ε z).2.1; rw [hf 1] at h1
    have h2 := (field_comp ε z).2.2.1; rw [hf 2] at h2
    refine ⟨hpos 1, hpos 2, (Minimal.g_eq_zero_iff hp (hpos 1).le).1 (by linarith), by linarith⟩
  · rintro ⟨h1, h2, h0, h3⟩
    have ha : 0 < z 0 := h0 ▸ Minimal.aOf_pos hp h1
    have hg : Minimal.g 1 1 1 1 ε (z 0) (z 1) = 0 := (Minimal.g_eq_zero_iff hp h1.le).2 h0
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact ha
      · exact h1
      · exact h2
      · change 0 < z 3; rw [h3]; exact mul_pos ha h2
    · fin_cases i
      · simp [(field_comp ε z).1, hg, h3]
      · simp [(field_comp ε z).2.1, hg]
      · simp [(field_comp ε z).2.2.1, h3]
      · simp [(field_comp ε z).2.2.2, h3]

lemma frac_strictMonoOn : StrictMonoOn (fun a : ℝ => a / (1 + a)) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma F_strictMonoOn (he : 0 < ε) {U : ℝ} (hU : 0 ≤ U) : StrictMonoOn (F ε U) (Ici 0) := by
  have hp := params he
  intro b hb b' hb' hlt
  have hA := Minimal.aOf_strictMonoOn hp hb hb' hlt
  have h0 : 0 ≤ A ε b := Minimal.aOf_nonneg hp hb
  have h0' : 0 ≤ A ε b' := Minimal.aOf_nonneg hp hb'
  have hf := frac_strictMonoOn (show A ε b ∈ Ici 0 from h0) (show A ε b' ∈ Ici 0 from h0') hA
  simp only at hf
  unfold F
  have := mul_le_mul_of_nonneg_left hf.le hU
  linarith

lemma F_continuousOn (he : 0 < ε) (U : ℝ) : ContinuousOn (F ε U) (Ici 0) := by
  have hp := params he
  have hA : ContinuousOn (A ε) (Ici 0) := Minimal.aOf_continuousOn hp
  unfold F
  refine (hA.add continuousOn_id).add (continuousOn_const.mul (hA.div (continuousOn_const.add hA)
    fun b hb => ?_))
  have := Minimal.aOf_nonneg hp (show (0:ℝ) ≤ b from hb); linarith

lemma F_zero (U : ℝ) : F ε U 0 = 0 := by simp [F, A, Minimal.aOf]

/-- **Theorem 4.5, uniqueness.** For every `ε > 0` every positive compatibility class contains
exactly one positive steady state. -/
theorem existsUnique_steady (he : 0 < ε) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    ∃! z : Fin 4 → ℝ, IsPosSteady (comp ε) z ∧ z 0 + z 1 + z 3 = T ∧ z 2 + z 3 = U := by
  have hp := params he
  have hc : ContinuousOn (F ε U) (Icc 0 T) := (F_continuousOn he U).mono fun x hx => hx.1
  have hFT : T ≤ F ε U T := by
    have h0 := Minimal.aOf_nonneg hp hT.le
    have : 0 ≤ U * (A ε T / (1 + A ε T)) := by positivity
    unfold F; linarith
  obtain ⟨b, hb, hbT⟩ := intermediate_value_Icc hT.le hc
    (show T ∈ Icc (F ε U 0) (F ε U T) by rw [F_zero]; exact ⟨hT.le, hFT⟩)
  have hb0 : 0 < b := by
    rcases hb.1.eq_or_lt with h | h
    · subst h; rw [F_zero] at hbT; linarith
    · exact h
  have ha := Minimal.aOf_pos hp hb0
  have h1a : (1 + A ε b) ≠ 0 := by positivity
  refine ⟨![A ε b, b, U / (1 + A ε b), A ε b * (U / (1 + A ε b))],
    ⟨(steady_iff he _).2 ⟨by simpa using hb0, by simp; positivity, by simp, by simp⟩, ?_, ?_⟩, ?_⟩
  · simp; rw [← hbT]; unfold F; ring
  · simp; field_simp
  rintro z ⟨hz, hzT, hzU⟩
  obtain ⟨h1, h2, h0, h3⟩ := (steady_iff he z).1 hz
  have hz0 : 0 < z 0 := h0 ▸ Minimal.aOf_pos hp h1
  have hy : z 2 = U / (1 + z 0) := by
    rw [eq_div_iff (by linarith)]; rw [h3] at hzU; linarith
  have hF : F ε U (z 1) = F ε U b := by
    rw [hbT, ← hzT]; unfold F; rw [← h0, h3, hy]; field_simp
  have hb1 := (F_strictMonoOn he hU.le).injOn (show z 1 ∈ Ici (0:ℝ) from h1.le)
    (show b ∈ Ici (0:ℝ) from hb0.le) hF
  have hz0' : z 0 = A ε b := by rw [h0, hb1]
  ext i; fin_cases i
  · simpa using hz0'
  · simpa using hb1
  · simp [hy, hz0']
  · simp [h3, hy, hz0']

/-- **Theorem 4.5, bounds on the ray** `(T, U) = λ (11, 21)`, `λ ≥ 4`. -/
theorem ray_bounds (he : 0 < ε) {l : ℝ} (hl : 4 ≤ l) {z : Fin 4 → ℝ}
    (hz : IsPosSteady (comp ε) z) (hT : z 0 + z 1 + z 3 = 11 * l) (hU : z 2 + z 3 = 21 * l) :
    1 ≤ z 0 ∧ z 0 < 11 / 10 ∧ z 0 - 1 ≤ 11 * ε * l := by
  have hp := params he
  obtain ⟨h1, h2, h0, h3⟩ := (steady_iff he z).1 hz
  have hz0 : 0 < z 0 := h0 ▸ Minimal.aOf_pos hp h1
  have hA1 : A ε 1 = 1 := by
    simp only [A, Minimal.aOf]; field_simp; ring
  have hF1 : F ε (21 * l) 1 = 2 + 21 * l / 2 := by
    unfold F; rw [hA1]; ring
  have hFz : F ε (21 * l) (z 1) = 11 * l := by
    have hy : z 2 = 21 * l / (1 + z 0) := by
      rw [eq_div_iff (by linarith)]; rw [h3] at hU; linarith
    rw [← hT]; unfold F; rw [← h0, h3, hy]; field_simp
  have hb1 : 1 ≤ z 1 := by
    have hle : F ε (21 * l) 1 ≤ F ε (21 * l) (z 1) := by rw [hF1, hFz]; linarith
    exact ((F_strictMonoOn he (by linarith)).le_iff_le (show (1:ℝ) ∈ Ici 0 by norm_num)
      (show z 1 ∈ Ici (0:ℝ) from h1.le)).1 hle
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, ← hA1]
    exact (Minimal.aOf_strictMonoOn hp).monotoneOn (show (1:ℝ) ∈ Ici 0 by norm_num)
      (show z 1 ∈ Ici (0:ℝ) from h1.le) hb1
  · have hc : z 3 < 11 * l := by have := hz.1 1; linarith
    rw [h3] at hc hU
    have hy : z 2 * (1 + z 0) = 21 * l := by linarith
    nlinarith [hz.1 2]
  · have hg : Minimal.g 1 1 1 1 ε (z 0) (z 1) = 0 := (Minimal.g_eq_zero_iff hp h1.le).2 h0
    unfold Minimal.g at hg
    have hbT : z 1 ≤ 11 * l := by have := hz.1 3; linarith
    -- `b (a - 1) = ε (b² - a) ≤ ε b²`
    have key : z 1 * (z 0 - 1) ≤ z 1 * (ε * z 1) := by nlinarith
    have := le_of_mul_le_mul_left key h1
    nlinarith

/-- Admissibility with `δ = 1/10` on the ray `(T, U) = λ(11, 21)`. -/
def Adm (ε l : ℝ) : Prop :=
  ∀ z, IsPosSteady (comp ε) z → z 0 + z 1 + z 3 = 11 * l → z 2 + z 3 = 21 * l →
    z 0 ∈ Icc ((1 - 1 / 10) * 1) ((1 + 1 / 10) * 1)

/-- **Theorem 4.5.** `Λ_{1/10}(ε) = ∞` for every `ε > 0`. -/
theorem infinite_window (he : 0 < ε) : IsInfiniteWindow (Adm ε) 4 := by
  intro l hl z hz hT hU
  obtain ⟨h1, h2, -⟩ := ray_bounds he hl hz hT hU
  constructor <;> linarith

end Completion

end ACR.Infinite
