import Mathlib

/-!
# The Poisson probability `G(t) = P(Pois(t) ∈ [L, U])`

Used in Theorem 7.1(c) of arXiv:2612.01996: `G` first increases and then decreases (or only
decreases), and it tends to `0`, so it crosses any level below its value at `t₀` exactly once
after `t₀`.
-/

open Finset Filter Topology

namespace ACR.Pois

/-- `q(t, a) = e^{-t} t^a / a!`. -/
noncomputable def q (t : ℝ) (a : ℕ) : ℝ := Real.exp (-t) * t ^ a / a.factorial

/-- `q(t, a - 1)`, with `q(t, -1) = 0`. -/
noncomputable def qprev (t : ℝ) (a : ℕ) : ℝ := if a = 0 then 0 else q t (a - 1)

/-- `G(t) = Σ_{a=L}^{U} q(t, a)`. -/
noncomputable def G (L U : ℕ) (t : ℝ) : ℝ := ∑ a ∈ Finset.Icc L U, q t a

lemma hasDerivAt_q (t : ℝ) (a : ℕ) : HasDerivAt (fun t => q t a) (qprev t a - q t a) t := by
  unfold q qprev
  have h1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have h2 : HasDerivAt (fun t : ℝ => t ^ a) (a * t ^ (a - 1)) t := by
    simpa using hasDerivAt_pow a t
  have := (h1.mul h2).div_const (a.factorial : ℝ)
  convert this using 1
  split_ifs with ha
  · subst ha; simp
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, q]
    push_cast
    field_simp
    ring

lemma telescope (t : ℝ) {L U : ℕ} (h : L ≤ U) :
    ∑ a ∈ Finset.Icc L U, (qprev t a - q t a) = qprev t L - q t U := by
  induction U, h using Nat.le_induction with
  | base => simp
  | succ U hLU ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp [qprev]

lemma hasDerivAt_G {L U : ℕ} (h : L ≤ U) (t : ℝ) :
    HasDerivAt (G L U) (qprev t L - q t U) t := by
  have := HasDerivAt.sum (u := Finset.Icc L U) (A := fun a t => q t a)
    (A' := fun a => qprev t a - q t a) fun a _ => hasDerivAt_q t a
  rw [telescope t h] at this
  convert this using 1
  ext t; simp [G]

lemma G_continuous (L U : ℕ) : Continuous (G L U) := by
  unfold G q; fun_prop

lemma G_tendsto_zero (L U : ℕ) : Tendsto (G L U) atTop (𝓝 0) := by
  have : ∀ a ∈ Finset.Icc L U, Tendsto (fun t => q t a) atTop (𝓝 0) := fun a _ => by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).div_const (a.factorial : ℝ)
    simp only [zero_div] at this
    refine this.congr fun t => ?_
    unfold q; ring
  simpa using tendsto_finset_sum _ this

lemma q_pos {t : ℝ} (ht : 0 < t) (a : ℕ) : 0 < q t a := by unfold q; positivity

/-- The derivative changes sign once: positive before `tc`, negative after. -/
lemma deriv_sign {L U : ℕ} (h : L ≤ U) :
    ∃ tc : ℝ, 0 ≤ tc ∧ (∀ t, 0 < t → t < tc → 0 < qprev t L - q t U) ∧
      (∀ t, tc < t → qprev t L - q t U < 0) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · refine ⟨0, le_rfl, fun t h1 h2 => absurd h2 (not_lt.2 h1.le), fun t ht => ?_⟩
    simp [qprev, hL]; exact q_pos ht U
  · set n := U - L + 1
    set Q : ℝ := (U.factorial : ℝ) / ((L - 1).factorial : ℝ)
    have hQ : 0 < Q := by positivity
    set tc := Q ^ ((1 : ℝ) / n)
    have hn : (n : ℝ) ≠ 0 := by positivity
    have htc : tc ^ n = Q := by
      simp only [tc]; rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]; field_simp; simp
    have hsplit : ∀ t, 0 < t → qprev t L - q t U =
        Real.exp (-t) * t ^ (L - 1) / U.factorial * (Q - t ^ n) := by
      intro t ht
      have hU : U = (L - 1) + n := by omega
      simp only [qprev, show L ≠ 0 by omega, if_false, q, Q]
      rw [hU, pow_add]
      field_simp
    refine ⟨tc, by positivity, fun t h1 h2 => ?_, fun t ht => ?_⟩
    · rw [hsplit t h1]
      apply mul_pos (by positivity)
      rw [← htc, sub_pos]
      exact pow_lt_pow_left₀ h2 h1.le (by positivity)
    · have htpos : 0 < t := lt_of_le_of_lt (by positivity) ht
      rw [hsplit t htpos]
      apply mul_neg_of_pos_of_neg (by positivity)
      rw [← htc, sub_neg]
      exact pow_lt_pow_left₀ ht (by positivity) (by positivity)

/-- **Unique crossing.** If `G(t₀) > p₀ > 0` with `t₀ > 0`, there is `t₊ > t₀` with
`G(t₊) = p₀`; for `t ≥ t₀`, `G(t) > p₀` iff `t < t₊`, and `G(t) < p₀` iff `t > t₊`. -/
lemma crossing {L U : ℕ} (h : L ≤ U) {t₀ p₀ : ℝ} (ht₀ : 0 < t₀) (hp : 0 < p₀)
    (hG : p₀ < G L U t₀) :
    ∃ tp, t₀ < tp ∧ G L U tp = p₀ ∧ (∀ t, t₀ ≤ t → t < tp → p₀ < G L U t) ∧
      (∀ t, tp < t → G L U t < p₀) := by
  obtain ⟨tc, htc0, hpos, hneg⟩ := deriv_sign h
  have hcont := G_continuous L U
  have hderiv := hasDerivAt_G h
  set tm := max t₀ tc
  -- increasing on `[t₀, tm]`, strictly decreasing on `[tm, ∞)`
  have hmono : MonotoneOn (G L U) (Set.Icc t₀ tm) := by
    by_cases hcase : t₀ < tc
    · have : StrictMonoOn (G L U) (Set.Icc t₀ tc) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        exact hpos t (by linarith [ht.1]) ht.2
      have e : tm = tc := max_eq_right hcase.le
      rw [e]; exact this.monotoneOn
    · have e : tm = t₀ := max_eq_left (not_lt.1 hcase)
      rw [e, Set.Icc_self]; exact Set.subsingleton_singleton.monotoneOn _
  have hanti : StrictAntiOn (G L U) (Set.Ici tm) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    exact hneg t (lt_of_le_of_lt (le_max_right _ _) ht)
  have htm : p₀ < G L U tm :=
    lt_of_lt_of_le hG (hmono ⟨le_rfl, le_max_left _ _⟩ ⟨le_max_left _ _, le_rfl⟩
      (le_max_left _ _))
  -- `G → 0`, so it drops below `p₀`
  obtain ⟨T₁, hT₁⟩ := ((G_tendsto_zero L U).eventually (gt_mem_nhds hp)).exists_forall_of_atTop
  set T₂ := max T₁ (tm + 1)
  have hT₂ : G L U T₂ < p₀ := hT₁ T₂ (le_max_left _ _)
  have htmT : tm ≤ T₂ := by simp only [T₂]; linarith [le_max_right T₁ (tm + 1)]
  obtain ⟨tp, htp, htpv⟩ := intermediate_value_Icc' htmT hcont.continuousOn
    (show p₀ ∈ Set.Icc (G L U T₂) (G L U tm) from ⟨hT₂.le, htm.le⟩)
  have htp_gt : tm < tp := by
    rcases htp.1.eq_or_lt with e | e
    · rw [← e] at htpv; linarith
    · exact e
  refine ⟨tp, lt_of_le_of_lt (le_max_left _ _) htp_gt, htpv, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
  · by_cases htt : t ≤ tm
    · exact lt_of_lt_of_le hG (hmono ⟨le_rfl, le_max_left _ _⟩ ⟨ht1, htt⟩ ht1)
    · push_neg at htt
      rw [← htpv]; exact hanti (le_of_lt htt) htp_gt.le ht2
  · rw [← htpv]; exact hanti htp_gt.le (le_of_lt (htp_gt.trans ht)) ht

end ACR.Pois
