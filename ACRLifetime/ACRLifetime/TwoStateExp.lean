import ACRLifetime.TwoState
import ACRLifetime.RateFunction

/-!
# Theorem 5.5(iii) of arXiv:2612.00935: exponential mean lifetime

For `b > c` (all coefficients positive), `ε log E_{A₁} T → I = (b - c - c log(b/c))/d`.
-/

open Finset Filter Topology Real

namespace ACR.TwoState

variable {K : Coef}

/-- Hypotheses of case (iii): all coefficients positive and `b > c`. -/
structure HypIII (K : Coef) : Prop where
  pos : K.Pos
  a : 0 < K.a
  c : 0 < K.c
  d : 0 < K.d
  bc : K.c < K.b

lemma HypIII.rate (h : HypIII K) : RateFn.Hyp K.b K.c K.d := ⟨h.c, h.d, h.bc⟩

set_option maxHeartbeats 1000000 in
/-- `log R_n = f(ε n) + η_n` with `|η_n| ≤ A/n` for `n ≥ 2`, uniformly in small `ε`. -/
lemma logR_close (h : HypIII K) :
    ∃ A > 0, ∀ ε, 0 < ε → ε ≤ min 1 (K.c / K.d) → ∀ n : ℕ, 2 ≤ n →
      |Real.log (lam K n / mu K ε (n + 1)) - RateFn.f K.b K.c K.d (ε * n)| ≤ A / n := by
  have hb : 0 < K.b := h.c.trans h.bc
  have := h.pos.a0; have := h.pos.d0; have := h.a; have := h.c; have := h.d
  set A1 := (K.a + K.a0) / K.b
  set A2 := 3 + K.d0 / K.c
  refine ⟨A1 + A2 + 1, by positivity, fun ε he heps n hn => ?_⟩
  have he1 : ε ≤ 1 := le_trans heps (min_le_left _ _)
  have hecd : ε ≤ K.c / K.d := le_trans heps (min_le_right _ _)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set B := K.c + ε * K.d * n
  have hB : 0 < B := by positivity
  have hlam := (pos_rates h.pos he).lam_pos n (by omega)
  have hmu := (pos_rates h.pos he).mu_pos (n + 1) (by omega)
  have hf : RateFn.f K.b K.c K.d (ε * n) = Real.log (K.b / B) := by
    rw [Real.log_div hb.ne' hB.ne']; simp only [RateFn.f, B]; ring_nf
  rw [hf, ← Real.log_div (by positivity) (by positivity)]
  set ρ := lam K n / mu K ε (n + 1) / (K.b / B)
  have hρ : 0 < ρ := by positivity
  have hρ_eq : ρ = lam K n * B / (mu K ε (n + 1) * K.b) := by
    simp only [ρ]; field_simp
  -- upper: `ρ ≤ 1 + A1/n`
  have hup : ρ ≤ 1 + A1 / n := by
    have hl : lam K n ≤ K.b * n ^ 2 + (K.a + K.a0) * n := by
      unfold lam; nlinarith
    have hm : (n : ℝ) ^ 2 * B ≤ mu K ε (n + 1) := by
      unfold mu; push_cast
      have h1 : K.c - ε * K.d ≥ 0 := by rw [le_div_iff₀ h.d] at hecd; linarith
      have : 0 ≤ ε * K.d0 * ((n : ℝ) + 1) := by positivity
      simp only [B]; nlinarith [mul_nonneg h1 (by positivity : (0 : ℝ) ≤ n)]
    rw [hρ_eq, div_le_iff₀ (by positivity)]
    have e : (K.b * n ^ 2 + (K.a + K.a0) * n) = K.b * (1 + A1 / n) * n ^ 2 := by
      simp only [A1]; field_simp
    calc lam K n * B ≤ (K.b * n ^ 2 + (K.a + K.a0) * n) * B :=
          mul_le_mul_of_nonneg_right hl hB.le
      _ = K.b * (1 + A1 / n) * (n ^ 2 * B) := by rw [e]; ring
      _ ≤ K.b * (1 + A1 / n) * mu K ε (n + 1) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (1 + A1 / n) * (mu K ε (n + 1) * K.b) := by ring
  -- lower
  set Q := (1 + 1 / (n : ℝ)) * (1 + K.d0 / (K.c * n))
  have hQ : 0 < Q := by positivity
  have hlo : (1 - 1 / n) / Q ≤ ρ := by
    have hl : K.b * n ^ 2 * (1 - 1 / n) ≤ lam K n := by
      unfold lam; field_simp; nlinarith
    have hm : mu K ε (n + 1) ≤ (n : ℝ) ^ 2 * B * Q := by
      have e1 : mu K ε (n + 1) = ((n : ℝ) + 1) * (ε * K.d0 + K.c * n + ε * K.d * n * (n - 1)) := by
        unfold mu; push_cast; ring
      have e2 : (n : ℝ) ^ 2 * B * Q = ((n : ℝ) + 1) * (K.c * n + ε * K.d * n ^ 2 + K.d0 +
          ε * K.d * n * K.d0 / K.c) := by
        simp only [B, Q]; field_simp; ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ε * K.d0 ≤ K.d0 := by nlinarith
      have : 0 ≤ ε * K.d * n * K.d0 / K.c := by positivity
      nlinarith [mul_pos (mul_pos he h.d) hn0]
    rw [hρ_eq, div_le_div_iff₀ hQ (by positivity)]
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
      linarith
    calc (1 - 1 / n) * (mu K ε (n + 1) * K.b) ≤ (1 - 1 / n) * ((n : ℝ) ^ 2 * B * Q * K.b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hb.le) h1
      _ = K.b * n ^ 2 * (1 - 1 / n) * B * Q := by ring
      _ ≤ lam K n * B * Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hB.le) hQ.le
  -- logarithms
  have hx : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hlog_up : Real.log ρ ≤ A1 / n := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + A1 / n by positivity)
    calc Real.log ρ ≤ Real.log (1 + A1 / n) := Real.log_le_log hρ hup
      _ ≤ A1 / n := by linarith
  have hlog_lo : -(A2 / n) ≤ Real.log ρ := by
    have h1 : 0 < 1 - 1 / (n : ℝ) := by linarith
    have hq : 0 < (1 - 1 / n) / Q := by positivity
    have := Real.log_le_log hq hlo
    rw [Real.log_div h1.ne' hQ.ne'] at this
    simp only [Q] at this
    rw [Real.log_mul (by positivity) (by positivity)] at this
    have l1 : -(2 * (1 / (n : ℝ))) ≤ Real.log (1 - 1 / n) := by
      have hlog := Real.one_sub_inv_le_log_of_pos h1
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have e : 1 - (1 - 1 / (n : ℝ))⁻¹ = -(1 / ((n : ℝ) - 1)) := by
        field_simp; ring
      have e2 : -(1 / ((n : ℝ) - 1)) - -(2 * (1 / (n : ℝ))) =
          ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by field_simp; ring
      have : 0 ≤ ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have l2 : Real.log (1 + 1 / n) ≤ 1 / n := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / n by positivity); linarith
    have l3 : Real.log (1 + K.d0 / (K.c * n)) ≤ K.d0 / (K.c * n) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + K.d0 / (K.c * n) by positivity)
      linarith
    have : A2 / n = 2 * (1 / n) + 1 / n + K.d0 / (K.c * n) := by simp only [A2]; field_simp; ring
    linarith
  rw [abs_le]
  constructor
  · have : A2 / n ≤ (A1 + A2 + 1) / n := by
      apply div_le_div_of_nonneg_right _ hn0.le; have : 0 ≤ A1 := by positivity
      linarith
    linarith
  · have : A1 / n ≤ (A1 + A2 + 1) / n := by
      apply div_le_div_of_nonneg_right _ hn0.le; have : 0 ≤ A2 := by positivity
      linarith
    linarith

lemma harmonic_bound (m : ℕ) (hm : 1 ≤ m) : ∑ n ∈ Ico 1 m, 1 / (n : ℝ) ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log (m - 1)
  have e : (harmonic (m - 1) : ℝ) = ∑ n ∈ Ico 1 m, 1 / (n : ℝ) := by
    rw [harmonic, Finset.sum_Ico_eq_sum_range]
    push_cast
    refine Finset.sum_congr (by congr 1) fun i _ => ?_
    rw [add_comm]; simp
  rw [e] at h
  have : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log m := by
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · interval_cases m; simp
    · have h2' : (2:ℝ) ≤ m := by exact_mod_cast h2
      apply Real.log_le_log
      · rw [Nat.cast_sub hm]; push_cast; linarith
      · exact_mod_cast Nat.sub_le m 1
  linarith

/-- `|log W_m - Σ_{n<m} f(ε n)| ≤ A₃ (1 + log m)`, uniformly in small `ε`. -/
lemma logW_close (h : HypIII K) :
    ∃ A₃ > 0, ∀ ε, 0 < ε → ε ≤ min 1 (K.c / K.d) → ∀ m : ℕ, 1 ≤ m →
      |Real.log (BD.W (lam K) (mu K ε) m) - ∑ n ∈ Ico 1 m, RateFn.f K.b K.c K.d (ε * n)| ≤
        A₃ * (1 + Real.log m) := by
  obtain ⟨A, hA, hclose⟩ := logR_close h
  have hb : 0 < K.b := h.c.trans h.bc
  have := h.pos.a0; have := h.pos.d0; have := h.a; have := h.c; have := h.d
  -- the term `n = 1`
  set L₁ := (K.a0 + K.a) / (2 * K.d0 + 2 * K.c)
  set U₁ := (K.a0 + K.a) / (2 * K.c)
  set A₀ := |Real.log L₁| + |Real.log U₁| + |Real.log K.b| + |Real.log K.c| + |Real.log (K.c + K.d)|
  refine ⟨A₀ + A + 1, by positivity, fun ε he heps m hm => ?_⟩
  have he1 : ε ≤ 1 := le_trans heps (min_le_left _ _)
  have hp := pos_rates h.pos he
  have hlogW : Real.log (BD.W (lam K) (mu K ε) m) =
      ∑ n ∈ Ico 1 m, Real.log (lam K n / mu K ε (n + 1)) := by
    unfold BD.W
    rw [Real.log_prod]
    intro n hn; simp at hn
    exact (div_pos (hp.lam_pos n hn.1) (hp.mu_pos (n + 1) (by omega))).ne'
  rw [hlogW, ← Finset.sum_sub_distrib]
  have hR1 : |Real.log (lam K 1 / mu K ε (1 + 1)) - RateFn.f K.b K.c K.d (ε * (1 : ℕ))| ≤ A₀ := by
    have hR : lam K 1 / mu K ε (1 + 1) = (K.a0 + K.a) / (2 * ε * K.d0 + 2 * K.c) := by
      simp [lam, mu]; ring_nf
    have hRlo : L₁ ≤ lam K 1 / mu K ε (1 + 1) := by
      rw [hR]; apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
    have hRhi : lam K 1 / mu K ε (1 + 1) ≤ U₁ := by
      rw [hR]; apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
    have hL₁ : 0 < L₁ := by positivity
    have hlog1 : |Real.log (lam K 1 / mu K ε (1 + 1))| ≤ |Real.log L₁| + |Real.log U₁| := by
      have a1 := Real.log_le_log hL₁ hRlo
      have a2 := Real.log_le_log (hL₁.trans_le hRlo) hRhi
      rw [abs_le]; constructor
      · have := neg_abs_le (Real.log L₁); have := abs_nonneg (Real.log U₁); linarith
      · have := le_abs_self (Real.log U₁); have := abs_nonneg (Real.log L₁); linarith
    have hf1 : |RateFn.f K.b K.c K.d (ε * (1 : ℕ))| ≤
        |Real.log K.b| + |Real.log K.c| + |Real.log (K.c + K.d)| := by
      simp only [RateFn.f, Nat.cast_one, mul_one]
      have a1 := Real.log_le_log h.c (show K.c ≤ K.c + K.d * ε by nlinarith [mul_pos h.d he])
      have a2 := Real.log_le_log (by positivity) (show K.c + K.d * ε ≤ K.c + K.d by nlinarith)
      rw [abs_le]; constructor
      · have := neg_abs_le (Real.log K.b); have := le_abs_self (Real.log (K.c + K.d))
        have := abs_nonneg (Real.log K.c); linarith
      · have := le_abs_self (Real.log K.b); have := neg_abs_le (Real.log K.c)
        have := abs_nonneg (Real.log (K.c + K.d)); linarith
    calc _ ≤ |Real.log (lam K 1 / mu K ε (1 + 1))| + |RateFn.f K.b K.c K.d (ε * (1 : ℕ))| :=
          abs_sub _ _
      _ ≤ (|Real.log L₁| + |Real.log U₁|) +
          (|Real.log K.b| + |Real.log K.c| + |Real.log (K.c + K.d)|) := add_le_add hlog1 hf1
      _ = A₀ := by simp only [A₀]; ring
  have hsplit : Ico 1 m = (if 1 < m then insert 1 (Ico 2 m) else ∅) := by
    split_ifs with h1
    · ext n; simp; omega
    · ext n; simp; omega
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  rw [hsplit]
  split_ifs with h1
  · rw [Finset.sum_insert (by simp)]
    have htail : |∑ n ∈ Ico 2 m, (Real.log (lam K n / mu K ε (n + 1)) -
        RateFn.f K.b K.c K.d (ε * n))| ≤ A * (1 + Real.log m) := by
      calc _ ≤ ∑ n ∈ Ico 2 m, |Real.log (lam K n / mu K ε (n + 1)) -
              RateFn.f K.b K.c K.d (ε * n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico 2 m, A / (n : ℝ) := Finset.sum_le_sum fun n hn =>
            hclose ε he heps n (Finset.mem_Ico.1 hn).1
        _ ≤ ∑ n ∈ Ico 1 m, A / (n : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_left (by norm_num)) fun n _ _ => by positivity
        _ = A * ∑ n ∈ Ico 1 m, 1 / (n : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ A * (1 + Real.log m) := mul_le_mul_of_nonneg_left (harmonic_bound m hm) hA.le
    calc _ ≤ |Real.log (lam K 1 / mu K ε (1 + 1)) - RateFn.f K.b K.c K.d (ε * (1 : ℕ))| +
          |∑ n ∈ Ico 2 m, (Real.log (lam K n / mu K ε (n + 1)) -
            RateFn.f K.b K.c K.d (ε * n))| := abs_add_le _ _
      _ ≤ A₀ + A * (1 + Real.log m) := add_le_add hR1 htail
      _ ≤ (A₀ + A + 1) * (1 + Real.log m) := by
          have : 0 ≤ A₀ := by positivity
          nlinarith
  · simp; positivity

/-- `R_n ≤ 1/2` once `n ≥ 4(a₀ + a + b)/(ε d) + 2`. -/
lemma ratio_half (h : HypIII K) {ε : ℝ} (he : 0 < ε) (n : ℕ)
    (hn : 4 * (K.a0 + K.a + K.b) / (ε * K.d) + 2 ≤ n) : lam K n / mu K ε (n + 1) ≤ 1 / 2 := by
  have := h.pos.a0; have := h.a; have := h.pos.b; have := h.c; have := h.pos.d0; have := h.d
  set B := K.a0 + K.a + K.b
  have hn2 : (2 : ℝ) ≤ n := by have : 0 ≤ 4 * B / (ε * K.d) := by positivity
                               linarith
  have hlam : lam K n ≤ B * (n : ℝ) ^ 2 := by
    unfold lam; simp only [B]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : K.a * n ≤ K.a * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) h.a.le
    have : K.b * n * ((n : ℝ) - 1) ≤ K.b * (n : ℝ) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) h.pos.b
    nlinarith
  have hmu : ε * K.d * (n : ℝ) ^ 3 / 2 ≤ mu K ε (n + 1) := by
    unfold mu; push_cast
    have h1 : 0 ≤ ε * K.d0 * ((n : ℝ) + 1) := by positivity
    have h2 : 0 ≤ K.c * ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) := by
      have : 0 ≤ (n : ℝ) + 1 - 1 := by linarith
      positivity
    have h3 : (n : ℝ) ^ 3 / 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) * ((n : ℝ) + 1 - 2) := by
      nlinarith
    have h4 : ε * K.d * (n : ℝ) ^ 3 / 2 ≤
        ε * K.d * (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) * ((n : ℝ) + 1 - 2)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hmupos : 0 < ε * K.d * (n : ℝ) ^ 3 / 2 := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hmupos hmu)]
  have hB : 4 * B / (ε * K.d) ≤ n := by linarith
  rw [div_le_iff₀ (by positivity)] at hB
  calc lam K n ≤ B * (n : ℝ) ^ 2 := hlam
    _ ≤ 1 / 2 * (ε * K.d * (n : ℝ) ^ 3 / 2) := by nlinarith [sq_nonneg (n : ℝ)]
    _ ≤ 1 / 2 * mu K ε (n + 1) := by linarith

lemma tendsto_eps_log : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

lemma tendsto_eps_mul (C : ℝ) : Tendsto (fun ε : ℝ => ε * C) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun ε : ℝ => ε * C := by fun_prop
  have := (this.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

set_option maxHeartbeats 4000000 in
/-- **Theorem 5.5(iii), mean lifetime.** If `b > c` (all coefficients positive), then
`ε log E_{A₁} T → I = (b - c - c log(b/c))/d`. -/
theorem case_iii (h : HypIII K) :
    Tendsto (fun ε => ε * Real.log (meanLife K ε).toReal) (𝓝[>] 0)
      (𝓝 (RateFn.I K.b K.c K.d)) := by
  have hr := h.rate
  obtain ⟨A₃, hA₃, hW⟩ := logW_close h
  have := h.pos.a0; have := h.pos.d0; have := h.a; have := h.c; have := h.d
  have := h.pos.s; have := h.pos.sbar; have hb : 0 < K.b := h.c.trans h.bc
  set zs := RateFn.zstar K.b K.c K.d
  have hzs : 0 < zs := RateFn.zstar_pos hr
  set I := RateFn.I K.b K.c K.d
  set B := K.a0 + K.a + K.b
  set C₁ := 1 / K.sbar + (1 + K.s / K.sbar) / K.d0
  set C₂ := 4 * B / K.d + 3
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  set ε₁ := min (min 1 (K.c / K.d)) zs
  have hε₁ : 0 < ε₁ := lt_min (lt_min one_pos (by positivity)) hzs
  -- the squeezing functions
  set mstar : ℝ → ℕ := fun ε => ⌊zs / ε⌋₊
  set Lf : ℝ → ℝ := fun ε => ε * Real.log (K.s / (K.sbar * K.d0)) - 2 * (ε * Real.log ε) +
    (RateFn.F K.b K.c K.d (ε * mstar ε) - RateFn.F K.b K.c K.d ε) -
    A₃ * (ε * (1 + Real.log zs) - ε * Real.log ε)
  set Uf : ℝ → ℝ := fun ε => ε * Real.log C₁ - 2 * (ε * Real.log ε) +
    (ε * Real.log (C₂ + 2) - ε * Real.log ε) + I +
    A₃ * (ε * (1 + Real.log C₂) - ε * Real.log ε)
  -- limits of the squeezing functions
  have hFz : ContinuousAt (RateFn.F K.b K.c K.d) zs := by
    have := (RateFn.hasDerivAt_Φ hr hzs.le).continuousAt
    exact this.sub continuousAt_const
  have hF0 : Tendsto (fun ε => RateFn.F K.b K.c K.d ε) (𝓝[>] 0) (𝓝 0) := by
    have hc := (RateFn.F_continuous hr) 0 (Set.mem_Ici.2 le_rfl)
    have h0 : RateFn.F K.b K.c K.d 0 = 0 := by simp [RateFn.F]
    have := hc.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rwa [h0] at this
  have hms : Tendsto (fun ε => ε * (mstar ε : ℝ)) (𝓝[>] 0) (𝓝 zs) := by
    have hlo : Tendsto (fun ε : ℝ => zs - ε) (𝓝[>] 0) (𝓝 zs) := by
      have : Continuous fun ε : ℝ => zs - ε := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he : 0 < ε := he
      have := Nat.lt_floor_add_one (zs / ε)
      simp only [mstar]
      have : zs / ε - 1 < (⌊zs / ε⌋₊ : ℝ) := by linarith
      have := mul_lt_mul_of_pos_left this he
      rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one] at this
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he : 0 < ε := he
      have := Nat.floor_le (show 0 ≤ zs / ε by positivity)
      simp only [mstar]
      calc ε * (⌊zs / ε⌋₊ : ℝ) ≤ ε * (zs / ε) := mul_le_mul_of_nonneg_left this he.le
        _ = zs := by field_simp
  have hFm : Tendsto (fun ε => RateFn.F K.b K.c K.d (ε * mstar ε)) (𝓝[>] 0) (𝓝 I) := by
    have e : RateFn.F K.b K.c K.d zs = I := RateFn.F_zstar hr
    rw [← e]; exact hFz.tendsto.comp hms
  have hL : Tendsto Lf (𝓝[>] 0) (𝓝 I) := by
    have := (((tendsto_eps_mul (Real.log (K.s / (K.sbar * K.d0)))).sub
      (tendsto_eps_log.const_mul 2)).add (hFm.sub hF0)).sub
      (((tendsto_eps_mul (1 + Real.log zs)).sub tendsto_eps_log).const_mul A₃)
    simpa [Lf] using this
  have hU : Tendsto Uf (𝓝[>] 0) (𝓝 I) := by
    have := ((((tendsto_eps_mul (Real.log C₁)).sub (tendsto_eps_log.const_mul 2)).add
      ((tendsto_eps_mul (Real.log (C₂ + 2))).sub tendsto_eps_log)).add
        (tendsto_const_nhds (x := I))).add
      (((tendsto_eps_mul (1 + Real.log C₂)).sub tendsto_eps_log).const_mul A₃)
    simpa [Uf] using this
  -- the bounds for fixed small `ε`
  have hbounds : ∀ ε, 0 < ε → ε < ε₁ →
      Lf ε ≤ ε * Real.log (meanLife K ε).toReal ∧ ε * Real.log (meanLife K ε).toReal ≤ Uf ε := by
    intro ε he heps
    have he1 : ε ≤ 1 := le_trans heps.le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hecd : ε ≤ min 1 (K.c / K.d) := le_trans heps.le (min_le_left _ _)
    have hezs : ε ≤ zs := le_trans heps.le (min_le_right _ _)
    have hp := pos_rates h.pos he
    set W := BD.W (lam K) (mu K ε)
    set term : ℕ → ℝ := fun m => if 1 ≤ m then W m else 0
    have hterm0 : ∀ m, 0 ≤ term m := fun m => by
      simp only [term]; split_ifs
      · exact (BD.W_pos hp m).le
      · exact le_rfl
    -- `W_m ≤ exp(I/ε + A₃(1 + log m))`
    have hWup : ∀ m, 1 ≤ m → W m ≤ Real.exp (I / ε + A₃ * (1 + Real.log m)) := by
      intro m hm
      have h1 := hW ε he hecd m hm
      have h2 := RateFn.riemann_upper hr he hm
      have h3 := RateFn.F_le_I hr (z := ε * ((m - 1 : ℕ) : ℝ)) (by positivity)
      rw [RateFn.F_zstar hr] at h3
      change _ ≤ I at h3
      have h4 : ∑ n ∈ Ico 1 m, RateFn.f K.b K.c K.d (ε * n) ≤ I / ε := by
        rw [le_div_iff₀ he]; linarith
      rw [← Real.exp_log (show 0 < W m from BD.W_pos hp m)]
      apply Real.exp_le_exp.2
      rw [abs_le] at h1; linarith [h1.2]
    -- the tail
    set M := ⌈4 * B / (ε * K.d) + 2⌉₊
    have hM2 : 4 * B / (ε * K.d) + 2 ≤ M := Nat.le_ceil _
    have hM1 : 1 ≤ M := by
      have : (2 : ℝ) ≤ M := by have : 0 ≤ 4 * B / (ε * K.d) := by positivity
                               linarith
      exact_mod_cast (show (1 : ℝ) ≤ M by linarith)
    have hgeo := BD.W_le_geom hp hM1 fun n hn =>
      ratio_half h he n (le_trans hM2 (by exact_mod_cast hn))
    set E := Real.exp (I / ε + A₃ * (1 + Real.log M))
    have hE : 0 < E := Real.exp_pos _
    set g : ℕ → ℝ := fun m => if m < M then E else E * (1 / 2) ^ (m - M)
    have hle_g : ∀ m, term m ≤ g m := by
      intro m
      simp only [term, g]
      split_ifs with h1 h2 h2
      · refine (hWup m h1).trans (Real.exp_le_exp.2 ?_)
        have : Real.log m ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2.le)
        nlinarith
      · push_neg at h2
        calc W m ≤ W M * (1 / 2) ^ (m - M) := hgeo m h2
          _ ≤ E * (1 / 2) ^ (m - M) :=
            mul_le_mul_of_nonneg_right (hWup M hM1) (by positivity)
      · exact hE.le
      · positivity
    have hg_summ : Summable g := by
      rw [← summable_nat_add_iff M]
      have : (fun k => g (k + M)) = fun k => E * (1 / 2) ^ k := by
        funext k; simp only [g]; rw [if_neg (by omega), Nat.add_sub_cancel]
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left E
    have hg_sum : ∑' m, g m = (M + 2) * E := by
      rw [← hg_summ.sum_add_tsum_nat_add M]
      have h1 : ∑ i ∈ range M, g i = M * E := by
        rw [Finset.sum_congr rfl fun i hi => by simp only [g]; rw [if_pos (Finset.mem_range.1 hi)]]
        simp
      have h2 : ∑' k, g (k + M) = 2 * E := by
        have : (fun k => g (k + M)) = fun k => E * (1 / 2) ^ k := by
          funext k; simp only [g]; rw [if_neg (by omega), Nat.add_sub_cancel]
        rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num; ring
      rw [h1, h2]; ring
    have hsumm : Summable term := Summable.of_nonneg_of_le hterm0 hle_g hg_summ
    set SW := ∑' m, term m
    have hSW_up : SW ≤ (M + 2) * E := hg_sum ▸ Summable.tsum_le_tsum hle_g hsumm hg_summ
    have hSW1 : 1 ≤ SW := by
      have := hsumm.le_tsum 1 (fun j _ => hterm0 j)
      simp only [term, le_refl, if_true] at this
      have hW1 : W 1 = 1 := by simp [W, BD.W]
      rw [hW1] at this; exact this
    -- `m*`
    set ms := mstar ε
    have hms1 : 1 ≤ ms := by
      simp only [ms, mstar]
      rw [Nat.one_le_floor_iff]; rw [le_div_iff₀ he]; linarith
    have hSW_lo : W ms ≤ SW := by
      have := hsumm.le_tsum ms (fun j _ => hterm0 j)
      simp only [term, hms1, if_true] at this; exact this
    have hWms : (RateFn.F K.b K.c K.d (ε * ms) - RateFn.F K.b K.c K.d ε) / ε -
        A₃ * (1 + Real.log ms) ≤ Real.log (W ms) := by
      have h1 := hW ε he hecd ms hms1
      have h2 := RateFn.riemann_lower hr he hms1
      rw [abs_le] at h1
      have : (RateFn.F K.b K.c K.d (ε * ms) - RateFn.F K.b K.c K.d ε) / ε ≤
          ∑ n ∈ Ico 1 ms, RateFn.f K.b K.c K.d (ε * n) := by
        rw [div_le_iff₀ he]; linarith
      linarith [h1.1]
    have hlogms : Real.log ms ≤ Real.log zs - Real.log ε := by
      rw [← Real.log_div hzs.ne' he.ne']
      apply Real.log_le_log (by exact_mod_cast hms1)
      exact Nat.floor_le (by positivity)
    -- the mean lifetime as a real number
    have hG : 0 ≤ G K ε := by unfold G; positivity
    set X := 1 / (ε * K.sbar) + G K ε * (1 / (ε * K.d0)) * SW
    have hX : (meanLife K ε).toReal = X := by
      rw [meanLife_eq h.pos he (recurrent h.pos h.d he),
        ← ENNReal.ofReal_tsum_of_nonneg hterm0 hsumm, ← ENNReal.ofReal_mul hG,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by have := hSW1; positivity), ENNReal.toReal_ofReal (by have := hSW1; positivity)]
    rw [hX]
    have hlogε : Real.log ε ≤ 0 := Real.log_nonpos he.le he1
    constructor
    · -- lower bound
      have hXlo : K.s / (K.sbar * K.d0) * W ms / ε ^ 2 ≤ X := by
        have h1 : K.s / (K.sbar * K.d0) * W ms / ε ^ 2 ≤ G K ε * (1 / (ε * K.d0)) * W ms := by
          have : K.s / (K.sbar * K.d0) / ε ^ 2 ≤ G K ε * (1 / (ε * K.d0)) := by
            unfold G; field_simp; have := mul_pos h.pos.sbar he; linarith
          have := mul_le_mul_of_nonneg_right this (BD.W_pos hp ms).le
          calc _ = K.s / (K.sbar * K.d0) / ε ^ 2 * W ms := by ring
            _ ≤ _ := this
        have h2 : G K ε * (1 / (ε * K.d0)) * W ms ≤ G K ε * (1 / (ε * K.d0)) * SW :=
          mul_le_mul_of_nonneg_left hSW_lo (by positivity)
        have h3 : 0 ≤ 1 / (ε * K.sbar) := by positivity
        linarith
      have hpos : 0 < K.s / (K.sbar * K.d0) * W ms / ε ^ 2 := by
        have := BD.W_pos hp ms; positivity
      have hl := Real.log_le_log hpos hXlo
      have hWm := BD.W_pos hp ms
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
        hWm.ne', Real.log_pow] at hl
      have := mul_le_mul_of_nonneg_left hl he.le
      have hWms' := mul_le_mul_of_nonneg_left hWms he.le
      rw [mul_sub, mul_div_cancel₀ _ he.ne'] at hWms'
      have hA : ε * (A₃ * (1 + Real.log ms)) ≤ A₃ * (ε * (1 + Real.log zs) - ε * Real.log ε) := by
        have : ε * (1 + Real.log ms) ≤ ε * (1 + Real.log zs) - ε * Real.log ε := by
          nlinarith
        nlinarith
      simp only [Lf]
      push_cast at this
      nlinarith
    · -- upper bound
      have hXup : X ≤ C₁ * SW / ε ^ 2 := by
        have h1 : 1 / (ε * K.sbar) ≤ 1 / K.sbar * SW / ε ^ 2 := by
          have hinner : 1 / ε ≤ SW / ε ^ 2 := by
            rw [div_le_div_iff₀ he (by positivity)]; nlinarith
          calc 1 / (ε * K.sbar) = 1 / K.sbar * (1 / ε) := by field_simp
            _ ≤ 1 / K.sbar * (SW / ε ^ 2) := mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = 1 / K.sbar * SW / ε ^ 2 := by ring
        have h2 : G K ε * (1 / (ε * K.d0)) * SW ≤ (1 + K.s / K.sbar) / K.d0 * SW / ε ^ 2 := by
          have : G K ε ≤ (1 + K.s / K.sbar) / ε := by
            unfold G; rw [le_div_iff₀ he]
            have : K.s / (ε * K.sbar) * ε = K.s / K.sbar := by field_simp
            nlinarith
          calc G K ε * (1 / (ε * K.d0)) * SW ≤ (1 + K.s / K.sbar) / ε * (1 / (ε * K.d0)) * SW := by
                gcongr
            _ = (1 + K.s / K.sbar) / K.d0 * SW / ε ^ 2 := by field_simp
        have : C₁ * SW / ε ^ 2 = 1 / K.sbar * SW / ε ^ 2 + (1 + K.s / K.sbar) / K.d0 * SW / ε ^ 2 := by
          simp only [C₁]; ring
        rw [this]; linarith
      have hXpos : 0 < X := by have := hSW1; positivity
      have hl := Real.log_le_log hXpos hXup
      have hSWpos : 0 < SW := by linarith
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hC₁.ne' hSWpos.ne',
        Real.log_pow] at hl
      have hSWl : Real.log SW ≤ Real.log (M + 2) + (I / ε + A₃ * (1 + Real.log M)) := by
        have := Real.log_le_log hSWpos hSW_up
        rw [Real.log_mul (by positivity) hE.ne', Real.log_exp] at this; exact this
      have hMle : (M : ℝ) ≤ C₂ / ε := by
        have := Nat.ceil_lt_add_one (show 0 ≤ 4 * B / (ε * K.d) + 2 by positivity)
        rw [le_div_iff₀ he]
        have : (M : ℝ) * ε ≤ (4 * B / (ε * K.d) + 3) * ε := by
          apply mul_le_mul_of_nonneg_right _ he.le; simp only [M]; linarith
        have e : (4 * B / (ε * K.d) + 3) * ε = 4 * B / K.d + 3 * ε := by field_simp
        simp only [C₂]; nlinarith
      have hlogM : Real.log M ≤ Real.log C₂ - Real.log ε := by
        rw [← Real.log_div hC₂.ne' he.ne']
        exact Real.log_le_log (by exact_mod_cast hM1) hMle
      have hlogM2 : Real.log (M + 2) ≤ Real.log (C₂ + 2) - Real.log ε := by
        rw [← Real.log_div (by positivity) he.ne']
        apply Real.log_le_log (by positivity)
        rw [le_div_iff₀ he]
        have := mul_le_mul_of_nonneg_left hMle he.le
        rw [mul_div_cancel₀ _ he.ne'] at this
        nlinarith
      have := mul_le_mul_of_nonneg_left hl he.le
      have h2 := mul_le_mul_of_nonneg_left hSWl he.le
      rw [mul_add, mul_add, mul_div_cancel₀ _ he.ne'] at h2
      have hA : ε * (A₃ * (1 + Real.log M)) ≤ A₃ * (ε * (1 + Real.log C₂) - ε * Real.log ε) := by
        have : ε * (1 + Real.log M) ≤ ε * (1 + Real.log C₂) - ε * Real.log ε := by nlinarith
        nlinarith
      have hM2' : ε * Real.log (M + 2) ≤ ε * Real.log (C₂ + 2) - ε * Real.log ε := by nlinarith
      simp only [Uf]
      push_cast at this h2 hM2'
      nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact (hbounds ε hε.1 hε.2).1
  · filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact (hbounds ε hε.1 hε.2).2

end ACR.TwoState
