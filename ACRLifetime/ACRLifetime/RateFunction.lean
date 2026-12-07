import Mathlib

/-!
# The rate function of Theorem 5.5(iii) of arXiv:2612.00935

`f(u) = log(b/(c + d u))` is decreasing; `F(z) = ∫₀^z f`. For `b > c`, `F` is maximal at
`z* = (b-c)/d` with value `I = (b - c - c log(b/c))/d`. Riemann sums of `f` with mesh `ε`
are compared with `F`.
-/

open Real intervalIntegral Set Finset

namespace ACR.RateFn

variable {b c d : ℝ}

/-- `f(u) = log b - log(c + d u)`. -/
noncomputable def f (b c d u : ℝ) : ℝ := Real.log b - Real.log (c + d * u)

/-- An antiderivative of `f` on `u ≥ 0`. -/
noncomputable def Φ (b c d u : ℝ) : ℝ :=
  u * Real.log b - ((c + d * u) * Real.log (c + d * u) - (c + d * u)) / d

/-- `F(z) = ∫₀^z f = Φ(z) - Φ(0)`. -/
noncomputable def F (b c d z : ℝ) : ℝ := Φ b c d z - Φ b c d 0

/-- `I = (b - c - c log(b/c))/d`. -/
noncomputable def I (b c d : ℝ) : ℝ := (b - c - c * Real.log (b / c)) / d

/-- `z* = (b - c)/d`. -/
noncomputable def zstar (b c d : ℝ) : ℝ := (b - c) / d

structure Hyp (b c d : ℝ) : Prop where
  hc : 0 < c
  hd : 0 < d
  hbc : c < b

variable (h : Hyp b c d)
include h

lemma b_pos : 0 < b := h.hc.trans h.hbc

lemma arg_pos {u : ℝ} (hu : 0 ≤ u) : 0 < c + d * u := by
  have := h.hc; have := h.hd; positivity

lemma hasDerivAt_Φ {u : ℝ} (hu : 0 ≤ u) : HasDerivAt (Φ b c d) (f b c d u) u := by
  have hp := arg_pos h hu
  have h1 : HasDerivAt (fun u => c + d * u) d u := by
    simpa using ((hasDerivAt_id u).const_mul d).const_add c
  have h2 : HasDerivAt (fun u => (c + d * u) * Real.log (c + d * u) - (c + d * u))
      (d * Real.log (c + d * u)) u := by
    have := (h1.mul (h1.log hp.ne')).sub h1
    convert this using 1
    field_simp
    ring
  have h3 := ((hasDerivAt_id u).mul_const (Real.log b)).sub (h2.div_const d)
  convert h3 using 1
  · simp [f]; field_simp [h.hd.ne']

lemma f_antitone : AntitoneOn (f b c d) (Ici 0) := by
  intro u hu v hv huv
  simp only [Set.mem_Ici] at hu hv
  simp only [f]
  have := Real.log_le_log (arg_pos h hu) (show c + d * u ≤ c + d * v by
    have := h.hd; nlinarith)
  linarith

lemma f_continuousOn : ContinuousOn (f b c d) (Ici 0) := by
  intro u hu
  exact ((continuousAt_const.sub ((continuousAt_const.add (continuousAt_const.mul
    continuousAt_id)).log (arg_pos h hu).ne'))).continuousWithinAt

/-- `∫_x^y f = Φ(y) - Φ(x)` for `0 ≤ x ≤ y`. -/
lemma integral_f {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∫ u in x..y, f b c d u = Φ b c d y - Φ b c d x := by
  apply integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [uIcc_of_le hxy] at hu
    exact hasDerivAt_Φ h (hx.trans hu.1)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact (f_continuousOn h).mono fun u hu => hx.trans hu.1

/-- `f ≥ 0` on `[0, z*]` and `f ≤ 0` on `[z*, ∞)`. -/
lemma f_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ zstar b c d) : 0 ≤ f b c d u := by
  simp only [f, sub_nonneg]
  apply Real.log_le_log (arg_pos h hu)
  simp only [zstar] at hu'
  rw [le_div_iff₀ h.hd] at hu'; linarith

lemma f_nonpos {u : ℝ} (hu' : zstar b c d ≤ u) : f b c d u ≤ 0 := by
  simp only [f, sub_nonpos]
  apply Real.log_le_log (b_pos h)
  simp only [zstar] at hu'
  rw [div_le_iff₀ h.hd] at hu'; linarith

lemma zstar_pos : 0 < zstar b c d := div_pos (by linarith [h.hbc]) h.hd

/-- **`F` is maximal at `z*`.** -/
lemma F_le_I {z : ℝ} (hz : 0 ≤ z) : F b c d z ≤ F b c d (zstar b c d) := by
  have hz0 := zstar_pos h
  rcases le_total z (zstar b c d) with hle | hle
  · have : 0 ≤ ∫ u in z..zstar b c d, f b c d u :=
      integral_nonneg hle fun u hu => f_nonneg h (hz.trans hu.1) hu.2
    rw [integral_f h hz hle] at this
    simp only [F]; linarith
  · have h0 : 0 ≤ ∫ u in zstar b c d..z, -f b c d u :=
      integral_nonneg hle fun u hu => neg_nonneg.2 (f_nonpos h hu.1)
    have : ∫ u in zstar b c d..z, f b c d u ≤ 0 := by
      rw [intervalIntegral.integral_neg] at h0; linarith
    rw [integral_f h hz0.le hle] at this
    simp only [F]; linarith

/-- The value of the maximum. -/
lemma F_zstar : F b c d (zstar b c d) = I b c d := by
  have := h.hc; have := h.hd; have hb := b_pos h
  have e : c + d * zstar b c d = b := by simp only [zstar]; field_simp; ring
  simp only [F, Φ, mul_zero, add_zero]
  rw [e]
  simp only [I, zstar]
  rw [Real.log_div hb.ne' h.hc.ne']
  field_simp
  ring

lemma F_continuous : ContinuousOn (F b c d) (Ici 0) := by
  have : ContinuousOn (Φ b c d) (Ici 0) := fun u hu =>
    (hasDerivAt_Φ h hu).continuousAt.continuousWithinAt
  exact this.sub continuousOn_const

/-! ### Riemann sums of the decreasing function `f` -/

omit h in
lemma telescope (u : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Ico 1 m, (u n - u (n - 1)) = u (m - 1) - u 0 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub u (m - 1)
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 1 + k - 1 = k by omega, add_comm]

/-- `ε Σ_{n=1}^{m-1} f(ε n) ≤ F(ε (m - 1))`. -/
lemma riemann_upper {ε : ℝ} (he : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ε * ∑ n ∈ Ico 1 m, f b c d (ε * n) ≤ F b c d (ε * ((m - 1 : ℕ) : ℝ)) := by
  have key : ∀ n : ℕ, 1 ≤ n → ε * f b c d (ε * n) ≤
      ∫ u in ε * ((n - 1 : ℕ) : ℝ)..ε * n, f b c d u := by
    intro n hn
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rw [hc]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlo : 0 ≤ ε * ((n : ℝ) - 1) := mul_nonneg he.le (by linarith)
    have hle : ε * ((n : ℝ) - 1) ≤ ε * n := by nlinarith
    have : ∫ u in ε * ((n : ℝ) - 1)..ε * n, f b c d (ε * n) ≤
        ∫ u in ε * ((n : ℝ) - 1)..ε * n, f b c d u := by
      apply integral_mono_on hle _root_.intervalIntegrable_const
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hle]
        exact (f_continuousOn h).mono fun u hu => hlo.trans hu.1
      · intro u hu
        exact f_antitone h (hlo.trans hu.1) (show (0:ℝ) ≤ ε * n by positivity) hu.2
    rw [integral_const, smul_eq_mul] at this
    convert this using 1; ring
  calc ε * ∑ n ∈ Ico 1 m, f b c d (ε * n) = ∑ n ∈ Ico 1 m, ε * f b c d (ε * n) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ Ico 1 m, ∫ u in ε * ((n - 1 : ℕ) : ℝ)..ε * n, f b c d u :=
        Finset.sum_le_sum fun n hn => key n (Finset.mem_Ico.1 hn).1
    _ = ∑ n ∈ Ico 1 m, (Φ b c d (ε * n) - Φ b c d (ε * ((n - 1 : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        exact integral_f h (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) he.le)
    _ = F b c d (ε * ((m - 1 : ℕ) : ℝ)) := by
        rw [telescope (fun n : ℕ => Φ b c d (ε * n)) m]; simp [F]

/-- `ε Σ_{n=1}^{m-1} f(ε n) ≥ F(ε m) - F(ε)`. -/
lemma riemann_lower {ε : ℝ} (he : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    F b c d (ε * m) - F b c d ε ≤ ε * ∑ n ∈ Ico 1 m, f b c d (ε * n) := by
  have key : ∀ n : ℕ, 1 ≤ n → ∫ u in ε * n..ε * ((n + 1 : ℕ) : ℝ), f b c d u ≤
      ε * f b c d (ε * n) := by
    intro n hn
    push_cast
    have hlo : 0 ≤ ε * (n : ℝ) := by positivity
    have hle : ε * (n : ℝ) ≤ ε * ((n : ℝ) + 1) := by nlinarith
    have : ∫ u in ε * (n : ℝ)..ε * ((n : ℝ) + 1), f b c d u ≤
        ∫ u in ε * (n : ℝ)..ε * ((n : ℝ) + 1), f b c d (ε * n) := by
      apply integral_mono_on hle _ _root_.intervalIntegrable_const
      · intro u hu
        exact f_antitone h hlo (hlo.trans hu.1) hu.1
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hle]
        exact (f_continuousOn h).mono fun u hu => hlo.trans hu.1
    rw [integral_const, smul_eq_mul] at this
    convert this using 1; ring
  calc F b c d (ε * m) - F b c d ε
      = ∑ n ∈ Ico 1 m, (Φ b c d (ε * ((n + 1 : ℕ) : ℝ)) - Φ b c d (ε * n)) := by
        have := telescope (fun n : ℕ => Φ b c d (ε * ((n + 1 : ℕ) : ℝ))) m
        simp only [Nat.sub_add_cancel (show 1 ≤ 1 from le_rfl)] at this
        rw [show ∑ n ∈ Ico 1 m, (Φ b c d (ε * ((n + 1 : ℕ) : ℝ)) - Φ b c d (ε * n)) =
            ∑ n ∈ Ico 1 m, (Φ b c d (ε * ((n + 1 : ℕ) : ℝ)) -
              Φ b c d (ε * ((n - 1 + 1 : ℕ) : ℝ))) from Finset.sum_congr rfl fun n hn => by
                rw [Nat.sub_add_cancel (Finset.mem_Ico.1 hn).1]]
        rw [this, Nat.sub_add_cancel hm]
        simp [F]
    _ = ∑ n ∈ Ico 1 m, ∫ u in ε * n..ε * ((n + 1 : ℕ) : ℝ), f b c d u := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_f h (by positivity) (mul_le_mul_of_nonneg_left (by push_cast; linarith) he.le)]
    _ ≤ ∑ n ∈ Ico 1 m, ε * f b c d (ε * n) :=
        Finset.sum_le_sum fun n hn => key n (Finset.mem_Ico.1 hn).1
    _ = ε * ∑ n ∈ Ico 1 m, f b c d (ε * n) := by rw [Finset.mul_sum]

end ACR.RateFn
