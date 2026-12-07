import Mathlib

/-!
# Example 3.6 of arXiv:2612.00935: no exponential Lyapunov function

Expression network `∅ ⇄ P + Q` (production `4`, degradation `1`), `P + Q ⇄ 2P`, `P + Q ⇄ 2Q`
(all other constants `1`), on the class `Γ = {(p, q) : p + q even}`. For no weights
`w_P, w_Q > 0` and `θ > 0` does `V = e^{θ(w_P p + w_Q q)}` satisfy `Q₀V ≤ -cV + B` on `Γ`: at
`(2n, 0)` or at `(0, 2n)` the drift `Q₀V` is nonnegative while `V → ∞`.
-/

open Real

namespace ACR.ExamplePair

/-- Mass-action generator of the expression network. -/
noncomputable def gen (f : ℕ × ℕ → ℝ) (p q : ℕ) : ℝ :=
  4 * (f (p + 1, q + 1) - f (p, q)) +
  (p : ℝ) * q * (f (p - 1, q - 1) - f (p, q)) +
  (p : ℝ) * q * (f (p + 1, q - 1) - f (p, q)) +
  (p : ℝ) * ((p : ℝ) - 1) * (f (p - 1, q + 1) - f (p, q)) +
  (p : ℝ) * q * (f (p - 1, q + 1) - f (p, q)) +
  (q : ℝ) * ((q : ℝ) - 1) * (f (p + 1, q - 1) - f (p, q))

/-- The exponential test function. -/
noncomputable def V (θ wP wQ : ℝ) (x : ℕ × ℕ) : ℝ := exp (θ * (wP * x.1 + wQ * x.2))

lemma exp_unbounded {a : ℝ} (ha : 0 < a) (B : ℝ) : ∃ n : ℕ, B < exp (a * (2 * n)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (2 * a))
  refine ⟨n, ?_⟩
  have h1 : B < a * (2 * n) := by rw [div_lt_iff₀ (by positivity)] at hn; linarith
  have := add_one_le_exp (a * (2 * n)); linarith

/-- **Example 3.6.** No exponential function `e^{θ(w_P p + w_Q q)}` satisfies a geometric drift
condition `Q₀V ≤ -cV + B` on the class `{p + q even}`. -/
theorem no_exp_lyapunov {θ wP wQ c B : ℝ} (hθ : 0 < θ) (hP : 0 < wP) (hQ : 0 < wQ) (hc : 0 < c) :
    ¬ ∀ p q : ℕ, Even (p + q) → gen (V θ wP wQ) p q ≤ -c * V θ wP wQ (p, q) + B := by
  intro hdrift
  rcases le_total wP wQ with hle | hle
  · -- along `(2n, 0)` the drift is nonnegative
    obtain ⟨n, hn⟩ := exp_unbounded (mul_pos hθ hP) (B / c)
    have hd := hdrift (2 * n) 0 (by simp)
    have hnn : 0 ≤ gen (V θ wP wQ) (2 * n) 0 := by
      unfold gen V
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero, Nat.zero_sub,
        Nat.cast_mul, Nat.cast_ofNat]
      have h1 : exp (θ * (wP * ((2 * n : ℕ) : ℝ))) ≤
          exp (θ * (wP * (((2 * n + 1 : ℕ)) : ℝ) + wQ * ((1 : ℕ) : ℝ))) := by
        apply exp_le_exp.2; push_cast; nlinarith
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [mul_zero, Nat.cast_zero, zero_mul, zero_sub, add_zero]
        push_cast at h1 ⊢; simp only [mul_zero] at h1; linarith
      · have h2 : exp (θ * (wP * ((2 * n : ℕ) : ℝ))) ≤
            exp (θ * (wP * ((2 * n - 1 : ℕ) : ℝ) + wQ * ((1 : ℕ) : ℝ))) := by
          apply exp_le_exp.2
          rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
        have hp : (0 : ℝ) ≤ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
          nlinarith
        push_cast at h1 h2 ⊢
        have := mul_nonneg hp (sub_nonneg.2 h2)
        nlinarith
    have hV : V θ wP wQ (2 * n, 0) = exp (θ * wP * (2 * n)) := by
      unfold V; push_cast; ring_nf
    rw [hV] at hd
    have : c * exp (θ * wP * (2 * n)) ≤ B := by linarith
    rw [div_lt_iff₀ hc] at hn
    linarith [show exp (θ * wP * (2 * n)) * c = c * exp (θ * wP * (2 * n)) by ring]
  · -- along `(0, 2n)`
    obtain ⟨n, hn⟩ := exp_unbounded (mul_pos hθ hQ) (B / c)
    have hd := hdrift 0 (2 * n) (by simp)
    have hnn : 0 ≤ gen (V θ wP wQ) 0 (2 * n) := by
      unfold gen V
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, add_zero, Nat.zero_sub,
        Nat.cast_mul, Nat.cast_ofNat]
      have h1 : exp (θ * (wQ * ((2 * n : ℕ) : ℝ))) ≤
          exp (θ * (wP * ((1 : ℕ) : ℝ) + wQ * (((2 * n + 1 : ℕ)) : ℝ))) := by
        apply exp_le_exp.2; push_cast; nlinarith
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [mul_zero, Nat.cast_zero, zero_mul, zero_sub, add_zero]
        push_cast at h1 ⊢; simp only [mul_zero] at h1; linarith
      · have h2 : exp (θ * (wQ * ((2 * n : ℕ) : ℝ))) ≤
            exp (θ * (wP * ((1 : ℕ) : ℝ) + wQ * ((2 * n - 1 : ℕ) : ℝ))) := by
          apply exp_le_exp.2
          rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
        have hp : (0 : ℝ) ≤ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
          nlinarith
        push_cast at h1 h2 ⊢
        have := mul_nonneg hp (sub_nonneg.2 h2)
        nlinarith
    have hV : V θ wP wQ (0, 2 * n) = exp (θ * wQ * (2 * n)) := by
      unfold V; push_cast; ring_nf
    rw [hV] at hd
    have : c * exp (θ * wQ * (2 * n)) ≤ B := by linarith
    rw [div_lt_iff₀ hc] at hn
    linarith [show exp (θ * wQ * (2 * n)) * c = c * exp (θ * wQ * (2 * n)) by ring]

end ACR.ExamplePair
