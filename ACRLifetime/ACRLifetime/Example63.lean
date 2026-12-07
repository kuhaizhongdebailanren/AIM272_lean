import ACRLifetime.TwoState

/-!
# Example 6.3 with an `ε`-dependent birth constant

`B → A` with constants `1, ε` and `B → B + X` with forward constant `β > 0` and reverse constant
`ε`: `E_{A₁} T = 1/ε + (1 + 1/ε)(e^{β/ε} - 1)/β`. For `β = 1` this is formula (6.3).
-/

open Finset Filter Topology

namespace ACR.TwoState

/-- The network of Example 6.3 with birth constant `β`. -/
def Kβ (β : ℝ) : Coef := ⟨1, 1, β, 1, 0, 0, 0, 0⟩

lemma Kβ_pos {β : ℝ} (hb : 0 < β) : (Kβ β).Pos :=
  ⟨one_pos, one_pos, hb, one_pos, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- **Example 6.3 (general birth constant).** -/
theorem example_6_3_beta {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) :
    meanLife (Kβ β) ε =
      ENNReal.ofReal (1 / ε + (1 + 1 / ε) * (Real.exp (β / ε) - 1) / β) := by
  have hp := pos_rates (Kβ_pos hb) he
  -- `W_m = (ε/β) (β/ε)^m / m!`
  have hW : ∀ m, 1 ≤ m → BD.W (lam (Kβ β)) (mu (Kβ β) ε) m =
      ε / β * (β / ε) ^ m / m.factorial := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [BD.W]; field_simp
    | succ m hm ih =>
      rw [BD.W_succ hp hm, ih]
      simp only [lam, mu, Kβ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  have hS : Tendsto (BD.S (lam (Kβ β)) (mu (Kβ β) ε)) atTop atTop := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * β / ε)
    refine BD.S_tendsto_of hp ((BD.muW_tendsto_zero hp (n₀ := n₀ + 1) (by omega) ?_
      (A := ε) he ?_).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    · intro n hn
      have : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      simp only [lam, mu, Kβ, zero_mul, mul_zero, add_zero, mul_one]; push_cast
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ he] at hn₀
      nlinarith
    · intro m hm
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [mu, Kβ, zero_mul, mul_zero, add_zero, mul_one]
      have : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left this he.le
  rw [meanLife_eq (Kβ_pos hb) he hS]
  have hsum : HasSum (fun m => if 1 ≤ m then BD.W (lam (Kβ β)) (mu (Kβ β) ε) m else 0)
      (ε / β * (Real.exp (β / ε) - 1)) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp ℝ (β / ε)
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 : HasSum (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    have h3 := (h1.sub h2).mul_left (ε / β)
    convert h3 using 1
    funext m
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [if_pos (show 1 ≤ m from h), hW m h, if_neg (by omega)]; ring
  have hnn : ∀ m, 0 ≤ (if 1 ≤ m then BD.W (lam (Kβ β)) (mu (Kβ β) ε) m else 0) := fun m => by
    split_ifs with h
    · exact (BD.W_pos hp m).le
    · exact le_rfl
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  have hG : G (Kβ β) ε = 1 + 1 / ε := by simp [G, Kβ]
  rw [hG]
  have hexp : 0 ≤ Real.exp (β / ε) - 1 := by
    have := Real.add_one_le_exp (β / ε); have : 0 < β / ε := by positivity
    linarith
  simp only [show (Kβ β).d0 = 1 from rfl, show (Kβ β).sbar = 1 from rfl, mul_one]
  have h1 : (0 : ℝ) ≤ 1 + 1 / ε := by positivity
  have h2 : (0 : ℝ) ≤ 1 / ε := by positivity
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
    ← ENNReal.ofReal_add h2 (mul_nonneg (mul_nonneg h1 h2) (by positivity))]
  congr 1
  field_simp

end ACR.TwoState
