import ACRLifetime.BirthDeath

/-!
# The polynomial criterion (Theorem 5.4 of arXiv:2612.00935), trace-chain form

For a birth–death chain on `{0, 1, 2, …}` killed at `0`, with cost rates `g_n ≥ 1`, formula
(5.3) from level `1` reads `E_1 cost = (1/μ₁) Σ_{m ≥ 1} g_m W_m`. Hence, with
`M = max_m W_m`:

* `E_1 cost ≥ W_m/μ₁` for every `m`, in particular `≥ M/μ₁`;
* if `g_m ≤ C_g (1+m)^p`, `W_m ≤ M` and `R_n ≤ r < 1` for `n ≥ N`, then
  `E_1 cost ≤ (C_g M/μ₁) (1+N)^p (N + Σ_j r^j (1+j)^p)`.

With the polynomial bounds (5.6) on `g`, `μ` and `N(ε) ≤ C ε^{-p}` this is (5.8):
`c ε^{p} M_ε ≤ E T ≤ C ε^{-P} M_ε`. The log-bias condition (5.7) `R_n ≤ 1 + A/(1+n)` gives
`W_m ≤ W_{n₀} (m/n₀)^A`.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ACR.BD

variable {lam mu g : ℕ → ℝ}

lemma S_one (hp : Pos lam mu) : S lam mu 1 = 1 / mu 1 := by
  simp [S, W]

lemma meanCost_one (hp : Pos lam mu) (hg : ∀ n, 0 ≤ g n) (hS : Tendsto (S lam mu) atTop atTop) :
    meanCost lam mu g 1 = ∑' m, ENNReal.ofReal
      (if 1 ≤ m then g m * W lam mu m / mu 1 else 0) := by
  rw [meanCost_eq hp hg hS]
  refine tsum_congr fun m => ?_
  split_ifs with hm
  · rw [min_eq_right hm, S_one hp]; ring_nf
  · rfl

/-- **Theorem 5.4, lower bound.** `E_1 cost ≥ W_m/μ₁` for every `m ≥ 1`. -/
theorem meanCost_one_ge (hp : Pos lam mu) (hg : ∀ n, 1 ≤ g n)
    (hS : Tendsto (S lam mu) atTop atTop) {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal (W lam mu m / mu 1) ≤ meanCost lam mu g 1 := by
  rw [meanCost_one hp (fun n => le_trans zero_le_one (hg n)) hS]
  refine le_trans ?_ (ENNReal.le_tsum m)
  rw [if_pos hm]
  apply ENNReal.ofReal_le_ofReal
  have hW := W_pos hp m
  have hmu := hp.mu_pos 1 le_rfl
  rw [div_le_div_iff_of_pos_right hmu]
  nlinarith [hg m]

/-- `(1+N+j)^p ≤ (1+N)^p (1+j)^p`. -/
lemma pow_shift_le (N j p : ℕ) :
    (1 + ((N + j : ℕ) : ℝ)) ^ p ≤ (1 + (N : ℝ)) ^ p * (1 + (j : ℝ)) ^ p := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast; nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N), (j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- **Theorem 5.4, upper bound.** -/
theorem meanCost_one_le (hp : Pos lam mu) (hg0 : ∀ n, 0 ≤ g n)
    (hS : Tendsto (S lam mu) atTop atTop) {Cg Mw r : ℝ} {p N : ℕ} (hN : 1 ≤ N)
    (hgb : ∀ m, g m ≤ Cg * (1 + (m : ℝ)) ^ p) (hW : ∀ m, 1 ≤ m → W lam mu m ≤ Mw)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hR : ∀ n, N ≤ n → lam n / mu (n + 1) ≤ r) :
    meanCost lam mu g 1 ≤ ENNReal.ofReal (Cg * Mw / mu 1 * (1 + (N : ℝ)) ^ p *
      (N + ∑' j : ℕ, r ^ j * (1 + (j : ℝ)) ^ p)) := by
  have hmu1 := hp.mu_pos 1 le_rfl
  have hMw : 0 < Mw := lt_of_lt_of_le (W_pos hp 1) (hW 1 le_rfl)
  have hCg : 0 ≤ Cg := by
    have := le_trans (hg0 0) (hgb 0); simp at this; exact this
  -- summability of `r^j (1+j)^p`
  have hsum : Summable (fun j : ℕ => r ^ j * (1 + (j : ℝ)) ^ p) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) ^ p * r ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one p (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have h2 : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr0 hr1
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((h1.add h2).mul_left (2 ^ p))
    -- `(1+j)^p ≤ 2^p (j^p + 1)`
    have hj : (1 + (j : ℝ)) ^ p ≤ 2 ^ p * ((j : ℝ) ^ p + 1) := by
      rcases le_total (1 : ℝ) j with h | h
      · calc (1 + (j : ℝ)) ^ p ≤ (2 * (j : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
          _ = 2 ^ p * (j : ℝ) ^ p := by rw [mul_pow]
          _ ≤ 2 ^ p * ((j : ℝ) ^ p + 1) := by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) p]
      · calc (1 + (j : ℝ)) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
          _ ≤ 2 ^ p * ((j : ℝ) ^ p + 1) := by
              have : 0 ≤ (j : ℝ) ^ p := by positivity
              nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) p]
    have hrj : 0 ≤ r ^ j := by positivity
    calc r ^ j * (1 + (j : ℝ)) ^ p ≤ r ^ j * (2 ^ p * ((j : ℝ) ^ p + 1)) :=
          mul_le_mul_of_nonneg_left hj hrj
      _ = 2 ^ p * ((j : ℝ) ^ p * r ^ j + r ^ j) := by ring
  set T := ∑' j : ℕ, r ^ j * (1 + (j : ℝ)) ^ p
  -- `W_{N+j} ≤ M r^j`
  have hgeo : ∀ j, W lam mu (N + j) ≤ Mw * r ^ j := by
    intro j
    have : ∀ j, W lam mu (N + j) ≤ W lam mu N * r ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, W_succ hp (by omega), pow_succ, ← mul_assoc]
        exact mul_le_mul ih (hR _ (by omega))
          (div_pos (hp.lam_pos _ (by omega)) (hp.mu_pos _ (by omega))).le
          (by have := W_pos hp N; positivity)
    exact (this j).trans (mul_le_mul_of_nonneg_right (hW N hN) (by positivity))
  rw [meanCost_one hp hg0 hS]
  refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by
    split_ifs
    · have := W_pos hp m; have := hg0 m; positivity
    · exact le_rfl)]
  apply ENNReal.ofReal_le_ofReal
  -- reduce to `Σ_{m ∈ Ico 1 L} g W`
  have hrange : ∑ m ∈ range L, (if 1 ≤ m then g m * W lam mu m / mu 1 else 0) =
      (∑ m ∈ Ico 1 L, g m * W lam mu m) / mu 1 := by
    rw [sum_div]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hL]
    simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add]
    exact sum_congr rfl fun m hm => by rw [if_pos (mem_Ico.1 hm).1]
  rw [hrange, div_le_iff₀ hmu1]
  have hsub : ∑ m ∈ Ico 1 L, g m * W lam mu m ≤ ∑ m ∈ Ico 1 (max L N), g m * W lam mu m :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (le_max_left _ _))
      fun m _ _ => by have := W_pos hp m; have := hg0 m; positivity
  rw [← sum_Ico_consecutive _ hN (le_max_right L N)] at hsub
  have hhead : ∑ m ∈ Ico 1 N, g m * W lam mu m ≤ N * (Cg * (1 + (N : ℝ)) ^ p * Mw) := by
    calc ∑ m ∈ Ico 1 N, g m * W lam mu m ≤ ∑ _m ∈ Ico 1 N, Cg * (1 + (N : ℝ)) ^ p * Mw :=
          sum_le_sum fun m hm => by
            obtain ⟨hm1, hmN⟩ := mem_Ico.1 hm
            have hgm : g m ≤ Cg * (1 + (N : ℝ)) ^ p := (hgb m).trans (by
              gcongr)
            exact mul_le_mul hgm (hW m hm1) (W_pos hp m).le (by positivity)
      _ = (N - 1 : ℕ) * (Cg * (1 + (N : ℝ)) ^ p * Mw) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ N * (Cg * (1 + (N : ℝ)) ^ p * Mw) := by
          gcongr; exact_mod_cast Nat.sub_le N 1
  have htail : ∑ m ∈ Ico N (max L N), g m * W lam mu m ≤ Cg * (1 + (N : ℝ)) ^ p * Mw * T := by
    rw [sum_Ico_eq_sum_range]
    calc ∑ j ∈ range (max L N - N), g (N + j) * W lam mu (N + j)
        ≤ ∑ j ∈ range (max L N - N), Cg * (1 + (N : ℝ)) ^ p * Mw * (r ^ j * (1 + (j : ℝ)) ^ p) :=
          sum_le_sum fun j _ => by
            have hg' : g (N + j) ≤ Cg * ((1 + (N : ℝ)) ^ p * (1 + (j : ℝ)) ^ p) :=
              (hgb (N + j)).trans (mul_le_mul_of_nonneg_left (pow_shift_le N j p) hCg)
            have := hgeo j
            calc g (N + j) * W lam mu (N + j) ≤ Cg * ((1 + (N : ℝ)) ^ p * (1 + (j : ℝ)) ^ p) *
                (Mw * r ^ j) := mul_le_mul hg' this (W_pos hp _).le (by positivity)
              _ = _ := by ring
      _ = Cg * (1 + (N : ℝ)) ^ p * Mw * ∑ j ∈ range (max L N - N), r ^ j * (1 + (j : ℝ)) ^ p := by
          rw [mul_sum]
      _ ≤ Cg * (1 + (N : ℝ)) ^ p * Mw * T := by
          gcongr
          exact hsum.sum_le_tsum _ fun j _ => by positivity
  have e : Cg * Mw / mu 1 * (1 + (N : ℝ)) ^ p * (N + T) * mu 1 =
      N * (Cg * (1 + (N : ℝ)) ^ p * Mw) + Cg * (1 + (N : ℝ)) ^ p * Mw * T := by
    field_simp
  rw [e]; linarith

/-- **The log-bias condition (5.7).** If `R_n ≤ 1 + A/(1+n)` for `n₀ ≤ n < m`, then
`W_m ≤ W_{n₀} (m/n₀)^A`. -/
theorem W_log_bias (hp : Pos lam mu) {A : ℝ} (hA : 0 ≤ A) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {m : ℕ}
    (hm : n₀ ≤ m) (hR : ∀ n, n₀ ≤ n → n < m → lam n / mu (n + 1) ≤ 1 + A / (1 + n)) :
    W lam mu m ≤ W lam mu n₀ * ((m : ℝ) / n₀) ^ A := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : (n₀ : ℝ) / n₀ = 1 := div_self (by positivity)
    rw [this, Real.one_rpow, mul_one]
  | succ m hm ih =>
    have ih := ih fun n h1 h2 => hR n h1 (by omega)
    rw [W_succ hp (by omega)]
    have hR' := hR m hm (by omega)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans hn₀ hm
    have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
    -- `1 + A/(1+m) ≤ ((m+1)/m)^A`
    have hstep : 1 + A / (1 + m) ≤ (((m + 1 : ℕ) : ℝ) / m) ^ A := by
      push_cast
      have h1 : 1 + A / (1 + m) ≤ Real.exp (A / (1 + m)) := by
        have := Real.add_one_le_exp (A / (1 + m)); linarith
      have h2 : A / (1 + m) ≤ A * Real.log (((m : ℝ) + 1) / m) := by
        have hl : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / m) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
          have e : 1 - (((m : ℝ) + 1) / m)⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp; ring
          linarith
        rw [show A / (1 + (m : ℝ)) = A * (1 / ((m : ℝ) + 1)) by ring]
        exact mul_le_mul_of_nonneg_left hl hA
      calc 1 + A / (1 + m) ≤ Real.exp (A / (1 + m)) := h1
        _ ≤ Real.exp (A * Real.log (((m : ℝ) + 1) / m)) := Real.exp_le_exp.2 h2
        _ = (((m : ℝ) + 1) / m) ^ A := by
            rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hW := W_pos hp m
    have hrat : 0 ≤ lam m / mu (m + 1) :=
      (div_pos (hp.lam_pos m (by omega)) (hp.mu_pos (m + 1) (by omega))).le
    calc W lam mu m * (lam m / mu (m + 1))
        ≤ (W lam mu n₀ * ((m : ℝ) / n₀) ^ A) * ((((m + 1 : ℕ) : ℝ) / m) ^ A) :=
          mul_le_mul ih (hR'.trans hstep) hrat (by have := W_pos hp n₀; positivity)
      _ = W lam mu n₀ * (((m + 1 : ℕ) : ℝ) / n₀) ^ A := by
          rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
          congr 2
          field_simp

end ACR.BD
