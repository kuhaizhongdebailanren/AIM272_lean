import ACRLifetime.TwoState
import ACRLifetime.Hitting

/-!
# Theorem 5.5(iii), entrance into the high-copy region

For `b > c`, `d > 0` and `0 < H₀ < z* = (b - c)/d`, the `B`-trace chain started at `B₁` reaches
`B_H`, `H = ⌊H₀/ε⌋`, before `B₀` with probability at least `1 - C ε`. By (5.2) the failure
probability is `1 - 1/Σ_{j<H} Π_{v=1}^{j} ρ_v ≤ ρ₁ Σ_{j≥1} Π_{v=2}^{j} ρ_v`, where
`ρ₁ = ε d₀/(a₀ + a)` and `ρ_n ≤ q < 1` for `2 ≤ n` with `ε n ≤ H₀`.
-/

open Finset

namespace ACR.TwoState

/-- Death rates made positive at the unused index `0`. -/
noncomputable def muP (K : Coef) (ε : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else mu K ε n

/-- **Theorem 5.5(iii), entrance.** -/
theorem entrance (K : Coef) (hK : K.Pos) (hbc : K.c < K.b) (hd : 0 < K.d) {H0 : ℝ}
    (hH0 : 0 < H0) (hz : H0 < (K.b - K.c) / K.d) :
    ∃ C > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
      1 - Hit.hitF (lam K) (muP K ε) 0 ⌊H0 / ε⌋₊ 1 ≤ C * ε := by
  have hb : 0 < K.b := lt_of_le_of_lt hK.c hbc
  have ha0 := hK.a0; have hd0 := hK.d0; have ha := hK.a; have hc := hK.c
  set gap := K.b - K.c - K.d * H0
  have hgap : 0 < gap := by
    have : K.d * H0 < K.b - K.c := by rw [lt_div_iff₀ hd] at hz; linarith
    simp only [gap]; linarith
  set q := (K.c + K.d * H0 + gap / 2) / K.b
  have hq1 : q < 1 := by rw [div_lt_one hb]; simp only [gap] at *; linarith
  have hq0 : 0 < q := by simp only [q]; positivity
  set ε0 := min (H0 / 2) (gap / (2 * K.d0))
  refine ⟨K.d0 / (K.a0 + K.a) / (1 - q), by
    have : 0 < 1 - q := by linarith
    positivity, ε0, lt_min (by positivity) (by positivity), fun ε he hε => ?_⟩
  have hεH : ε ≤ H0 / 2 := le_trans hε (min_le_left _ _)
  have hεg : ε * K.d0 ≤ gap / 2 := by
    have := le_trans hε (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set H := ⌊H0 / ε⌋₊
  have hH2 : 2 ≤ H := Nat.le_floor (by rw [le_div_iff₀ he]; push_cast; linarith)
  -- positivity of the rates
  have hp := pos_rates hK he
  have hl : ∀ v, 0 < lam K v := by
    intro v
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [lam]; exact ha0
    · exact hp.lam_pos v hv
  have hm : ∀ v, 0 < muP K ε v := by
    intro v; unfold muP
    split_ifs with hv
    · norm_num
    · exact hp.mu_pos v (Nat.one_le_iff_ne_zero.2 hv)
  -- `ρ₁ = ε d₀ / (a₀ + a)`
  have hrho1 : Hit.rho (lam K) (muP K ε) 1 = ε * K.d0 / (K.a0 + K.a) := by
    simp [Hit.rho, muP, mu, lam]
  -- `ρ_n ≤ q` for `2 ≤ n` with `ε n ≤ H₀`
  have hrho : ∀ n, 2 ≤ n → n < H → Hit.rho (lam K) (muP K ε) n ≤ q := by
    intro n hn hnH
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hεn : ε * n ≤ H0 := by
      have : (n : ℝ) ≤ H0 / ε := le_trans (by exact_mod_cast hnH.le) (Nat.floor_le (by positivity))
      rw [le_div_iff₀ he] at this; linarith
    unfold Hit.rho muP; rw [if_neg (by omega)]
    rw [div_le_iff₀ (hl n)]
    unfold mu lam
    -- `μ_n ≤ n(n-1)(ε d₀ + c + d ε (n-2)) ≤ n(n-1) q b ≤ q λ_n`
    have hnn : (0 : ℝ) ≤ n * ((n : ℝ) - 1) := by nlinarith
    have h1 : ε * K.d0 * n ≤ ε * K.d0 * (n * ((n : ℝ) - 1)) := by
      have : (n : ℝ) ≤ n * ((n : ℝ) - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : ε * K.d * n * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ K.d * H0 * (n * ((n : ℝ) - 1)) := by
      have : ε * ((n : ℝ) - 2) ≤ H0 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hd.le hnn)
      nlinarith
    have h3 : q * K.b = K.c + K.d * H0 + gap / 2 := by simp only [q]; field_simp
    have h4 : 0 ≤ K.a0 + K.a * n := by positivity
    have h5 : ε * K.d0 * (n * ((n : ℝ) - 1)) ≤ gap / 2 * (n * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hεg hnn
    nlinarith [mul_nonneg hq0.le h4]
  -- the failure probability
  have hS := Hit.sumP_pos hl hm (show 0 < H by omega)
  unfold Hit.hitF
  have hnum : ∑ j ∈ Ico 0 1, Hit.P (lam K) (muP K ε) 0 j = 1 := by simp [Hit.P_self]
  rw [hnum]
  set Stot := ∑ j ∈ Ico 0 H, Hit.P (lam K) (muP K ε) 0 j
  have hsplit : Stot = 1 + ∑ j ∈ Ico 1 H, Hit.P (lam K) (muP K ε) 0 j := by
    simp only [Stot]
    rw [sum_eq_sum_Ico_succ_bot (show 0 < H by omega), Hit.P_self]
  set T := ∑ j ∈ Ico 1 H, Hit.P (lam K) (muP K ε) 0 j
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => (Hit.P_pos hl hm 0 j).le
  -- `P_0(j) = ρ₁ Π_{v=2}^{j} ρ_v ≤ ρ₁ q^{j-1}`
  have hPj : ∀ j, 1 ≤ j → j < H → Hit.P (lam K) (muP K ε) 0 j ≤
      Hit.rho (lam K) (muP K ε) 1 * q ^ (j - 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp [Hit.P]
    | succ j hj ih =>
      intro hjH
      rw [Hit.P_succ (by omega), show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      have := ih (by omega)
      have hr := hrho (j + 1) (by omega) hjH
      have hr0 : 0 ≤ Hit.rho (lam K) (muP K ε) (j + 1) := (div_pos (hm _) (hl _)).le
      calc Hit.P (lam K) (muP K ε) 0 j * Hit.rho (lam K) (muP K ε) (j + 1)
          ≤ (Hit.rho (lam K) (muP K ε) 1 * q ^ (j - 1)) * q :=
            mul_le_mul this hr hr0 (by
              have := (div_pos (hm 1) (hl 1)).le; positivity)
        _ = _ := by ring
  have hTle : T ≤ Hit.rho (lam K) (muP K ε) 1 / (1 - q) := by
    have hr1 : 0 ≤ Hit.rho (lam K) (muP K ε) 1 := (div_pos (hm 1) (hl 1)).le
    calc T ≤ ∑ j ∈ Ico 1 H, Hit.rho (lam K) (muP K ε) 1 * q ^ (j - 1) :=
          sum_le_sum fun j hj => hPj j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
      _ = Hit.rho (lam K) (muP K ε) 1 * ∑ k ∈ range (H - 1), q ^ k := by
          rw [← mul_sum, sum_Ico_eq_sum_range]
          congr 1
          exact sum_congr rfl fun k _ => by rw [show 1 + k - 1 = k by omega]
      _ ≤ Hit.rho (lam K) (muP K ε) 1 * (1 / (1 - q)) := by
          gcongr
          have := geom_sum_Ico_le_of_lt_one (x := q) (m := 0) (n := H - 1) hq0.le hq1
          simp only [pow_zero, ← range_eq_Ico] at this; exact this
      _ = _ := by ring
  rw [hsplit, one_sub_div (by linarith)]
  rw [show 1 + T - 1 = T by ring]
  have : T / (1 + T) ≤ T := div_le_self hT0 (by linarith)
  refine this.trans (hTle.trans (le_of_eq ?_))
  rw [hrho1]; ring

end ACR.TwoState
