import ACRLifetime.BirthDeath

/-!
# The two-state switch (Section 5.3 of arXiv:2612.00935): formula (5.5), Theorem 5.5(i),
# and Example 6.3

One switch molecule in state `A` or `B` and a species `X`:
`B → A` (`s`, reverse `ε s̄`), `B → B + X` (`a₀`, reverse `ε d₀`),
`B + X → B + 2X` (`a`, reverse `c`), `B + 2X → B + 3X` (`b`, reverse `ε d`).
With stochastic mass-action kinetics, `A_n → B_n` at rate `ε s̄`, `B_n → A_n` at rate `s`,
`B_n → B_{n+1}` at rate `λ_n = a₀ + a n + b n(n-1)` and `B_n → B_{n-1}` at rate
`μ_n = ε d₀ n + c n(n-1) + ε d n(n-1)(n-2)`. The lifetime is `T = τ_{B₀}`.
-/

open Finset Filter Topology

namespace ACR.TwoState

/-- Coefficients of the two-state switch (all fixed). -/
structure Coef where
  s : ℝ
  sbar : ℝ
  a0 : ℝ
  d0 : ℝ
  a : ℝ
  c : ℝ
  b : ℝ
  d : ℝ

/-- Positivity assumptions (`a, b, c, d` may vanish, as in Example 6.3). -/
structure Coef.Pos (K : Coef) : Prop where
  s : 0 < K.s
  sbar : 0 < K.sbar
  a0 : 0 < K.a0
  d0 : 0 < K.d0
  a : 0 ≤ K.a
  c : 0 ≤ K.c
  b : 0 ≤ K.b
  d : 0 ≤ K.d

variable (K : Coef) (ε : ℝ)

/-- Birth rates of `X` in configuration `B`. -/
def lam (n : ℕ) : ℝ := K.a0 + K.a * n + K.b * n * ((n : ℝ) - 1)
/-- Death rates of `X` in configuration `B`. -/
def mu (n : ℕ) : ℝ :=
  ε * K.d0 * n + K.c * n * ((n : ℝ) - 1) + ε * K.d * n * ((n : ℝ) - 1) * ((n : ℝ) - 2)

/-- The cost rate in `B`-time: each visit to `A` (rate `s`) adds mean `1/(ε s̄)`. -/
noncomputable def G : ℝ := 1 + K.s / (ε * K.sbar)

/-- The truncated system for `(E_{A_n}[T ∧ σ_{N+1}], E_{B_n}[T ∧ σ_{N+1}])`. -/
def TwoSys (N : ℕ) (hA hB : ℕ → ℝ) : Prop :=
  hB 0 = 0 ∧ hB (N + 1) = 0 ∧
    (∀ n ∈ Icc 1 N, ε * K.sbar * (hB n - hA n) = -1) ∧
    ∀ n ∈ Icc 1 N, K.s * (hA n - hB n) + lam K n * (hB (n + 1) - hB n) +
      mu K ε n * (hB (n - 1) - hB n) = -1

variable {K ε}

lemma pos_rates (hK : K.Pos) (he : 0 < ε) : BD.Pos (lam K) (mu K ε) := by
  have := hK.a0; have := hK.d0; have := hK.a; have := hK.b; have := hK.c; have := hK.d
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold lam
    have : 0 ≤ K.b * n * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    positivity
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold mu
    have : 0 ≤ K.c * n * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n; simp; positivity
    · have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have : 0 ≤ ε * K.d * n * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      have : 0 < ε * K.d0 * n := by positivity
      linarith

/-- The truncated two-dimensional system reduces to the birth–death system with cost `G`:
`h_A = h_B + 1/(ε s̄)`. -/
lemma twoSys_iff (hK : K.Pos) (he : 0 < ε) (N : ℕ) (hA hB : ℕ → ℝ) :
    TwoSys K ε N hA hB ↔
      BD.Sys (lam K) (mu K ε) (fun _ => G K ε) N hB ∧
        ∀ n ∈ Icc 1 N, hA n = hB n + 1 / (ε * K.sbar) := by
  have hes : 0 < ε * K.sbar := mul_pos he hK.sbar
  constructor
  · rintro ⟨h0, hN, hAeq, hBeq⟩
    have hA' : ∀ n ∈ Icc 1 N, hA n = hB n + 1 / (ε * K.sbar) := fun n hn => by
      have h := hAeq n hn
      have : hA n - hB n = 1 / (ε * K.sbar) := by rw [eq_div_iff hes.ne']; linarith
      linarith
    refine ⟨⟨h0, hN, fun y hy => ?_⟩, hA'⟩
    have := hBeq y hy
    rw [hA' y hy] at this
    simp only [G]
    have e : K.s * (hB y + 1 / (ε * K.sbar) - hB y) = K.s / (ε * K.sbar) := by field_simp; ring
    linarith
  · rintro ⟨⟨h0, hN, hsys⟩, hA'⟩
    refine ⟨h0, hN, fun n hn => ?_, fun n hn => ?_⟩
    · rw [hA' n hn, show hB n - (hB n + 1 / (ε * K.sbar)) = -(1 / (ε * K.sbar)) by ring,
        mul_neg, mul_one_div_cancel hes.ne']
    · rw [hA' n hn]
      have := hsys n hn
      simp only [G] at this
      have e : K.s * (hB n + 1 / (ε * K.sbar) - hB n) = K.s / (ε * K.sbar) := by field_simp; ring
      linarith

variable (K ε) in
/-- The `A`-component of the unique solution of the truncated system. -/
noncomputable def solA (N n : ℕ) : ℝ := BD.cN (lam K) (mu K ε) (fun _ => G K ε) N n + 1 / (ε * K.sbar)

lemma solA_spec (hK : K.Pos) (he : 0 < ε) (N : ℕ) :
    TwoSys K ε N (solA K ε N) (BD.cN (lam K) (mu K ε) (fun _ => G K ε) N) ∧
    ∀ hA hB, TwoSys K ε N hA hB → ∀ n ∈ Icc 1 N, hA n = solA K ε N n := by
  have hp := pos_rates hK he
  refine ⟨(twoSys_iff hK he N _ _).2 ⟨BD.cN_sys hp N, fun n _ => rfl⟩, ?_⟩
  intro hA hB h n hn
  obtain ⟨hsys, hA'⟩ := (twoSys_iff hK he N hA hB).1 h
  rw [hA' n hn, BD.sys_unique hp hsys (BD.cN_sys hp N) n (by simp at hn; omega)]
  rfl

variable (K ε) in
/-- `E_{A₁} T`: the increasing limit of the truncated mean exit times. -/
noncomputable def meanLife : ENNReal := ⨆ N, ENNReal.ofReal (solA K ε (N + 1) 1)

/-- **Formula (5.5).** If the chain reaches `B₀` almost surely (`S_j → ∞`),
`E_{A₁} T = 1/(ε s̄) + (1 + s/(ε s̄)) (1/(ε d₀)) Σ_{m ≥ 1} W_m`. -/
theorem meanLife_eq (hK : K.Pos) (he : 0 < ε)
    (hS : Tendsto (BD.S (lam K) (mu K ε)) atTop atTop) :
    meanLife K ε = ENNReal.ofReal (1 / (ε * K.sbar)) +
      ENNReal.ofReal (G K ε) * ENNReal.ofReal (1 / (ε * K.d0)) *
        ∑' m, ENNReal.ofReal (if 1 ≤ m then BD.W (lam K) (mu K ε) m else 0) := by
  have hp := pos_rates hK he
  have hG : 0 ≤ G K ε := by
    have := hK.s; have := hK.sbar; unfold G; positivity
  have hmc := BD.meanCost_eq hp (g := fun _ => G K ε) (fun _ => hG) hS 1
  -- the truncated values
  have hval : ∀ N, ENNReal.ofReal (solA K ε (N + 1) 1) =
      ENNReal.ofReal (1 / (ε * K.sbar)) +
        ENNReal.ofReal (BD.cN (lam K) (mu K ε) (fun _ => G K ε) (N + 1) 1) := by
    intro N
    have hc0 : 0 ≤ BD.cN (lam K) (mu K ε) (fun _ => G K ε) (N + 1) 1 := by
      rw [BD.cN_green]
      refine Finset.sum_nonneg fun m hm => ?_
      simp at hm
      have hW := BD.W_pos hp m
      have hS1 : BD.S (lam K) (mu K ε) (min m 1) = BD.S (lam K) (mu K ε) 1 := by
        rw [min_eq_right hm.1]
      have hSm := BD.S_mono hp (lam := lam K) (mu := mu K ε) (show 1 ≤ m from hm.1)
      have hSN := BD.S_mono hp (lam := lam K) (mu := mu K ε) (show m ≤ N + 1 + 1 by omega)
      have hSpos := BD.S_pos hp (lam := lam K) (mu := mu K ε) (show 1 ≤ N + 1 + 1 by omega)
      have hS1pos := BD.S_pos hp (lam := lam K) (mu := mu K ε) (show 1 ≤ 1 by omega)
      rw [hS1]
      have : BD.S (lam K) (mu K ε) m * BD.S (lam K) (mu K ε) 1 /
          BD.S (lam K) (mu K ε) (N + 1 + 1) ≤ BD.S (lam K) (mu K ε) 1 := by
        rw [div_le_iff₀ hSpos]; nlinarith
      have : 0 ≤ BD.S (lam K) (mu K ε) 1 - BD.S (lam K) (mu K ε) m *
          BD.S (lam K) (mu K ε) 1 / BD.S (lam K) (mu K ε) (N + 1 + 1) := by linarith
      positivity
    rw [solA, ENNReal.ofReal_add hc0 (by have := hK.sbar; positivity), add_comm]
  unfold meanLife
  simp_rw [hval]
  rw [← ENNReal.add_iSup]
  congr 1
  -- `meanCost 1 = Σ G W_m S_1`
  have hmc' : (⨆ N, ENNReal.ofReal (BD.cN (lam K) (mu K ε) (fun _ => G K ε) (N + 1) 1)) =
      BD.meanCost (lam K) (mu K ε) (fun _ => G K ε) 1 := rfl
  rw [hmc', hmc]
  have hS1 : BD.S (lam K) (mu K ε) 1 = 1 / (ε * K.d0) := by
    simp [BD.S, BD.W, mu]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  split_ifs with hm
  · rw [min_eq_right hm, hS1, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by
      have := hK.d0; positivity)]
    congr 1; ring
  · simp

/-- `μ_m ≤ (ε d₀ + c + ε d) (m+1)³`. -/
lemma mu_le (hK : K.Pos) (he : 0 < ε) (m : ℕ) (hm : 1 ≤ m) :
    mu K ε m ≤ (ε * K.d0 + K.c + ε * K.d) * ((m : ℝ) + 1) ^ 3 := by
  have := hK.d0; have := hK.c; have := hK.d
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b1 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have b2 : (m : ℝ) * ((m : ℝ) - 1) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have b3 : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ ((m : ℝ) + 1) ^ 3 := by
    nlinarith [sq_nonneg ((m : ℝ) + 1), sq_nonneg (m : ℝ)]
  unfold mu
  have e1 : ε * K.d0 * m ≤ ε * K.d0 * ((m : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left b1 (by positivity)
  have e2 : K.c * (m * ((m : ℝ) - 1)) ≤ K.c * ((m : ℝ) + 1) ^ 3 :=
    mul_le_mul_of_nonneg_left b2 hK.c
  have e3 : ε * K.d * (m * ((m : ℝ) - 1) * ((m : ℝ) - 2)) ≤ ε * K.d * ((m : ℝ) + 1) ^ 3 :=
    mul_le_mul_of_nonneg_left b3 (by positivity)
  have : K.c * m * ((m : ℝ) - 1) = K.c * (m * ((m : ℝ) - 1)) := by ring
  have : ε * K.d * m * ((m : ℝ) - 1) * ((m : ℝ) - 2) =
    ε * K.d * (m * ((m : ℝ) - 1) * ((m : ℝ) - 2)) := by ring
  nlinarith

/-- **Recurrence of the two-state switch** (`d > 0`): `S_j → ∞`, so `B₀` is reached almost
surely. -/
lemma recurrent (hK : K.Pos) (hd : 0 < K.d) (he : 0 < ε) :
    Tendsto (BD.S (lam K) (mu K ε)) atTop atTop := by
  have hp := pos_rates hK he
  have := hK.a0; have := hK.a; have := hK.b; have := hK.c; have := hK.d0
  set B := K.a0 + K.a + K.b
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * B / (ε * K.d) + 2)
  refine BD.S_tendsto_of hp ((BD.muW_tendsto_zero hp (n₀ := n₀ + 2) (by omega) ?_
    (A := ε * K.d0 + K.c + ε * K.d) (by positivity) (mu_le hK he)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  intro n hn
  have hn' : (n₀ : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ n := by linarith [(Nat.cast_nonneg n₀ : (0:ℝ) ≤ n₀)]
  have hlam : lam K n ≤ B * (n : ℝ) ^ 2 := by
    unfold lam; simp only [B]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : K.a * n ≤ K.a * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK.a
    have : K.b * n * ((n : ℝ) - 1) ≤ K.b * (n : ℝ) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hK.b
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

/-- A uniform geometric bound on `W_m` when `b < c`: there are `C₀` and `q < 1`, independent of
`ε ∈ (0, 1]`, with `W_m ≤ C₀ q^m` for all `m ≥ 1`. -/
lemma W_geom_bound (hK : K.Pos) (hbc : K.b < K.c) :
    ∃ C₀ > 0, ∃ q, 0 < q ∧ q < 1 ∧ ∀ ε, 0 < ε → ∀ m, 1 ≤ m →
      BD.W (lam K) (mu K ε) m ≤ C₀ * q ^ m := by
  have hc : 0 < K.c := lt_of_le_of_lt hK.b hbc
  have := hK.a0; have := hK.a; have := hK.b
  set q := (1 + K.b / K.c) / 2
  have hq1 : q < 1 := by
    have : K.b / K.c < 1 := (div_lt_one hc).2 hbc
    simp only [q]; linarith
  have hq0 : 0 < q := by simp only [q]; positivity
  -- the `ε = 0` ratios `r_n = λ_n / (c (n+1) n)`
  set r : ℕ → ℝ := fun n => lam K n / (K.c * ((n : ℝ) + 1) * n)
  have hr_pos : ∀ n, 1 ≤ n → 0 < r n := fun n hn => by
    have := (pos_rates hK (ε := 1) one_pos).lam_pos n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [r]; positivity
  -- `r_n ≤ q` eventually
  set κ := q * K.c - K.b
  have hκ : 0 < κ := by
    have : (1 + K.b / K.c) / 2 * K.c - K.b = (K.c - K.b) / 2 := by field_simp; ring
    simp only [κ, q]; rw [this]; linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((|K.a - K.b - q * K.c| + K.a0) / κ + 1)
  have hr_le : ∀ n, n₁ ≤ n → 1 ≤ n → r n ≤ q := by
    intro n hn hn1
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h2 : (|K.a - K.b - q * K.c| + K.a0) / κ + 1 ≤ n :=
      le_trans hn₁ (by exact_mod_cast hn)
    have h3 : |K.a - K.b - q * K.c| + K.a0 ≤ κ * (n - 1) := by
      rw [div_add_one hκ.ne', div_le_iff₀ hκ] at h2; linarith
    simp only [r]
    rw [div_le_iff₀ (by positivity)]
    unfold lam
    have : (K.a - K.b - q * K.c) * n ≤ |K.a - K.b - q * K.c| * n :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have : |K.a - K.b - q * K.c| * n + K.a0 ≤ κ * (n : ℝ) ^ 2 := by nlinarith
    simp only [κ] at this
    nlinarith
  -- `W_m ≤ W⁰_m := Π r_n`
  set W0 : ℕ → ℝ := fun m => ∏ n ∈ Ico 1 m, r n
  have hW_le : ∀ ε, 0 < ε → ∀ m, BD.W (lam K) (mu K ε) m ≤ W0 m := by
    intro ε he m
    unfold BD.W
    refine Finset.prod_le_prod (fun n hn => ?_) fun n hn => ?_
    · simp at hn
      exact div_nonneg ((pos_rates hK he).lam_pos n hn.1).le
        ((pos_rates hK he).mu_pos (n + 1) (by omega)).le
    · simp at hn
      have hl := (pos_rates hK he).lam_pos n hn.1
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
      apply div_le_div_of_nonneg_left hl.le (by positivity)
      unfold mu; push_cast
      have : 0 ≤ ε * K.d0 * ((n : ℝ) + 1) := by have := hK.d0; positivity
      have : 0 ≤ ε * K.d * ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) * ((n : ℝ) + 1 - 2) := by
        have := hK.d; have : 0 ≤ (n : ℝ) + 1 - 2 := by linarith
        have : 0 ≤ (n : ℝ) + 1 - 1 := by linarith
        positivity
      nlinarith
  -- geometric bound for `W⁰`
  set N₁ := max n₁ 1
  set C₀ := ∑ m ∈ Finset.range (N₁ + 1), W0 m / q ^ m + 1
  have hW0pos : ∀ m, 0 < W0 m := fun m => Finset.prod_pos fun n hn => by
    simp at hn; exact hr_pos n hn.1
  have hC₀ : 0 < C₀ := by
    have : 0 ≤ ∑ m ∈ Finset.range (N₁ + 1), W0 m / q ^ m :=
      Finset.sum_nonneg fun m _ => by have := hW0pos m; positivity
    simp only [C₀]; linarith
  have hW0_geom : ∀ m, W0 m ≤ C₀ * q ^ m := by
    intro m
    have hsingle : ∀ k ∈ Finset.range (N₁ + 1), W0 k / q ^ k ≤ C₀ := fun k hk => by
      have := Finset.single_le_sum (f := fun m => W0 m / q ^ m)
        (fun m _ => by have := hW0pos m; positivity) hk
      simp only [C₀]; simp only at this; linarith
    rcases Nat.lt_or_ge m (N₁ + 1) with hm | hm
    · have := hsingle m (Finset.mem_range.2 hm)
      rw [div_le_iff₀ (by positivity)] at this; exact this
    · -- `W⁰_m ≤ W⁰_{N₁} q^{m - N₁}`
      have hstep : ∀ k, W0 (N₁ + k) ≤ W0 N₁ * q ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hrk := hr_le (N₁ + k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
            (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
          have e : W0 (N₁ + (k + 1)) = W0 (N₁ + k) * r (N₁ + k) := by
            simp only [W0, ← add_assoc]
            rw [Finset.prod_Ico_succ_top (by omega)]
          rw [e, pow_succ, ← mul_assoc]
          exact mul_le_mul ih hrk (hr_pos _ (by omega)).le (by have := hW0pos N₁; positivity)
      have h1 := hstep (m - N₁)
      rw [show N₁ + (m - N₁) = m by omega] at h1
      have h2 := hsingle N₁ (Finset.mem_range.2 (by omega))
      rw [div_le_iff₀ (by positivity)] at h2
      calc W0 m ≤ W0 N₁ * q ^ (m - N₁) := h1
        _ ≤ C₀ * q ^ N₁ * q ^ (m - N₁) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = C₀ * q ^ m := by rw [mul_assoc, ← pow_add]; congr 2; omega
  exact ⟨C₀, hC₀, q, hq0, hq1, fun ε he m hm => (hW_le ε he m).trans (hW0_geom m)⟩

/-- **Theorem 5.5(i).** If `b < c` (and `d > 0`), then `E_{A₁} T = Θ(ε^{-2})`. -/
theorem case_i (hK : K.Pos) (hd : 0 < K.d) (hbc : K.b < K.c) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ε, 0 < ε → ε ≤ 1 →
      ENNReal.ofReal (c₁ / ε ^ 2) ≤ meanLife K ε ∧ meanLife K ε ≤ ENNReal.ofReal (c₂ / ε ^ 2) := by
  obtain ⟨C₀, hC₀, q, hq0, hq1, hW⟩ := W_geom_bound hK hbc
  have := hK.s; have := hK.sbar; have := hK.d0
  set Cw := C₀ / (1 - q)
  have hCw : 0 < Cw := div_pos hC₀ (by linarith)
  refine ⟨K.s / (K.sbar * K.d0), by positivity,
    1 / K.sbar + (1 + K.s / K.sbar) * Cw / K.d0, by positivity, fun ε he he1 => ?_⟩
  have hp := pos_rates (K := K) hK he
  rw [meanLife_eq hK he (recurrent hK hd he)]
  have hG : 0 ≤ G K ε := by unfold G; positivity
  set Sw := ∑' m, ENNReal.ofReal (if 1 ≤ m then BD.W (lam K) (mu K ε) m else 0)
  -- `1 ≤ Σ W ≤ Cw`
  have hSlo : 1 ≤ Sw := by
    have := ENNReal.le_tsum (f := fun m => ENNReal.ofReal
      (if 1 ≤ m then BD.W (lam K) (mu K ε) m else 0)) 1
    simp only [le_refl, if_true] at this
    have hW1 : BD.W (lam K) (mu K ε) 1 = 1 := by simp [BD.W]
    rw [hW1, ENNReal.ofReal_one] at this; exact this
  have hShi : Sw ≤ ENNReal.ofReal Cw := by
    calc Sw ≤ ∑' m, ENNReal.ofReal (C₀ * q ^ m) := by
          refine ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_
          split_ifs with hm
          · exact hW ε he m hm
          · positivity
      _ = ENNReal.ofReal (∑' m, C₀ * q ^ m) := (ENNReal.ofReal_tsum_of_nonneg
          (fun m => by positivity) ((summable_geometric_of_lt_one hq0.le hq1).mul_left C₀)).symm
      _ = ENNReal.ofReal Cw := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]; rfl
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · -- lower bound: drop the first term and use `G ≥ s/(ε s̄)`, `Σ W ≥ 1`
    calc ENNReal.ofReal (K.s / (K.sbar * K.d0) / ε ^ 2)
        = ENNReal.ofReal (K.s / (ε * K.sbar)) * ENNReal.ofReal (1 / (ε * K.d0)) * 1 := by
          rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ ENNReal.ofReal (G K ε) * ENNReal.ofReal (1 / (ε * K.d0)) * Sw := by
          gcongr
          unfold G; linarith
      _ ≤ _ := le_add_self
  · calc ENNReal.ofReal (1 / (ε * K.sbar)) + ENNReal.ofReal (G K ε) *
          ENNReal.ofReal (1 / (ε * K.d0)) * Sw
        ≤ ENNReal.ofReal (1 / (ε * K.sbar)) + ENNReal.ofReal (G K ε) *
          ENNReal.ofReal (1 / (ε * K.d0)) * ENNReal.ofReal Cw := by gcongr
      _ = ENNReal.ofReal (1 / (ε * K.sbar) + G K ε * (1 / (ε * K.d0)) * Cw) := by
          rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((1 / K.sbar + (1 + K.s / K.sbar) * Cw / K.d0) / ε ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 / (ε * K.sbar) ≤ 1 / K.sbar / ε ^ 2 := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : ε ^ 2 ≤ ε := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left this hK.sbar.le]
          have h2 : G K ε ≤ (1 + K.s / K.sbar) / ε := by
            unfold G; rw [le_div_iff₀ he]
            have : K.s / (ε * K.sbar) * ε = K.s / K.sbar := by field_simp
            nlinarith
          have h3 : G K ε * (1 / (ε * K.d0)) * Cw ≤ (1 + K.s / K.sbar) * Cw / K.d0 / ε ^ 2 := by
            calc G K ε * (1 / (ε * K.d0)) * Cw ≤ (1 + K.s / K.sbar) / ε * (1 / (ε * K.d0)) * Cw := by
                  gcongr
              _ = (1 + K.s / K.sbar) * Cw / K.d0 / ε ^ 2 := by field_simp
          have : (1 / K.sbar + (1 + K.s / K.sbar) * Cw / K.d0) / ε ^ 2 =
              1 / K.sbar / ε ^ 2 + (1 + K.s / K.sbar) * Cw / K.d0 / ε ^ 2 := by ring
          rw [this]; linarith

/-! ### Example 6.3 -/

/-- The network of Example 6.3: `B → A` and `B → B + X` with forward constants `1` and reverse
constants `ε` (`s = s̄ = a₀ = d₀ = 1`, `a = b = c = d = 0`). -/
def K63 : Coef := ⟨1, 1, 1, 1, 0, 0, 0, 0⟩

lemma K63_pos : K63.Pos := ⟨one_pos, one_pos, one_pos, one_pos, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- **Example 6.3.** `E_{A₁} T = 1/ε + (1 + 1/ε)(e^{1/ε} - 1)`. -/
theorem example_6_3 {ε : ℝ} (he : 0 < ε) :
    meanLife K63 ε = ENNReal.ofReal (1 / ε + (1 + 1 / ε) * (Real.exp (1 / ε) - 1)) := by
  have hp := pos_rates K63_pos he
  -- the ratios and `W_m = ε^{-(m-1)}/m!`
  have hW : ∀ m, 1 ≤ m → BD.W (lam K63) (mu K63 ε) m = ε * (1 / ε) ^ m / m.factorial := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [BD.W]; field_simp
    | succ m hm ih =>
      rw [BD.W_succ hp hm, ih]
      simp only [lam, mu, K63, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  -- recurrence: `R_n = 1/(ε(n+1)) ≤ 1/2` eventually
  have hS : Tendsto (BD.S (lam K63) (mu K63 ε)) atTop atTop := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 / ε)
    refine BD.S_tendsto_of hp ((BD.muW_tendsto_zero hp (n₀ := n₀ + 1) (by omega) ?_
      (A := ε) he ?_).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    · intro n hn
      have : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      simp only [lam, mu, K63, zero_mul, mul_zero, add_zero, mul_one]; push_cast
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ he] at hn₀
      nlinarith
    · intro m hm
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [mu, K63, zero_mul, mul_zero, add_zero, mul_one]
      have : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left this he.le
  rw [meanLife_eq K63_pos he hS]
  -- `Σ_{m ≥ 1} W_m = ε (e^{1/ε} - 1)`
  have hsum : HasSum (fun m => if 1 ≤ m then BD.W (lam K63) (mu K63 ε) m else 0)
      (ε * (Real.exp (1 / ε) - 1)) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp ℝ (1 / ε)
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 : HasSum (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    have h3 := (h1.sub h2).mul_left ε
    convert h3 using 1
    funext m
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [if_pos (show 1 ≤ m from h), hW m h, if_neg (by omega)]; ring
  have hnn : ∀ m, 0 ≤ (if 1 ≤ m then BD.W (lam K63) (mu K63 ε) m else 0) := fun m => by
    split_ifs with h
    · exact (BD.W_pos hp m).le
    · exact le_rfl
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  have hG : G K63 ε = 1 + 1 / ε := by simp [G, K63]
  rw [hG]
  have hexp : 0 ≤ Real.exp (1 / ε) - 1 := by
    have := Real.add_one_le_exp (1 / ε); have : 0 < 1 / ε := by positivity
    linarith
  simp only [show K63.d0 = 1 from rfl, show K63.sbar = 1 from rfl, mul_one]
  have h1 : (0 : ℝ) ≤ 1 + 1 / ε := by positivity
  have h2 : (0 : ℝ) ≤ 1 / ε := by positivity
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
    ← ENNReal.ofReal_add h2 (mul_nonneg (mul_nonneg h1 h2) (mul_nonneg he.le hexp))]
  congr 1
  field_simp

end ACR.TwoState
