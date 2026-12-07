import ACRLifetime.TwoState
import ACRLifetime.SumAsymp

/-!
# Theorem 5.5(ii) of arXiv:2612.00935: the critical case `b = c`

With `b = c > 0`, `d > 0` and `ν = a/c - 2`, the ratios split as
`R_n = λ_n/μ_{n+1} = R⁰_n/(1 + u_n)` with `R⁰_n = λ_n/(c n(n+1)) = 1 + ν/(n+1) + O(n^{-2})` and
`u_n = ε d₀/(c n) + ε d (n-1)/c`. Hence, uniformly in small `ε`,
`W_m ≍ m^ν e^{-Θ(ε m²)}` for `m ≤ 1/ε + 1`, and `R_n ≤ q < 1` for `n ≥ 1/ε`. With formula (5.5)
this gives `E_{A₁} T ≍ ε^{-2} F(ε)`, `F(ε) = Σ_{m ≤ 1/ε} m^ν e^{-κ ε m²}`, and the asymptotics of
`F` (file `SumAsymp`) give the three regimes
`Θ(ε^{-2})` (`a < c`), `Θ(ε^{-2} log(1/ε))` (`a = c`), `Θ(ε^{-2-(ν+1)/2})` (`a > c`).
-/

open Finset Filter Topology Real

set_option linter.unusedSectionVars false

namespace ACR.TwoState

/-- Hypotheses of Theorem 5.5(ii). -/
structure HypII (K : Coef) : Prop where
  pos : K.Pos
  hd : 0 < K.d
  hc : 0 < K.c
  hbc : K.b = K.c

variable {K : Coef}

/-- `ν = a/c - 2`. -/
noncomputable def nu (K : Coef) : ℝ := K.a / K.c - 2
/-- `R⁰_n = λ_n/(c n (n+1))`. -/
noncomputable def R0 (K : Coef) (n : ℕ) : ℝ := lam K n / (K.c * n * ((n : ℝ) + 1))
/-- `R⁰_n - 1`. -/
noncomputable def xR (K : Coef) (n : ℕ) : ℝ :=
  nu K / ((n : ℝ) + 1) + K.a0 / (K.c * n * ((n : ℝ) + 1))
/-- `u_n = ε d₀/(c n) + ε d (n-1)/c`. -/
noncomputable def uR (K : Coef) (ε : ℝ) (n : ℕ) : ℝ :=
  ε * K.d0 / (K.c * n) + ε * K.d * ((n : ℝ) - 1) / K.c

lemma R0_eq (h : HypII K) {n : ℕ} (hn : 1 ≤ n) : R0 K n = 1 + xR K n := by
  have hc := h.hc
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) ≠ 0 := by positivity
  unfold R0 xR nu lam; rw [h.hbc]; field_simp; ring

lemma R0_pos (h : HypII K) {n : ℕ} (hn : 1 ≤ n) : 0 < R0 K n := by
  have := (pos_rates h.pos one_pos).lam_pos n hn
  have hc := h.hc
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold R0; positivity

lemma uR_nonneg (h : HypII K) {ε : ℝ} (he : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ uR K ε n := by
  have hc := h.hc; have := h.pos.d0; have := h.hd
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  unfold uR; positivity

lemma ratio_split (h : HypII K) {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    lam K n / mu K ε (n + 1) = R0 K n / (1 + uR K ε n) := by
  have hc := h.hc
  have hmu := (pos_rates h.pos he).mu_pos (n + 1) (by omega)
  have hu := uR_nonneg h he.le hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hmu.ne' (by linarith)]
  unfold R0 uR mu; push_cast
  field_simp; ring

lemma log_W (h : HypII K) {ε : ℝ} (he : 0 < ε) (m : ℕ) :
    Real.log (BD.W (lam K) (mu K ε) m) =
      ∑ n ∈ Ico 1 m, (Real.log (R0 K n) - Real.log (1 + uR K ε n)) := by
  have hp := pos_rates h.pos he
  unfold BD.W
  rw [Real.log_prod _ _ (fun n hn => by
    simp at hn; exact (div_pos (hp.lam_pos n hn.1) (hp.mu_pos (n + 1) (by omega))).ne')]
  refine sum_congr rfl fun n hn => ?_
  simp at hn
  rw [ratio_split h he hn.1, Real.log_div (R0_pos h hn.1).ne'
    (by linarith [uR_nonneg h he.le hn.1])]

/-! ### Step A: `Σ log R⁰_n = ν log m + O(1)` -/

/-- `H_m := Σ_{n=1}^{m-1} 1/(n+1)` satisfies `log(m+1) - 1 ≤ H_m ≤ log m`. -/
lemma Hs_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m : ℝ) + 1) - 1 ≤ ∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) ∧
      ∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) ≤ Real.log m := by
  obtain ⟨h1, h2⟩ := SumAsymp.harm_bounds m
  have e : ∑ i ∈ range m, ((i : ℝ) + 1) ^ (-1 : ℝ) = 1 + ∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    congr 1
    exact sum_congr rfl fun n _ => by rw [Real.rpow_neg_one, one_div]
  rw [e] at h1 h2
  constructor <;> linarith

lemma telescope_inv {a : ℕ} (ha : 1 ≤ a) {b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, 1 / ((n : ℝ) * ((n : ℝ) + 1)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih]
    have : (1 : ℝ) ≤ b := by exact_mod_cast le_trans ha hab
    push_cast
    field_simp; ring

/-- `log(1+x)` is within `2x²` of `x` for `|x| ≤ 1/2`. -/
lemma log_one_add_close {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : -1 / 2 ≤ x := by linarith [neg_abs_le x]
  have hpos : 0 < 1 + x := by linarith
  have up : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
  have low : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e] at this
    have : x - 2 * x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg x]
    linarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]

lemma logR0_sum_bound (h : HypII K) :
    ∃ D, ∀ m, 1 ≤ m → |∑ n ∈ Ico 1 m, Real.log (R0 K n) - nu K * Real.log m| ≤ D := by
  have hc := h.hc; have ha0 := h.pos.a0
  set A := |nu K| + K.a0 / K.c with hA
  have hA0 : 0 ≤ A := by positivity
  have hx : ∀ n, 1 ≤ n → |xR K n| ≤ A / n := by
    intro n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold xR
    refine (abs_add_le _ _).trans ?_
    have e1 : |nu K / ((n : ℝ) + 1)| ≤ |nu K| / n := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    have e2 : |K.a0 / (K.c * n * ((n : ℝ) + 1))| ≤ K.a0 / K.c / n := by
      rw [abs_of_nonneg (by positivity), div_div]
      exact div_le_div_of_nonneg_left ha0.le (by positivity)
        (by have : 0 ≤ K.c * (n : ℝ) := by positivity
            nlinarith)
    rw [hA, add_div]; linarith
  obtain ⟨n1, hn1⟩ := exists_nat_ge (2 * A + 1)
  have hn1' : 1 ≤ n1 := by
    have : (1 : ℝ) ≤ n1 := by linarith
    exact_mod_cast this
  set B := 4 * A ^ 2 + K.a0 / K.c
  set e : ℕ → ℝ := fun n => Real.log (R0 K n) - nu K / ((n : ℝ) + 1)
  have hebd : ∀ n, n1 ≤ n → |e n| ≤ B * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    intro n hn
    have hn0 : 1 ≤ n := le_trans hn1' hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnn : (n1 : ℝ) ≤ n := by exact_mod_cast hn
    have hxn := hx n hn0
    have hhalf : |xR K n| ≤ 1 / 2 := by
      refine hxn.trans ?_
      rw [div_le_iff₀ (by positivity)]; linarith
    have hcl := log_one_add_close hhalf
    have hsq : 2 * xR K n ^ 2 ≤ 4 * A ^ 2 * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
      have : xR K n ^ 2 ≤ (A / n) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxn 2
      have e2 : (A / n) ^ 2 * 2 ≤ 4 * A ^ 2 * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
        have hnn2 : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        have : (A / n) ^ 2 * 2 = 4 * A ^ 2 * (1 / (2 * (n : ℝ) ^ 2)) := by
          field_simp; ring
        rw [this]
        gcongr
      nlinarith
    have hrest : e n = (Real.log (1 + xR K n) - xR K n) +
        K.a0 / K.c * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
      simp only [e]; rw [R0_eq h hn0]; unfold xR
      field_simp; ring
    rw [hrest]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ K.a0 / K.c * (1 / ((n : ℝ) * ((n : ℝ) + 1))))]
    simp only [B]; nlinarith
  set E0 := ∑ n ∈ Ico 1 n1, |e n|
  refine ⟨|nu K| + E0 + B, fun m hm => ?_⟩
  have hsplit : ∑ n ∈ Ico 1 m, Real.log (R0 K n) =
      nu K * ∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) + ∑ n ∈ Ico 1 m, e n := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by simp only [e]; ring
  have hesum : |∑ n ∈ Ico 1 m, e n| ≤ E0 + B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsub : ∑ n ∈ Ico 1 m, |e n| ≤ ∑ n ∈ Ico 1 (max m n1), |e n| :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (le_max_left _ _))
        fun _ _ _ => abs_nonneg _
    refine hsub.trans ?_
    rw [← sum_Ico_consecutive _ hn1' (le_max_right m n1)]
    have htail : ∑ n ∈ Ico n1 (max m n1), |e n| ≤ B := by
      calc ∑ n ∈ Ico n1 (max m n1), |e n|
          ≤ ∑ n ∈ Ico n1 (max m n1), B * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
            sum_le_sum fun n hn => hebd n (mem_Ico.1 hn).1
        _ = B * (1 / (n1 : ℝ) - 1 / ((max m n1 : ℕ) : ℝ)) := by
            rw [← mul_sum, telescope_inv hn1' (le_max_right _ _)]
        _ ≤ B * 1 := by
            have hB : 0 ≤ B := by positivity
            have : (1 : ℝ) / n1 ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast hn1'
            have : 0 ≤ 1 / ((max m n1 : ℕ) : ℝ) := by positivity
            nlinarith
        _ = B := mul_one B
    linarith
  obtain ⟨hH1, hH2⟩ := Hs_bounds hm
  have hlog : Real.log m ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hm) (by linarith)
  have hH : |∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) - Real.log m| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [hsplit]
  have e3 : nu K * ∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) + ∑ n ∈ Ico 1 m, e n - nu K * Real.log m =
      nu K * (∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) - Real.log m) + ∑ n ∈ Ico 1 m, e n := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have : |nu K| * |∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) - Real.log m| ≤ |nu K| :=
    mul_le_of_le_one_right (abs_nonneg _) hH
  linarith

/-! ### Step B: `Σ log(1 + u_n) = Θ(ε m²) + O(1)` for `m ≤ 1/ε + 1` -/

lemma sum_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Ico 1 m, ((n : ℝ) - 1) = ((m : ℝ) - 1) * ((m : ℝ) - 2) / 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ico_succ_top hm, ih]; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma U_bounds (h : HypII K) {ε : ℝ} (he : 0 < ε) (he4 : ε ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m)
    (hmN : m ≤ ⌊1 / ε⌋₊ + 1) :
    (K.d / (2 * K.c) * ε * (m : ℝ) ^ 2 - 3 * K.d / K.c) / (1 + (K.d0 + K.d) / K.c) ≤
      ∑ n ∈ Ico 1 m, Real.log (1 + uR K ε n) ∧
    ∑ n ∈ Ico 1 m, Real.log (1 + uR K ε n) ≤
      K.d / (2 * K.c) * ε * (m : ℝ) ^ 2 + 2 * K.d0 / K.c := by
  have hc := h.hc; have hd := h.hd; have hd0 := h.pos.d0
  set Ku := (K.d0 + K.d) / K.c
  have hKu : 0 ≤ Ku := by positivity
  have hN : (⌊1 / ε⌋₊ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (m : ℝ) ≤ 1 / ε + 1 := by
    have : (m : ℝ) ≤ (⌊1 / ε⌋₊ : ℝ) + 1 := by exact_mod_cast hmN
    linarith
  have hεm : ε * (m - 1) ≤ 1 := by
    have : (m : ℝ) - 1 ≤ 1 / ε := by linarith
    calc ε * (m - 1) ≤ ε * (1 / ε) := by gcongr
      _ = 1 := by field_simp
  -- each `u_n ∈ [0, Ku]` for `1 ≤ n < m`
  have hu_le : ∀ n ∈ Ico 1 m, uR K ε n ≤ Ku := by
    intro n hn
    obtain ⟨hn1, hnm⟩ := mem_Ico.1 hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h2 : (n : ℝ) ≤ m - 1 := by
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      linarith
    have hεn : ε * n ≤ 1 := by nlinarith
    unfold uR
    have t1 : ε * K.d0 / (K.c * n) ≤ K.d0 / K.c := by
      rw [div_le_div_iff₀ (by positivity) hc]; nlinarith [mul_pos hd0 hc]
    have t2 : ε * K.d * ((n : ℝ) - 1) / K.c ≤ K.d / K.c := by
      apply div_le_div_of_nonneg_right _ hc.le
      nlinarith
    simp only [Ku, add_div]; linarith
  -- the sum of `u_n`
  have hsum_lo : K.d / K.c * ε * (((m : ℝ) - 1) * ((m : ℝ) - 2) / 2) ≤
      ∑ n ∈ Ico 1 m, uR K ε n := by
    rw [← sum_sub_one hm, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Ico.1 hn).1
    unfold uR
    have : 0 ≤ ε * K.d0 / (K.c * n) := by positivity
    have e : K.d / K.c * ε * ((n : ℝ) - 1) = ε * K.d * ((n : ℝ) - 1) / K.c := by ring
    linarith
  have hsum_hi : ∑ n ∈ Ico 1 m, uR K ε n ≤
      2 * K.d0 / K.c + K.d / K.c * ε * (((m : ℝ) - 1) * ((m : ℝ) - 2) / 2) := by
    obtain ⟨-, hH⟩ := Hs_bounds hm
    have hlogm : Real.log m ≤ (m : ℝ) - 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith); linarith
    have hfirst : ∑ n ∈ Ico 1 m, ε * K.d0 / (K.c * n) ≤ 2 * K.d0 / K.c := by
      calc ∑ n ∈ Ico 1 m, ε * K.d0 / (K.c * n)
          ≤ ∑ n ∈ Ico 1 m, 2 * ε * K.d0 / K.c * (1 / ((n : ℝ) + 1)) := by
            refine sum_le_sum fun n hn => ?_
            have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Ico.1 hn).1
            rw [div_le_iff₀ (by positivity)]
            have : 2 * ε * K.d0 / K.c * (1 / ((n : ℝ) + 1)) * (K.c * n) =
                ε * K.d0 * (2 * n / ((n : ℝ) + 1)) := by field_simp
            rw [this]
            have : 1 ≤ 2 * (n : ℝ) / ((n : ℝ) + 1) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have : 0 ≤ ε * K.d0 := by positivity
            nlinarith
        _ = 2 * ε * K.d0 / K.c * ∑ n ∈ Ico 1 m, 1 / ((n : ℝ) + 1) := by rw [mul_sum]
        _ ≤ 2 * ε * K.d0 / K.c * ((m : ℝ) - 1) := by
            gcongr; linarith
        _ = 2 * K.d0 / K.c * (ε * ((m : ℝ) - 1)) := by ring
        _ ≤ 2 * K.d0 / K.c * 1 := by gcongr
        _ = 2 * K.d0 / K.c := mul_one _
    have hsecond : ∑ n ∈ Ico 1 m, ε * K.d * ((n : ℝ) - 1) / K.c =
        K.d / K.c * ε * (((m : ℝ) - 1) * ((m : ℝ) - 2) / 2) := by
      rw [← sum_sub_one hm, mul_sum]
      exact sum_congr rfl fun n _ => by ring
    unfold uR
    rw [sum_add_distrib, hsecond]; linarith
  have hquad_hi : ((m : ℝ) - 1) * ((m : ℝ) - 2) / 2 ≤ (m : ℝ) ^ 2 / 2 := by nlinarith
  have hquad_lo : (m : ℝ) ^ 2 / 2 - 3 / 2 * m ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) / 2 := by nlinarith
  have hεm2 : ε * m ≤ 2 := by nlinarith
  constructor
  · -- lower bound: `log(1+u) ≥ u/(1+Ku)`
    have hlog_lo : ∑ n ∈ Ico 1 m, uR K ε n / (1 + Ku) ≤ ∑ n ∈ Ico 1 m, Real.log (1 + uR K ε n) := by
      refine sum_le_sum fun n hn => ?_
      have hu0 := uR_nonneg h he.le (mem_Ico.1 hn).1
      have hu1 := hu_le n hn
      have hp : 0 < 1 + uR K ε n := by linarith
      have := Real.one_sub_inv_le_log_of_pos hp
      have e : 1 - (1 + uR K ε n)⁻¹ = uR K ε n / (1 + uR K ε n) := by field_simp; ring
      rw [e] at this
      refine le_trans ?_ this
      exact div_le_div_of_nonneg_left hu0 hp (by linarith)
    rw [← sum_div] at hlog_lo
    refine le_trans ?_ hlog_lo
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : K.d / (2 * K.c) * ε * (m : ℝ) ^ 2 - 3 * K.d / K.c =
        K.d / K.c * ε * ((m : ℝ) ^ 2 / 2 - 3 / 2 * m) + 3 / 2 * K.d / K.c * (ε * m - 2) := by
      field_simp; ring
    rw [this]
    have h1 : K.d / K.c * ε * ((m : ℝ) ^ 2 / 2 - 3 / 2 * m) ≤
        K.d / K.c * ε * (((m : ℝ) - 1) * ((m : ℝ) - 2) / 2) := by gcongr
    have h2 : 3 / 2 * K.d / K.c * (ε * m - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · -- upper bound: `log(1+u) ≤ u`
    have hlog_hi : ∑ n ∈ Ico 1 m, Real.log (1 + uR K ε n) ≤ ∑ n ∈ Ico 1 m, uR K ε n :=
      sum_le_sum fun n hn => by
        have hu0 := uR_nonneg h he.le (mem_Ico.1 hn).1
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + uR K ε n by linarith)]
    have : K.d / K.c * ε * (((m : ℝ) - 1) * ((m : ℝ) - 2) / 2) ≤
        K.d / (2 * K.c) * ε * (m : ℝ) ^ 2 := by
      have e : K.d / (2 * K.c) * ε * (m : ℝ) ^ 2 = K.d / K.c * ε * ((m : ℝ) ^ 2 / 2) := by
        field_simp
      rw [e]; gcongr
    linarith

/-! ### Step C: geometric tail beyond `1/ε` -/

lemma tail_ratio (h : HypII K) :
    ∃ ε0 > 0, ε0 ≤ 1 / 4 ∧ ∃ q, 0 < q ∧ q < 1 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
      ∀ n, ⌊1 / ε⌋₊ ≤ n → lam K n / mu K ε (n + 1) ≤ q := by
  have hc := h.hc; have hd := h.hd; have ha0 := h.pos.a0
  set A := |nu K| + K.a0 / K.c
  have hA0 : 0 ≤ A := by positivity
  set us := K.d / (2 * K.c)
  have hus : 0 < us := by positivity
  set q := (1 + us / 2) / (1 + us)
  refine ⟨min (1 / 4) (1 / (2 * A / us + 2)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    q, by positivity, by rw [div_lt_one (by linarith)]; linarith, fun ε he hε n hn => ?_⟩
  have hε4 : ε ≤ 1 / 4 := le_trans hε (min_le_left _ _)
  have hεA : ε ≤ 1 / (2 * A / us + 2) := le_trans hε (min_le_right _ _)
  have hinv : 2 * A / us + 2 ≤ 1 / ε := by
    rw [le_div_iff₀ he]; rw [le_div_iff₀ (by positivity)] at hεA; linarith
  have hNlt : 1 / ε < (⌊1 / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnN : (⌊1 / ε⌋₊ : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ he]; linarith
    have : (1 : ℝ) < n := by linarith
    exact_mod_cast this.le
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [ratio_split h he hn1, R0_eq h hn1]
  -- `x_n ≤ A/n ≤ us/2`
  have hx : xR K n ≤ us / 2 := by
    have hxa : xR K n ≤ A / n := by
      have := le_abs_self (xR K n)
      refine this.trans ?_
      unfold xR
      refine (abs_add_le _ _).trans ?_
      have e1 : |nu K / ((n : ℝ) + 1)| ≤ |nu K| / n := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
      have e2 : |K.a0 / (K.c * n * ((n : ℝ) + 1))| ≤ K.a0 / K.c / n := by
        rw [abs_of_nonneg (by positivity), div_div]
        exact div_le_div_of_nonneg_left ha0.le (by positivity)
          (by have : 0 ≤ K.c * (n : ℝ) := by positivity
              nlinarith)
      rw [add_div]; linarith
    refine hxa.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 2 * A / us ≤ n := by linarith
    rw [div_le_iff₀ hus] at this; linarith
  -- `u_n ≥ us`
  have hu : us ≤ uR K ε n := by
    unfold uR
    have h1 : 0 ≤ ε * K.d0 / (K.c * n) := by have := h.pos.d0; positivity
    have h2 : 1 / 2 ≤ ε * ((n : ℝ) - 1) := by
      have : 1 - 2 * ε ≤ ε * ((n : ℝ) - 1) := by
        have : 1 < ε * ((⌊1 / ε⌋₊ : ℝ) + 1) := by
          rw [div_lt_iff₀ he] at hNlt; linarith
        nlinarith
      linarith
    have : us ≤ ε * K.d * ((n : ℝ) - 1) / K.c := by
      simp only [us]; rw [div_le_div_iff₀ (by positivity) hc]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * K.d * K.c by positivity)
      nlinarith
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Assembly -/

/-- `ΣW` as an extended real. -/
noncomputable def Sw (K : Coef) (ε : ℝ) : ENNReal :=
  ∑' m, ENNReal.ofReal (if 1 ≤ m then BD.W (lam K) (mu K ε) m else 0)

/-- Two-sided pointwise bound on `W_m` for `1 ≤ m ≤ ⌊1/ε⌋ + 1`. -/
lemma W_pointwise (h : HypII K) :
    ∃ cW > 0, ∃ CW > 0, ∃ κ1 > 0, ∃ κ2 > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 → ∀ m, 1 ≤ m →
      m ≤ ⌊1 / ε⌋₊ + 1 →
      cW * ((m : ℝ) ^ nu K * exp (-(κ1 * ε * (m : ℝ) ^ 2))) ≤ BD.W (lam K) (mu K ε) m ∧
      BD.W (lam K) (mu K ε) m ≤ CW * ((m : ℝ) ^ nu K * exp (-(κ2 * ε * (m : ℝ) ^ 2))) := by
  obtain ⟨D, hD⟩ := logR0_sum_bound h
  have hc := h.hc; have hd := h.hd; have hd0 := h.pos.d0
  set Ku := (K.d0 + K.d) / K.c
  have hKu : 0 ≤ Ku := by positivity
  refine ⟨exp (-(D + 2 * K.d0 / K.c)), exp_pos _, exp (D + 3 * K.d / K.c / (1 + Ku)), exp_pos _,
    K.d / (2 * K.c), by positivity, K.d / (2 * K.c) / (1 + Ku), by positivity,
    fun ε he he4 m hm hmN => ?_⟩
  have hp := pos_rates h.pos he
  have hW := BD.W_pos hp m
  obtain ⟨hU1, hU2⟩ := U_bounds h he he4 hm hmN
  have hDm := hD m hm
  rw [abs_le] at hDm
  have hlogW := log_W h he m
  rw [sum_sub_distrib] at hlogW
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hrp : (m : ℝ) ^ nu K = exp (Real.log m * nu K) := Real.rpow_def_of_pos hm0 _
  have eU : (K.d / (2 * K.c) * ε * (m : ℝ) ^ 2 - 3 * K.d / K.c) / (1 + Ku) =
      K.d / (2 * K.c) / (1 + Ku) * ε * (m : ℝ) ^ 2 - 3 * K.d / K.c / (1 + Ku) := by
    rw [sub_div]; ring
  rw [eU] at hU1
  rw [hrp]
  constructor
  · rw [← exp_add, ← exp_add, ← exp_log hW, exp_le_exp, hlogW]
    linarith
  · rw [← exp_add, ← exp_add, ← exp_log hW, exp_le_exp, hlogW]
    linarith

lemma Sw_bounds (h : HypII K) :
    ∃ cW > 0, ∃ CW > 0, ∃ κ1 > 0, ∃ κ2 > 0, ∃ ε0 > 0, ε0 ≤ 1 / 4 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
      ENNReal.ofReal (cW * SumAsymp.F (nu K) κ1 ε) ≤ Sw K ε ∧
      Sw K ε ≤ ENNReal.ofReal (CW * SumAsymp.F (nu K) κ2 ε) := by
  obtain ⟨cW, hcW, CW, hCW, κ1, hκ1, κ2, hκ2, hpt⟩ := W_pointwise h
  obtain ⟨ε0, hε0, hε04, q, hq0, hq1, hq⟩ := tail_ratio h
  refine ⟨cW, hcW, (1 + 1 / (1 - q)) * CW, by
    have : 0 < 1 - q := by linarith
    positivity, κ1, hκ1, κ2, hκ2, ε0, hε0, hε04, fun ε he hε => ?_⟩
  have he4 : ε ≤ 1 / 4 := le_trans hε hε04
  have hp := pos_rates h.pos he
  set N := ⌊1 / ε⌋₊
  set W := BD.W (lam K) (mu K ε)
  have hWpos : ∀ m, 0 < W m := BD.W_pos hp
  -- the head sum `Σ_{m=1}^{N} W_m`
  set Sh := ∑ i ∈ range N, W (i + 1)
  have hSh_lo : cW * SumAsymp.F (nu K) κ1 ε ≤ Sh := by
    unfold SumAsymp.F; rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have := (hpt ε he he4 (i + 1) (by omega) (by omega)).1
    push_cast at this; exact this
  have hSh_hi : Sh ≤ CW * SumAsymp.F (nu K) κ2 ε := by
    unfold SumAsymp.F; rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have := (hpt ε he he4 (i + 1) (by omega) (by omega)).2
    push_cast at this; exact this
  have hrange : ∀ L, ∑ m ∈ range L, (if 1 ≤ m then W m else 0) = ∑ m ∈ Ico 1 L, W m := by
    intro L
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hL]
    simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add]
    exact sum_congr rfl fun m hm => by rw [if_pos (mem_Ico.1 hm).1]
  have hIco_N1 : ∑ m ∈ Ico 1 (N + 1), W m = Sh := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => by rw [add_comm]
  have hN1 : 1 ≤ N := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ he]; linarith
    exact Nat.le_floor (by push_cast; linarith)
  constructor
  · -- lower bound
    have := ENNReal.sum_le_tsum (f := fun m => ENNReal.ofReal (if 1 ≤ m then W m else 0))
      (range (N + 1))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => ite_nonneg (hWpos m).le le_rfl),
      hrange, hIco_N1] at this
    exact le_trans (ENNReal.ofReal_le_ofReal hSh_lo) this
  · -- upper bound via partial sums
    refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => ite_nonneg (hWpos m).le le_rfl),
      hrange]
    apply ENNReal.ofReal_le_ofReal
    -- `W_{N+k} ≤ W_N q^k`
    have hgeo : ∀ k, W (N + k) ≤ W N * q ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc]
        show BD.W (lam K) (mu K ε) (N + k + 1) ≤ BD.W (lam K) (mu K ε) N * q ^ (k + 1)
        rw [BD.W_succ hp (by omega), pow_succ, ← mul_assoc]
        exact mul_le_mul ih (hq ε he hε _ (by omega))
          (div_pos (hp.lam_pos _ (by omega)) (hp.mu_pos _ (by omega))).le
          (by have := hWpos N; positivity)
    have hsub : ∑ m ∈ Ico 1 L, W m ≤ ∑ m ∈ Ico 1 (max L N), W m :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (le_max_left _ _))
        fun m _ _ => (hWpos m).le
    rw [← sum_Ico_consecutive _ hN1 (le_max_right L N)] at hsub
    have htail : ∑ m ∈ Ico N (max L N), W m ≤ W N / (1 - q) := by
      rw [sum_Ico_eq_sum_range]
      calc ∑ k ∈ range (max L N - N), W (N + k) ≤ ∑ k ∈ range (max L N - N), W N * q ^ k :=
            sum_le_sum fun k _ => hgeo k
        _ = W N * ∑ k ∈ range (max L N - N), q ^ k := by rw [mul_sum]
        _ ≤ W N * (1 / (1 - q)) := by
            gcongr
            · exact (hWpos N).le
            · have := geom_sum_Ico_le_of_lt_one (x := q) (m := 0) (n := max L N - N) hq0.le hq1
              simp only [pow_zero, ← range_eq_Ico] at this; exact this
        _ = W N / (1 - q) := by ring
    have hWN : W N ≤ Sh := by
      rw [← hIco_N1]
      exact single_le_sum (f := W) (fun m _ => (hWpos m).le) (by simp; omega)
    have hhead : ∑ m ∈ Ico 1 N, W m ≤ Sh := by
      rw [← hIco_N1]
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
        fun m _ _ => (hWpos m).le
    have hq' : 0 < 1 - q := by linarith
    have : W N / (1 - q) ≤ Sh / (1 - q) := div_le_div_of_nonneg_right hWN hq'.le
    calc ∑ m ∈ Ico 1 L, W m ≤ Sh + Sh / (1 - q) := by linarith
      _ = (1 + 1 / (1 - q)) * Sh := by ring
      _ ≤ (1 + 1 / (1 - q)) * (CW * SumAsymp.F (nu K) κ2 ε) := by gcongr
      _ = _ := by ring

/-- **Theorem 5.5(ii), general form.** `E_{A₁} T ≍ ε^{-2} F(ε)` with
`F(ε) = Σ_{m ≤ 1/ε} m^ν e^{-κ ε m²}`. -/
theorem case_ii_general (h : HypII K) :
    ∃ c > 0, ∃ C > 0, ∃ κ1 > 0, ∃ κ2 > 0, ∃ ε0 > 0, ε0 ≤ 1 / 4 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
      ENNReal.ofReal (c * SumAsymp.F (nu K) κ1 ε / ε ^ 2) ≤ meanLife K ε ∧
      meanLife K ε ≤ ENNReal.ofReal (C * SumAsymp.F (nu K) κ2 ε / ε ^ 2) := by
  obtain ⟨cW, hcW, CW, hCW, κ1, hκ1, κ2, hκ2, ε0, hε0, hε04, hS⟩ := Sw_bounds h
  have hs := h.pos.s; have hsb := h.pos.sbar; have hd0 := h.pos.d0
  refine ⟨K.s / (K.sbar * K.d0) * cW, by positivity,
    1 / K.sbar * exp κ2 + (1 + K.s / K.sbar) / K.d0 * CW, by positivity,
    κ1, hκ1, κ2, hκ2, ε0, hε0, hε04, fun ε he hε => ?_⟩
  have he4 : ε ≤ 1 / 4 := le_trans hε hε04
  have he1 : ε ≤ 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hS ε he hε
  rw [meanLife_eq h.pos he (recurrent h.pos h.hd he)]
  have hG : 0 ≤ G K ε := by unfold G; positivity
  have hF2 : 0 ≤ SumAsymp.F (nu K) κ2 ε := by unfold SumAsymp.F; positivity
  have hF1 : 0 ≤ SumAsymp.F (nu K) κ1 ε := by unfold SumAsymp.F; positivity
  -- `F ≥ e^{-κ₂}` (first term)
  have hFge : exp (-κ2) ≤ SumAsymp.F (nu K) κ2 ε := by
    have := SumAsymp.F_lower (ν := nu K) hκ2.le he he4
    obtain ⟨hM1, -⟩ := SumAsymp.M0_facts he he4
    have h1 : 1 ≤ ∑ i ∈ range ⌊1 / √ε⌋₊, ((i : ℝ) + 1) ^ nu K := by
      have := single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) ^ nu K) (fun i _ => by positivity)
        (mem_range.2 (show 0 < ⌊1 / √ε⌋₊ by omega))
      simpa using this
    have := exp_pos (-κ2)
    nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · calc ENNReal.ofReal (K.s / (K.sbar * K.d0) * cW * SumAsymp.F (nu K) κ1 ε / ε ^ 2)
        = ENNReal.ofReal (K.s / (ε * K.sbar)) * ENNReal.ofReal (1 / (ε * K.d0)) *
            ENNReal.ofReal (cW * SumAsymp.F (nu K) κ1 ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ ≤ ENNReal.ofReal (G K ε) * ENNReal.ofReal (1 / (ε * K.d0)) * Sw K ε := by
          gcongr
          unfold G; linarith
      _ ≤ _ := by unfold Sw; exact le_add_self
  · calc ENNReal.ofReal (1 / (ε * K.sbar)) + ENNReal.ofReal (G K ε) *
          ENNReal.ofReal (1 / (ε * K.d0)) * Sw K ε
        ≤ ENNReal.ofReal (1 / (ε * K.sbar)) + ENNReal.ofReal (G K ε) *
          ENNReal.ofReal (1 / (ε * K.d0)) * ENNReal.ofReal (CW * SumAsymp.F (nu K) κ2 ε) := by
          unfold Sw at hhi ⊢; gcongr
      _ = ENNReal.ofReal (1 / (ε * K.sbar) + G K ε * (1 / (ε * K.d0)) *
            (CW * SumAsymp.F (nu K) κ2 ε)) := by
          rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 / (ε * K.sbar) ≤ 1 / K.sbar * exp κ2 * SumAsymp.F (nu K) κ2 ε / ε ^ 2 := by
            have hk : 1 ≤ exp κ2 * SumAsymp.F (nu K) κ2 ε := by
              have : exp κ2 * exp (-κ2) = 1 := by rw [← exp_add]; simp
              nlinarith [exp_pos κ2]
            rw [div_le_div_iff₀ (by positivity) hε2]
            have : ε ^ 2 ≤ ε := by nlinarith
            have hsb' : 0 < K.sbar := hsb
            calc 1 * ε ^ 2 ≤ 1 * ε := by linarith
              _ ≤ (exp κ2 * SumAsymp.F (nu K) κ2 ε) * ε := by nlinarith
              _ = 1 / K.sbar * exp κ2 * SumAsymp.F (nu K) κ2 ε * (ε * K.sbar) := by
                  field_simp
          have h2 : G K ε ≤ (1 + K.s / K.sbar) / ε := by
            unfold G; rw [le_div_iff₀ he]
            have : K.s / (ε * K.sbar) * ε = K.s / K.sbar := by field_simp
            nlinarith
          have h3 : G K ε * (1 / (ε * K.d0)) * (CW * SumAsymp.F (nu K) κ2 ε) ≤
              (1 + K.s / K.sbar) / K.d0 * CW * SumAsymp.F (nu K) κ2 ε / ε ^ 2 := by
            calc G K ε * (1 / (ε * K.d0)) * (CW * SumAsymp.F (nu K) κ2 ε)
                ≤ (1 + K.s / K.sbar) / ε * (1 / (ε * K.d0)) * (CW * SumAsymp.F (nu K) κ2 ε) := by
                  gcongr
              _ = _ := by field_simp
          have e : (1 / K.sbar * exp κ2 + (1 + K.s / K.sbar) / K.d0 * CW) *
              SumAsymp.F (nu K) κ2 ε / ε ^ 2 =
              1 / K.sbar * exp κ2 * SumAsymp.F (nu K) κ2 ε / ε ^ 2 +
                (1 + K.s / K.sbar) / K.d0 * CW * SumAsymp.F (nu K) κ2 ε / ε ^ 2 := by ring
          rw [e]; linarith

/-- **Theorem 5.5(ii), `b = c`, `a < c`:** `E_{A₁} T = Θ(ε^{-2})`. -/
theorem case_ii_sub (h : HypII K) (hac : K.a < K.c) :
    ∃ c > 0, ∃ C > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
      ENNReal.ofReal (c / ε ^ 2) ≤ meanLife K ε ∧ meanLife K ε ≤ ENNReal.ofReal (C / ε ^ 2) := by
  obtain ⟨c, hc, C, hC, κ1, hκ1, κ2, hκ2, ε0, hε0, hε04, hb⟩ := case_ii_general h
  have hν : nu K < -1 := by
    unfold nu; have : K.a / K.c < 1 := (div_lt_one h.hc).2 hac; linarith
  obtain ⟨Z1, hZ1⟩ := SumAsymp.regime_sub hν hκ1.le
  obtain ⟨Z2, hZ2⟩ := SumAsymp.regime_sub hν hκ2.le
  have hZ2pos : 0 < Z2 := by
    have := (hZ2 (1 / 4) (by norm_num) le_rfl); have := exp_pos (-κ2); linarith
  refine ⟨c * exp (-κ1), by positivity, C * Z2, by positivity, ε0, hε0, fun ε he hε => ?_⟩
  have he4 : ε ≤ 1 / 4 := le_trans hε hε04
  obtain ⟨l1, -⟩ := hZ1 ε he he4
  obtain ⟨-, u2⟩ := hZ2 ε he he4
  obtain ⟨b1, b2⟩ := hb ε he hε
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) b1
    rw [mul_div_assoc, mul_div_assoc]; gcongr
  · refine b2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_div_assoc, mul_div_assoc]; gcongr

/-- **Theorem 5.5(ii), `b = c`, `a = c`:** `E_{A₁} T = Θ(ε^{-2} log(1/ε))`. -/
theorem case_ii_crit (h : HypII K) (hac : K.a = K.c) :
    ∃ c > 0, ∃ C > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
      ENNReal.ofReal (c * Real.log (1 / ε) / ε ^ 2) ≤ meanLife K ε ∧
      meanLife K ε ≤ ENNReal.ofReal (C * Real.log (1 / ε) / ε ^ 2) := by
  obtain ⟨c, hc, C, hC, κ1, hκ1, κ2, hκ2, ε0, hε0, hε04, hb⟩ := case_ii_general h
  have hν : nu K = -1 := by unfold nu; rw [hac, div_self h.hc.ne']; norm_num
  have hl4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  set C' := C * (1 / Real.log 4 + 1 / 2 + 2 / κ2 / Real.log 4)
  refine ⟨c * (exp (-κ1) / 2), by positivity, C', by positivity, ε0, hε0, fun ε he hε => ?_⟩
  have he4 : ε ≤ 1 / 4 := le_trans hε hε04
  have hlog : Real.log 4 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ he]; linarith)
  have hlogpos : 0 < Real.log (1 / ε) := by linarith
  obtain ⟨l1, -⟩ := SumAsymp.regime_crit hκ1 he he4
  obtain ⟨-, u2⟩ := SumAsymp.regime_crit hκ2 he he4
  obtain ⟨b1, b2⟩ := hb ε he hε
  rw [hν] at b1 b2
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) b1
    rw [div_le_div_iff_of_pos_right hε2, mul_assoc]; gcongr
  · refine b2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff_of_pos_right hε2, mul_assoc]
    gcongr
    -- `1 + L/2 + 2/κ ≤ (1/log 4 + 1/2 + 2/(κ log 4)) L` for `L ≥ log 4`
    have hL : 1 ≤ Real.log (1 / ε) / Real.log 4 := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have e : (1 / Real.log 4 + 1 / 2 + 2 / κ2 / Real.log 4) * Real.log (1 / ε) =
        Real.log (1 / ε) / Real.log 4 + Real.log (1 / ε) / 2 +
          2 / κ2 * (Real.log (1 / ε) / Real.log 4) := by ring
    rw [e]
    have : 2 / κ2 ≤ 2 / κ2 * (Real.log (1 / ε) / Real.log 4) := by
      have : 0 ≤ 2 / κ2 := by positivity
      nlinarith
    linarith

/-- **Theorem 5.5(ii), `b = c`, `a > c`:** with `ν = a/c - 2 > -1`,
`E_{A₁} T = Θ(ε^{-2} ε^{-(ν+1)/2})`. -/
theorem case_ii_super (h : HypII K) (hac : K.c < K.a) :
    ∃ c > 0, ∃ C > 0, ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 →
      ENNReal.ofReal (c * ε ^ (-(nu K + 1) / 2) / ε ^ 2) ≤ meanLife K ε ∧
      meanLife K ε ≤ ENNReal.ofReal (C * ε ^ (-(nu K + 1) / 2) / ε ^ 2) := by
  obtain ⟨c, hc, C, hC, κ1, hκ1, κ2, hκ2, ε0, hε0, hε04, hb⟩ := case_ii_general h
  have hν : -1 < nu K := by
    unfold nu; have : 1 < K.a / K.c := (one_lt_div h.hc).2 hac; linarith
  obtain ⟨c1, hc1, C1, hC1, hr1⟩ := SumAsymp.regime_super hν hκ1
  obtain ⟨c2, hc2, C2, hC2, hr2⟩ := SumAsymp.regime_super hν hκ2
  refine ⟨c * c1, by positivity, C * C2, by positivity, ε0, hε0, fun ε he hε => ?_⟩
  have he4 : ε ≤ 1 / 4 := le_trans hε hε04
  have hconv : √ε ^ (-(nu K + 1)) = ε ^ (-(nu K + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul he.le]; ring_nf
  obtain ⟨l1, -⟩ := hr1 ε he he4
  obtain ⟨-, u2⟩ := hr2 ε he he4
  rw [hconv] at l1 u2
  obtain ⟨b1, b2⟩ := hb ε he hε
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) b1
    rw [div_le_div_iff_of_pos_right hε2, mul_assoc]; gcongr
  · refine b2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff_of_pos_right hε2, mul_assoc]; gcongr

end ACR.TwoState
