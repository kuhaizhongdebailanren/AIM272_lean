import Mathlib

/-!
# Asymptotics of `Σ_{m ≤ 1/ε} m^ν e^{-κ ε m²}` (used in Theorem 5.5(ii) of arXiv:2612.00935)

With `N = ⌊1/ε⌋` and `s = √ε`,
`F(ε) = Σ_{m=1}^{N} m^ν e^{-κ ε m²}` is `Θ(1)` if `ν < -1`, `Θ(log(1/ε))` if `ν = -1`, and
`Θ(s^{-(ν+1)}) = Θ(ε^{-(ν+1)/2})` if `ν > -1`, with constants independent of `ε ∈ (0, 1/4]`.
The sum is written over `i ∈ range N` with `m = i + 1`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace ACR.SumAsymp

/-- `F(ε) = Σ_{m=1}^{⌊1/ε⌋} m^ν e^{-κ ε m²}`. -/
noncomputable def F (ν κ ε : ℝ) : ℝ :=
  ∑ i ∈ range ⌊1 / ε⌋₊, ((i : ℝ) + 1) ^ ν * exp (-(κ * ε * ((i : ℝ) + 1) ^ 2))

/-- `e^{-y} ≤ k!/y^k`. -/
lemma exp_neg_le {y : ℝ} (hy : 0 < y) (k : ℕ) : exp (-y) ≤ k.factorial / y ^ k := by
  have h := Real.pow_div_factorial_le_exp y hy.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
  exact h

/-- Tail of a convergent `p`-series: `Σ_{m=M+1}^{N} m^{-p} ≤ M^{1-p}/(p-1)`. -/
lemma tail_rpow {p : ℝ} (hp : 1 < p) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ i ∈ Ico M N, ((i : ℝ) + 1) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (p - 1) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc (M : ℝ) (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hM0 hx.1) hxy (by linarith)
  have h := hanti.sum_le_integral_Ico hMN
  simp only [Nat.cast_add, Nat.cast_one] at h
  have hint : ∫ x in (M : ℝ)..(N : ℝ), x ^ (-p) =
      ((N : ℝ) ^ (-p + 1) - (M : ℝ) ^ (-p + 1)) / (-p + 1) := by
    apply integral_rpow
    right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le (by exact_mod_cast hMN)]
    exact fun h0 => absurd h0.1 (not_le.2 hM0)
  rw [hint, show -p + 1 = 1 - p by ring] at h
  have hN : 0 ≤ (N : ℝ) ^ (1 - p) := by positivity
  have e : ((N : ℝ) ^ (1 - p) - (M : ℝ) ^ (1 - p)) / (1 - p) =
      ((M : ℝ) ^ (1 - p) - (N : ℝ) ^ (1 - p)) / (p - 1) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [e] at h
  refine h.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- `Σ_{m=1}^{M} m^ν ≤ (1 + 1/(ν+1)) M^{ν+1}` for `ν > -1`. -/
lemma sum_rpow_upper {ν : ℝ} (hν : -1 < ν) {M : ℕ} (hM : 1 ≤ M) :
    ∑ i ∈ range M, ((i : ℝ) + 1) ^ ν ≤ (1 + 1 / (ν + 1)) * (M : ℝ) ^ (ν + 1) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : 1 ≤ (M : ℝ) ^ (ν + 1) := Real.one_le_rpow hM1 (by linarith)
  have hν1 : 0 < ν + 1 := by linarith
  have hpos : 0 ≤ 1 / (ν + 1) * (M : ℝ) ^ (ν + 1) := by positivity
  rcases le_or_lt 0 ν with h0 | h0
  · have hle : ∑ i ∈ range M, ((i : ℝ) + 1) ^ ν ≤ ∑ _i ∈ range M, (M : ℝ) ^ ν :=
      sum_le_sum fun i hi => by
        simp at hi
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) h0
    rw [sum_const, card_range, nsmul_eq_mul] at hle
    have e : (M : ℝ) * (M : ℝ) ^ ν = (M : ℝ) ^ (ν + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
    nlinarith
  · have hanti : AntitoneOn (fun x : ℝ => x ^ ν) (Set.Icc ((1 : ℕ) : ℝ) (M : ℝ)) := by
      intro x hx y hy hxy
      simp only [Nat.cast_one, Set.mem_Icc] at hx
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy h0.le
    have h := hanti.sum_le_integral_Ico hM
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [integral_rpow (Or.inl hν), Real.one_rpow] at h
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have : ((M : ℝ) ^ (ν + 1) - 1) / (ν + 1) ≤ 1 / (ν + 1) * (M : ℝ) ^ (ν + 1) := by
      rw [div_le_iff₀ hν1]; field_simp; linarith
    linarith

/-- `Σ_{m=1}^{M} m^ν ≥ min(1, 1/(ν+1)) M^{ν+1}` for `ν > -1`. -/
lemma sum_rpow_lower {ν : ℝ} (hν : -1 < ν) {M : ℕ} (hM : 1 ≤ M) :
    min 1 (1 / (ν + 1)) * (M : ℝ) ^ (ν + 1) ≤ ∑ i ∈ range M, ((i : ℝ) + 1) ^ ν := by
  have hν1 : 0 < ν + 1 := by linarith
  have hMp : 0 ≤ (M : ℝ) ^ (ν + 1) := by positivity
  rcases le_or_lt 0 ν with h0 | h0
  · have hmono : MonotoneOn (fun x : ℝ => x ^ ν) (Set.Icc ((0 : ℕ) : ℝ) (M : ℝ)) := by
      intro x hx y hy hxy
      simp only [Nat.cast_zero, Set.mem_Icc] at hx
      exact Real.rpow_le_rpow hx.1 hxy h0
    have h := hmono.integral_le_sum_Ico (Nat.zero_le M)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
    rw [integral_rpow (Or.inl hν), Real.zero_rpow hν1.ne'] at h
    rw [range_eq_Ico]
    calc min 1 (1 / (ν + 1)) * (M : ℝ) ^ (ν + 1) ≤ 1 / (ν + 1) * (M : ℝ) ^ (ν + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hMp
      _ = ((M : ℝ) ^ (ν + 1) - 0) / (ν + 1) := by ring
      _ ≤ _ := h
  · have hle : ∑ _i ∈ range M, (M : ℝ) ^ ν ≤ ∑ i ∈ range M, ((i : ℝ) + 1) ^ ν :=
      sum_le_sum fun i hi => by
        simp at hi
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hi) h0.le
    rw [sum_const, card_range, nsmul_eq_mul] at hle
    have e : (M : ℝ) * (M : ℝ) ^ ν = (M : ℝ) ^ (ν + 1) := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      rw [Real.rpow_add this, Real.rpow_one]; ring
    calc min 1 (1 / (ν + 1)) * (M : ℝ) ^ (ν + 1) ≤ 1 * (M : ℝ) ^ (ν + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hMp
      _ ≤ _ := by rw [one_mul, ← e]; exact hle

/-- Harmonic sums: `log(M+1) ≤ Σ_{m=1}^{M} 1/m ≤ 1 + log M`. -/
lemma harm_bounds (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ i ∈ range M, ((i : ℝ) + 1) ^ (-1 : ℝ) ∧
      ∑ i ∈ range M, ((i : ℝ) + 1) ^ (-1 : ℝ) ≤ 1 + Real.log M := by
  have e : ∑ i ∈ range M, ((i : ℝ) + 1) ^ (-1 : ℝ) = (harmonic M : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Real.rpow_neg_one]
    push_cast; rfl
  rw [e]
  refine ⟨?_, harmonic_le_one_add_log M⟩
  have := log_add_one_le_harmonic M
  push_cast at this; exact this

/-! ### Setup for `ε ∈ (0, 1/4]` -/

section setup
variable {ε : ℝ} (he : 0 < ε) (he4 : ε ≤ 1 / 4)
include he he4

lemma sqrt_facts : 0 < √ε ∧ √ε ≤ 1 / 2 ∧ ε ≤ √ε ∧ √ε * √ε = ε := by
  have hs := Real.sqrt_pos.2 he
  have hss := Real.mul_self_sqrt he.le
  have h12 : √ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt he4
  refine ⟨hs, h12, ?_, hss⟩
  nlinarith

/-- `M₀ = ⌊1/√ε⌋` satisfies `1 ≤ M₀`, `1/(2√ε) ≤ M₀ ≤ 1/√ε < M₀ + 1` and `M₀ ≤ ⌊1/ε⌋`. -/
lemma M0_facts :
    1 ≤ ⌊1 / √ε⌋₊ ∧ 1 / (2 * √ε) ≤ (⌊1 / √ε⌋₊ : ℝ) ∧ (⌊1 / √ε⌋₊ : ℝ) ≤ 1 / √ε ∧
      1 / √ε < (⌊1 / √ε⌋₊ : ℝ) + 1 ∧ ⌊1 / √ε⌋₊ ≤ ⌊1 / ε⌋₊ := by
  obtain ⟨hs, h12, hes, hss⟩ := sqrt_facts he he4
  have h2 : 2 ≤ 1 / √ε := by rw [le_div_iff₀ hs]; linarith
  have hfl := Nat.floor_le (show 0 ≤ 1 / √ε by positivity)
  have hlt := Nat.lt_floor_add_one (1 / √ε)
  refine ⟨Nat.le_floor (by push_cast; linarith), ?_, hfl, hlt, Nat.floor_le_floor ?_⟩
  · have : 1 / (2 * √ε) = (1 / √ε) / 2 := by field_simp
    rw [this]; linarith
  · exact one_div_le_one_div_of_le he hes

end setup

/-- The lower bound common to all regimes: `F ≥ e^{-κ} Σ_{m=1}^{M₀} m^ν`. -/
lemma F_lower {ν κ ε : ℝ} (hκ : 0 ≤ κ) (he : 0 < ε) (he4 : ε ≤ 1 / 4) :
    exp (-κ) * ∑ i ∈ range ⌊1 / √ε⌋₊, ((i : ℝ) + 1) ^ ν ≤ F ν κ ε := by
  obtain ⟨hs, h12, hes, hss⟩ := sqrt_facts he he4
  obtain ⟨hM1, -, hMs, -, hMN⟩ := M0_facts he he4
  unfold F
  rw [mul_sum]
  calc ∑ i ∈ range ⌊1 / √ε⌋₊, exp (-κ) * ((i : ℝ) + 1) ^ ν
      ≤ ∑ i ∈ range ⌊1 / √ε⌋₊, ((i : ℝ) + 1) ^ ν * exp (-(κ * ε * ((i : ℝ) + 1) ^ 2)) := by
        refine sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hi' : (i : ℝ) + 1 ≤ 1 / √ε := by
          have h1 : i + 1 ≤ ⌊1 / √ε⌋₊ := hi
          have : ((i : ℝ) + 1) ≤ ⌊1 / √ε⌋₊ := by exact_mod_cast h1
          linarith
        have hsq : ε * ((i : ℝ) + 1) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ ((i : ℝ) + 1) * √ε := by positivity
          have : ((i : ℝ) + 1) * √ε ≤ 1 := by rwa [le_div_iff₀ hs] at hi'
          have e : ε * ((i : ℝ) + 1) ^ 2 = (((i : ℝ) + 1) * √ε) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt he.le]; ring
          rw [e]; exact pow_le_one₀ h0 this
        rw [mul_comm]
        gcongr
        nlinarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun i _ _ => by positivity

/-- Splitting `F` at `M₀`, and the tail bound via `e^{-y} ≤ k!/y^k`:
`F ≤ Σ_{m ≤ M₀} m^ν + (k!/κ^k) 2^{2k-ν-1}/(2k-ν-1) · √ε^{-(ν+1)}` whenever `2k > ν + 1`. -/
lemma F_upper {ν κ ε : ℝ} (hκ : 0 < κ) (he : 0 < ε) (he4 : ε ≤ 1 / 4) (k : ℕ)
    (hk : ν + 1 < 2 * k) :
    F ν κ ε ≤ ∑ i ∈ range ⌊1 / √ε⌋₊, ((i : ℝ) + 1) ^ ν +
      k.factorial / κ ^ k / (2 * k - ν - 1) * 2 ^ (2 * (k : ℝ) - ν - 1) * √ε ^ (-(ν + 1)) := by
  obtain ⟨hs, h12, hes, hss⟩ := sqrt_facts he he4
  obtain ⟨hM1, hM2, hMs, -, hMN⟩ := M0_facts he he4
  set M := ⌊1 / √ε⌋₊
  set N := ⌊1 / ε⌋₊
  unfold F
  rw [← sum_range_add_sum_Ico _ hMN]
  have hp : 1 < 2 * (k : ℝ) - ν := by linarith
  gcongr ?_ + ?_
  · refine sum_le_sum fun i _ => ?_
    have : exp (-(κ * ε * ((i : ℝ) + 1) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ κ * ε * ((i : ℝ) + 1) ^ 2 := by positivity
      linarith
    have h0 : 0 ≤ ((i : ℝ) + 1) ^ ν := by positivity
    nlinarith
  · -- termwise bound
    have hterm : ∀ i ∈ Ico M N, ((i : ℝ) + 1) ^ ν * exp (-(κ * ε * ((i : ℝ) + 1) ^ 2)) ≤
        k.factorial / (κ * ε) ^ k * ((i : ℝ) + 1) ^ (-(2 * (k : ℝ) - ν)) := by
      intro i _
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hy : 0 < κ * ε * ((i : ℝ) + 1) ^ 2 := by positivity
      have h1 := exp_neg_le hy k
      have e : ((i : ℝ) + 1) ^ ν * (k.factorial / (κ * ε * ((i : ℝ) + 1) ^ 2) ^ k) =
          k.factorial / (κ * ε) ^ k * ((i : ℝ) + 1) ^ (-(2 * (k : ℝ) - ν)) := by
        have e2 : ((i : ℝ) + 1) ^ (-(2 * (k : ℝ) - ν)) =
            ((i : ℝ) + 1) ^ ν / (((i : ℝ) + 1) ^ 2) ^ k := by
          rw [show -(2 * (k : ℝ) - ν) = ν - 2 * (k : ℝ) by ring, Real.rpow_sub hi, ← pow_mul,
            show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [e2, mul_pow]
        field_simp
      calc ((i : ℝ) + 1) ^ ν * exp (-(κ * ε * ((i : ℝ) + 1) ^ 2))
          ≤ ((i : ℝ) + 1) ^ ν * (k.factorial / (κ * ε * ((i : ℝ) + 1) ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := e
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have htail := tail_rpow hp hM1 hMN
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    -- `M^{1-p} ≤ (1/(2√ε))^{1-p}` since `1 - p ≤ 0`
    have hMp : (M : ℝ) ^ (1 - (2 * (k : ℝ) - ν)) ≤ (1 / (2 * √ε)) ^ (1 - (2 * (k : ℝ) - ν)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM2 (by linarith)
    have hC : 0 ≤ (k.factorial : ℝ) / (κ * ε) ^ k := by positivity
    calc (k.factorial : ℝ) / (κ * ε) ^ k *
          ∑ i ∈ Ico M N, ((i : ℝ) + 1) ^ (-(2 * (k : ℝ) - ν))
        ≤ k.factorial / (κ * ε) ^ k * ((M : ℝ) ^ (1 - (2 * (k : ℝ) - ν)) /
            (2 * (k : ℝ) - ν - 1)) := mul_le_mul_of_nonneg_left htail hC
      _ ≤ k.factorial / (κ * ε) ^ k * ((1 / (2 * √ε)) ^ (1 - (2 * (k : ℝ) - ν)) /
            (2 * (k : ℝ) - ν - 1)) := by
          gcongr
          linarith
      _ = _ := by
          -- `(1/(2s))^{1-p} = 2^{p-1} s^{p-1}`, `ε^k = s^{2k}`
          have h2s : (1 / (2 * √ε)) ^ (1 - (2 * (k : ℝ) - ν)) =
              2 ^ (2 * (k : ℝ) - ν - 1) * (√ε ^ (2 * (k : ℝ)) * √ε ^ (-(ν + 1))) := by
            rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              Real.mul_rpow (by norm_num) hs.le, ← Real.rpow_add hs]
            congr 1 <;> ring_nf
          have hek : ε ^ k = √ε ^ (2 * (k : ℝ)) := by
            rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
              pow_mul, sq, hss]
          rw [h2s, mul_pow, hek]
          have : 0 < √ε ^ (2 * (k : ℝ)) := by positivity
          have : 0 < κ ^ k := by positivity
          have : 0 < 2 * (k : ℝ) - ν - 1 := by linarith
          field_simp

/-! ### The three regimes -/

/-- **`ν < -1`.** `e^{-κ} ≤ F ≤ Σ_{m ≥ 1} m^ν`. -/
theorem regime_sub {ν κ : ℝ} (hν : ν < -1) (hκ : 0 ≤ κ) :
    ∃ Z, ∀ ε, 0 < ε → ε ≤ 1 / 4 → exp (-κ) ≤ F ν κ ε ∧ F ν κ ε ≤ Z := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ ν) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hν)
    simpa using this
  refine ⟨∑' n : ℕ, ((n : ℝ) + 1) ^ ν, fun ε he he4 => ⟨?_, ?_⟩⟩
  · obtain ⟨hM1, -⟩ := M0_facts he he4
    refine le_trans ?_ (F_lower hκ he he4)
    have : 1 ≤ ∑ i ∈ range ⌊1 / √ε⌋₊, ((i : ℝ) + 1) ^ ν := by
      have := single_le_sum (f := fun i : ℕ => ((i : ℝ) + 1) ^ ν) (fun i _ => by positivity)
        (mem_range.2 (show 0 < ⌊1 / √ε⌋₊ by omega))
      simpa using this
    have := exp_pos (-κ)
    nlinarith
  · unfold F
    calc ∑ i ∈ range ⌊1 / ε⌋₊, ((i : ℝ) + 1) ^ ν * exp (-(κ * ε * ((i : ℝ) + 1) ^ 2))
        ≤ ∑ i ∈ range ⌊1 / ε⌋₊, ((i : ℝ) + 1) ^ ν := by
          refine sum_le_sum fun i _ => ?_
          have : exp (-(κ * ε * ((i : ℝ) + 1) ^ 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; have : 0 ≤ κ * ε * ((i : ℝ) + 1) ^ 2 := by positivity
            linarith
          have h0 : 0 ≤ ((i : ℝ) + 1) ^ ν := by positivity
          nlinarith
      _ ≤ _ := hsum.sum_le_tsum _ fun i _ => by positivity

/-- **`ν = -1`.** `(e^{-κ}/2) log(1/ε) ≤ F ≤ 1 + log(1/ε)/2 + 2/κ`. -/
theorem regime_crit {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (he : 0 < ε) (he4 : ε ≤ 1 / 4) :
    exp (-κ) / 2 * Real.log (1 / ε) ≤ F (-1) κ ε ∧
      F (-1) κ ε ≤ 1 + Real.log (1 / ε) / 2 + 2 / κ := by
  obtain ⟨hs, h12, hes, hss⟩ := sqrt_facts he he4
  obtain ⟨hM1, hM2, hMs, hMlt, hMN⟩ := M0_facts he he4
  have hlogs : Real.log (1 / √ε) = Real.log (1 / ε) / 2 := by
    rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_sqrt he.le]; ring
  obtain ⟨hh1, hh2⟩ := harm_bounds ⌊1 / √ε⌋₊
  constructor
  · refine le_trans ?_ (F_lower hκ.le he he4)
    have hl : Real.log (1 / √ε) ≤ Real.log ((⌊1 / √ε⌋₊ : ℝ) + 1) :=
      Real.log_le_log (by positivity) hMlt.le
    have hexp := exp_pos (-κ)
    rw [hlogs] at hl
    nlinarith
  · have hup := F_upper (ν := -1) hκ he he4 1 (by norm_num)
    have hM0 : (0 : ℝ) < ⌊1 / √ε⌋₊ := by exact_mod_cast hM1
    have hlogM : Real.log (⌊1 / √ε⌋₊ : ℝ) ≤ Real.log (1 / ε) / 2 := by
      rw [← hlogs]; exact Real.log_le_log hM0 hMs
    have hc : ((Nat.factorial 1 : ℕ) : ℝ) / κ ^ 1 / (2 * ((1 : ℕ) : ℝ) - -1 - 1) *
        2 ^ (2 * ((1 : ℕ) : ℝ) - -1 - 1) * √ε ^ (-(-1 + 1 : ℝ)) = 2 / κ := by
      norm_num; ring
    rw [hc] at hup
    linarith

/-- **`ν > -1`.** `c √ε^{-(ν+1)} ≤ F ≤ C √ε^{-(ν+1)}`. -/
theorem regime_super {ν κ : ℝ} (hν : -1 < ν) (hκ : 0 < κ) :
    ∃ c > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 →
      c * √ε ^ (-(ν + 1)) ≤ F ν κ ε ∧ F ν κ ε ≤ C * √ε ^ (-(ν + 1)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (ν + 1)
  have hk2 : ν + 1 < 2 * (k : ℝ) := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hν1 : 0 < ν + 1 := by linarith
  set c0 := min 1 (1 / (ν + 1))
  have hc0 : 0 < c0 := lt_min one_pos (by positivity)
  set Ck := (k.factorial : ℝ) / κ ^ k / (2 * k - ν - 1) * 2 ^ (2 * (k : ℝ) - ν - 1)
  have hCk : 0 < Ck := by
    have : 0 < 2 * (k : ℝ) - ν - 1 := by linarith
    have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    positivity
  refine ⟨exp (-κ) * c0 * 2 ^ (-(ν + 1)), by positivity, (1 + 1 / (ν + 1)) + Ck, by positivity,
    fun ε he he4 => ?_⟩
  obtain ⟨hs, h12, hes, hss⟩ := sqrt_facts he he4
  obtain ⟨hM1, hM2, hMs, hMlt, hMN⟩ := M0_facts he he4
  have hM0 : (0 : ℝ) < ⌊1 / √ε⌋₊ := by exact_mod_cast hM1
  -- `(1/√ε)^{ν+1} = √ε^{-(ν+1)}`
  have hconv : (1 / √ε) ^ (ν + 1) = √ε ^ (-(ν + 1)) := by
    rw [one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
  constructor
  · refine le_trans ?_ (F_lower hκ.le he he4)
    have hlow := sum_rpow_lower hν hM1
    have h1 : (1 / (2 * √ε)) ^ (ν + 1) ≤ (⌊1 / √ε⌋₊ : ℝ) ^ (ν + 1) :=
      Real.rpow_le_rpow (by positivity) hM2 hν1.le
    have h2 : (1 / (2 * √ε)) ^ (ν + 1) = 2 ^ (-(ν + 1)) * √ε ^ (-(ν + 1)) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hs.le,
        mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hs.le]
    rw [h2] at h1
    have := exp_pos (-κ)
    calc exp (-κ) * c0 * 2 ^ (-(ν + 1)) * √ε ^ (-(ν + 1))
        = exp (-κ) * (c0 * (2 ^ (-(ν + 1)) * √ε ^ (-(ν + 1)))) := by ring
      _ ≤ exp (-κ) * (c0 * (⌊1 / √ε⌋₊ : ℝ) ^ (ν + 1)) := by gcongr
      _ ≤ _ := by gcongr
  · have hup := F_upper hκ he he4 k hk2
    have hupM := sum_rpow_upper hν hM1
    have h1 : (⌊1 / √ε⌋₊ : ℝ) ^ (ν + 1) ≤ √ε ^ (-(ν + 1)) := by
      rw [← hconv]; exact Real.rpow_le_rpow hM0.le hMs hν1.le
    have h3 : (1 + 1 / (ν + 1)) * (⌊1 / √ε⌋₊ : ℝ) ^ (ν + 1) ≤
        (1 + 1 / (ν + 1)) * √ε ^ (-(ν + 1)) := by gcongr
    calc F ν κ ε ≤ _ := hup
      _ ≤ (1 + 1 / (ν + 1)) * √ε ^ (-(ν + 1)) + Ck * √ε ^ (-(ν + 1)) := by
          simp only [Ck] at *
          linarith
      _ = _ := by ring

end ACR.SumAsymp
