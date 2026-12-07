import ACRLifetime.DrivenCycle

/-!
# Hitting probabilities of birth–death chains (formula (5.2) of arXiv:2612.00935)

For a birth–death chain with rates `λ_i, μ_i > 0` and `ρ_i = μ_i/λ_i`, the probability
`P_i(τ_H < τ_a)` (`a < i < H`) is the solution of the first-step system
`λ_i (x_{i+1} - x_i) + μ_i (x_{i-1} - x_i) = 0` (`a < i < H`), `x_a = 0`, `x_H = 1`
(Norris, Theorem 1.3.2; on a finite interval the solution is unique). We show that the unique
solution is
`x_i = Σ_{j=a}^{i-1} Π_{v=a+1}^{j} ρ_v / Σ_{j=a}^{H-1} Π_{v=a+1}^{j} ρ_v`  (5.2),
and derive the down-crossing bound used in Theorems 5.3, 5.5(iii) and 5.6, and the bound
`P_{B_2}(T < σ_N) ≤ 8/β` of Theorem 5.6(c).
-/

open Finset

set_option linter.unusedSectionVars false

namespace ACR.Hit

variable (lam mu : ℕ → ℝ)

/-- `ρ_v = μ_v/λ_v`. -/
noncomputable def rho (v : ℕ) : ℝ := mu v / lam v

/-- `Π_{v=a+1}^{j} ρ_v`. -/
noncomputable def P (a j : ℕ) : ℝ := ∏ v ∈ Ioc a j, rho lam mu v

/-- The right side of (5.2). -/
noncomputable def hitF (a H i : ℕ) : ℝ :=
  (∑ j ∈ Ico a i, P lam mu a j) / ∑ j ∈ Ico a H, P lam mu a j

/-- The first-step system for `P_·(τ_H < τ_a)`. -/
def HitSys (a H : ℕ) (x : ℕ → ℝ) : Prop :=
  x a = 0 ∧ x H = 1 ∧
    ∀ i, a < i → i < H → lam i * (x (i + 1) - x i) + mu i * (x (i - 1) - x i) = 0

variable {lam mu}

lemma P_pos (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) (a j : ℕ) : 0 < P lam mu a j :=
  Finset.prod_pos fun v _ => div_pos (hm v) (hl v)

lemma P_succ {a j : ℕ} (h : a ≤ j) : P lam mu a (j + 1) = P lam mu a j * rho lam mu (j + 1) := by
  unfold P; rw [Finset.prod_Ioc_succ_top h]

lemma P_self (a : ℕ) : P lam mu a a = 1 := by simp [P]

lemma sumP_pos (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) {a H : ℕ} (h : a < H) :
    0 < ∑ j ∈ Ico a H, P lam mu a j :=
  Finset.sum_pos (fun j _ => P_pos hl hm a j) ⟨a, by simp [h]⟩

/-- Telescoping over `Ico`. -/
lemma telescope (x : ℕ → ℝ) {a i : ℕ} (h : a ≤ i) :
    ∑ j ∈ Ico a i, (x (j + 1) - x j) = x i - x a := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i hai ih => rw [Finset.sum_Ico_succ_top hai, ih]; ring

/-- **Formula (5.2), uniqueness.** Every solution of the first-step system is given by (5.2). -/
theorem hitSys_eq (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) {a H : ℕ} (haH : a < H)
    {x : ℕ → ℝ} (hx : HitSys lam mu a H x) : ∀ i, a ≤ i → i ≤ H → x i = hitF lam mu a H i := by
  obtain ⟨h0, h1, hrec⟩ := hx
  set d := x (a + 1) - x a
  -- increments are `d · P_a(j)`
  have hinc : ∀ j, a ≤ j → j < H → x (j + 1) - x j = d * P lam mu a j := by
    intro j haj
    induction j, haj using Nat.le_induction with
    | base => intro _; rw [P_self]; ring
    | succ j hj ih =>
      intro hjH
      have ih := ih (by omega)
      have e := hrec (j + 1) (by omega) hjH
      rw [show j + 1 - 1 = j by omega] at e
      rw [P_succ hj]
      have hlj := hl (j + 1)
      unfold rho
      field_simp
      linear_combination e + mu (j + 1) * ih
  have hsum : ∀ i, a ≤ i → i ≤ H → x i = d * ∑ j ∈ Ico a i, P lam mu a j := by
    intro i hai hiH
    have := telescope x hai
    rw [h0, sub_zero] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by simp at hj; exact hinc j hj.1 (by omega)
  have hS := sumP_pos hl hm haH
  have hd : d = 1 / ∑ j ∈ Ico a H, P lam mu a j := by
    have := hsum H haH.le le_rfl
    rw [h1] at this
    field_simp; linarith
  intro i hai hiH
  rw [hsum i hai hiH, hd, hitF]; ring

/-- **Formula (5.2), existence.** The right side of (5.2) solves the first-step system. -/
theorem hitF_sys (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) {a H : ℕ} (haH : a < H) :
    HitSys lam mu a H (hitF lam mu a H) := by
  have hS := sumP_pos hl hm haH
  refine ⟨by simp [hitF], by simp [hitF, hS.ne'], fun i hai hiH => ?_⟩
  unfold hitF
  have e1 : ∑ j ∈ Ico a (i + 1), P lam mu a j = ∑ j ∈ Ico a i, P lam mu a j + P lam mu a i :=
    Finset.sum_Ico_succ_top (by omega) _
  have e2 : ∑ j ∈ Ico a i, P lam mu a j = ∑ j ∈ Ico a (i - 1), P lam mu a j + P lam mu a (i - 1) := by
    have := Finset.sum_Ico_succ_top (show a ≤ i - 1 by omega) (P lam mu a)
    rwa [show i - 1 + 1 = i by omega] at this
  have e3 : P lam mu a i = P lam mu a (i - 1) * rho lam mu i := by
    have := P_succ (lam := lam) (mu := mu) (show a ≤ i - 1 by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  rw [e1, e2, e3]
  have hli := hl i
  unfold rho
  field_simp
  ring

/-- **Down-crossing bound.** From `H - 1`, the probability of reaching `a` before `H` is at most
`Π_{v=a+1}^{H-1} ρ_v`. -/
theorem down_cross_le (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) {a H : ℕ} (haH : a + 1 < H) :
    1 - hitF lam mu a H (H - 1) ≤ ∏ v ∈ Ioc a (H - 1), rho lam mu v := by
  have hS := sumP_pos hl hm (show a < H by omega)
  unfold hitF
  have e : ∑ j ∈ Ico a H, P lam mu a j = ∑ j ∈ Ico a (H - 1), P lam mu a j + P lam mu a (H - 1) := by
    have := Finset.sum_Ico_succ_top (show a ≤ H - 1 by omega) (P lam mu a)
    rwa [show H - 1 + 1 = H by omega] at this
  have hpos : 0 ≤ ∑ j ∈ Ico a (H - 1), P lam mu a j :=
    Finset.sum_nonneg fun j _ => (P_pos hl hm a j).le
  have hge : P lam mu a a ≤ ∑ j ∈ Ico a H, P lam mu a j :=
    Finset.single_le_sum (fun j _ => (P_pos hl hm a j).le) (by simp; omega)
  rw [P_self] at hge
  have hlast := P_pos hl hm a (H - 1)
  rw [one_sub_div hS.ne', e]
  rw [div_le_iff₀ (by rw [← e]; exact hS)]
  have : P lam mu a (H - 1) ≤ P lam mu a (H - 1) * (∑ j ∈ Ico a (H - 1), P lam mu a j +
      P lam mu a (H - 1)) := by
    rw [← e]; nlinarith
  unfold P at this ⊢
  linarith

/-- **Theorem 5.3, geometric crossing bound.** If `ρ_v ≤ q` for `a < v < H`, the down-crossing
probability is at most `q^{H-a-1}`. -/
theorem down_cross_geom (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) {a H : ℕ} (haH : a + 1 < H)
    {q : ℝ} (hq : ∀ v, a < v → v < H → rho lam mu v ≤ q) :
    1 - hitF lam mu a H (H - 1) ≤ q ^ (H - a - 1) := by
  refine (down_cross_le hl hm haH).trans ?_
  have : ∏ v ∈ Ioc a (H - 1), rho lam mu v ≤ ∏ _v ∈ Ioc a (H - 1), q :=
    Finset.prod_le_prod (fun v _ => (div_pos (hm v) (hl v)).le)
      fun v hv => by simp at hv; exact hq v hv.1 (by omega)
  rw [Finset.prod_const, Nat.card_Ioc] at this
  rwa [show H - 1 - a = H - a - 1 by omega] at this

/-- **Theorem 5.3, entrance bound.** From `a + 1`, the probability of reaching `H` before `a` is
`1/Σ_{j=a}^{H-1} Π_{v=a+1}^{j} ρ_v`. -/
theorem entrance_eq (hl : ∀ v, 0 < lam v) (hm : ∀ v, 0 < mu v) {a H : ℕ} (haH : a < H) :
    hitF lam mu a H (a + 1) = 1 / ∑ j ∈ Ico a H, P lam mu a j := by
  simp [hitF, P_self]

/-! ### Theorem 5.6(c) -/

open ACR.Cycle in
/-- The trace-chain rates of Section 5.4 with all rates made positive at the irrelevant indices
(only `2 ≤ i < N` enters). -/
noncomputable def lamL (β ε : ℝ) (i : ℕ) : ℝ := if 1 ≤ i then Cycle.lam β ε i else 1

open ACR.Cycle in
noncomputable def muL (ε : ℝ) (i : ℕ) : ℝ := if 2 ≤ i then muS ε (i - 1) else 1

open ACR.Cycle in
/-- **Theorem 5.6(c), analytic part.** If `ε ≤ 1/10` and `β ≥ 1.6/ε + 4`, then for the trace
chain between `1` and `N = ⌊1/ε⌋`, `P_2(τ_1 < τ_N) ≤ 8/β`. (Exit requires passing through level
`1`, so this bounds `P_{B_2}(T < σ_N)`.) -/
theorem lockin_c {β ε : ℝ} (he : 0 < ε) (he10 : ε ≤ 1 / 10) (hb : 1.6 / ε + 4 ≤ β) :
    1 - hitF (lamL β ε) (muL ε) 1 ⌊1 / ε⌋₊ 2 ≤ 8 / β := by
  set N := ⌊1 / ε⌋₊ with hNdef
  have hN1 : (N : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have h10 : (10 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ he]; linarith
  have hN : 10 ≤ N := Nat.le_floor (by exact_mod_cast h10)
  have hβ : 0 < β := by have : 0 < 1.6 / ε := by positivity
                        linarith
  have hen : ∀ n : ℕ, n + 1 ≤ N → ε * ((n : ℝ) + 1) ≤ 1 := by
    intro n hn
    have : ((n : ℝ) + 1) ≤ N := by exact_mod_cast hn
    have : ε * ((n : ℝ) + 1) ≤ ε * (1 / ε) := by gcongr; linarith
    rwa [mul_one_div_cancel he.ne'] at this
  -- positivity of all rates
  have hl : ∀ v, 0 < lamL β ε v := by
    intro v; unfold lamL; split_ifs with h
    · unfold Cycle.lam
      have hp : 0 ≤ pA ε v :=
        div_nonneg (mul_nonneg (f_pos v).le (f_pos (v + 1)).le) (Dn_pos he.le v).le
      have : 0 ≤ ε * (100 * f v + v / ((v : ℝ) + 1)) * pA ε v := by
        have := f_pos v; positivity
      linarith
    · norm_num
  have hm : ∀ v, 0 < muL ε v := by
    intro v; unfold muL; split_ifs with h
    · unfold muS
      have hq : 0 ≤ qD ε (v - 1) := by
        unfold qD
        have := Dn_pos he.le (v - 1); have := hh_nonneg he.le (v - 1)
        have := ell_ge he.le (v - 1); have := f_pos (v - 1)
        exact div_nonneg (mul_nonneg (by assumption) (by linarith)) (by linarith)
      have := f_pos (v - 1 + 1)
      have : 0 ≤ ε * f (v - 1 + 1) * qD ε (v - 1) := by positivity
      have : (0 : ℝ) < ((v - 1 : ℕ) : ℝ) + 1 := by positivity
      linarith
    · norm_num
  -- `ρ_i ≤ 1/2` for `2 ≤ i < N`, and `ρ_2 ≤ 4/β`
  have hlam_ge : ∀ i, 2 ≤ i → i < N → 4 * ((i : ℝ) + 1) ≤ lamL β ε i ∧ β ≤ lamL β ε i := by
    intro i hi hiN
    obtain ⟨l1, -⟩ := lam_bounds (β := β) he.le (n := i) (by omega) (hen i (by omega))
    have hl1 : lamL β ε i = Cycle.lam β ε i := by unfold lamL; rw [if_pos (by omega)]
    rw [hl1]
    have hpos : 0 ≤ 10 * ε * i * (i + 1) := by positivity
    refine ⟨?_, by linarith⟩
    by_cases hc : (i : ℝ) + 1 ≤ β / 4
    · linarith
    · push_neg at hc
      -- `i > 2/(5ε)`
      have : 2 / (5 * ε) < (i : ℝ) := by
        have : 1.6 / ε + 4 < 4 * ((i : ℝ) + 1) := by linarith
        have e : 1.6 / ε = 4 * (2 / (5 * ε)) := by field_simp; norm_num
        linarith
      have h' : 2 ≤ 5 * ε * i := by
        rw [div_lt_iff₀ (by positivity)] at this; linarith
      have : 4 * ((i : ℝ) + 1) ≤ 10 * ε * i * (i + 1) := by
        have : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
        nlinarith
      linarith
  have hmu_le : ∀ i, 2 ≤ i → i < N → muL ε i ≤ 2 * i := by
    intro i hi hiN
    obtain ⟨-, m2⟩ := muS_bounds he.le (n := i - 1) (by omega) (hen (i - 1) (by omega))
    unfold muL; rw [if_pos hi]
    have : ((i - 1 : ℕ) : ℝ) + 1 = i := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  have hrho : ∀ i, 2 ≤ i → i < N → rho (lamL β ε) (muL ε) i ≤ 1 / 2 := by
    intro i hi hiN
    obtain ⟨l1, -⟩ := hlam_ge i hi hiN
    have := hmu_le i hi hiN
    unfold rho
    rw [div_le_iff₀ (hl i)]; linarith
  have hrho2 : rho (lamL β ε) (muL ε) 2 ≤ 4 / β := by
    obtain ⟨-, l2⟩ := hlam_ge 2 le_rfl (by omega)
    have := hmu_le 2 le_rfl (by omega)
    unfold rho
    rw [div_le_div_iff₀ (hl 2) hβ]; norm_num at this; nlinarith [(hm 2).le]
  -- the formula
  have hS := sumP_pos hl hm (show 1 < N by omega)
  unfold hitF
  rw [one_sub_div hS.ne']
  have e : ∑ j ∈ Ico 1 N, P (lamL β ε) (muL ε) 1 j =
      P (lamL β ε) (muL ε) 1 1 + ∑ j ∈ Ico 2 N, P (lamL β ε) (muL ε) 1 j :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have e2 : ∑ j ∈ Ico 1 2, P (lamL β ε) (muL ε) 1 j = 1 := by simp [P_self]
  rw [e2, e, P_self]
  have hT : 0 ≤ ∑ j ∈ Ico 2 N, P (lamL β ε) (muL ε) 1 j :=
    Finset.sum_nonneg fun j _ => (P_pos hl hm 1 j).le
  -- `P_1(j) ≤ ρ_2 (1/2)^{j-2}` for `2 ≤ j < N`
  have hPj : ∀ j, 2 ≤ j → j < N → P (lamL β ε) (muL ε) 1 j ≤
      rho (lamL β ε) (muL ε) 2 * (1 / 2) ^ (j - 2) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp [P]
    | succ j hj ih =>
      intro hjN
      rw [P_succ (by omega), show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]
      have := ih (by omega)
      have hr := hrho (j + 1) (by omega) hjN
      have hr0 : 0 ≤ rho (lamL β ε) (muL ε) (j + 1) := (div_pos (hm _) (hl _)).le
      have hP0 := (P_pos hl hm 1 j).le
      calc P (lamL β ε) (muL ε) 1 j * rho (lamL β ε) (muL ε) (j + 1)
          ≤ (rho (lamL β ε) (muL ε) 2 * (1 / 2) ^ (j - 2)) * (1 / 2) :=
            mul_le_mul this hr hr0 (by
              have := (div_pos (hm 2) (hl 2)).le; positivity)
        _ = _ := by ring
  have hsum : ∑ j ∈ Ico 2 N, P (lamL β ε) (muL ε) 1 j ≤ 2 * rho (lamL β ε) (muL ε) 2 := by
    calc ∑ j ∈ Ico 2 N, P (lamL β ε) (muL ε) 1 j
        ≤ ∑ j ∈ Ico 2 N, rho (lamL β ε) (muL ε) 2 * (1 / 2) ^ (j - 2) :=
          Finset.sum_le_sum fun j hj => by simp at hj; exact hPj j hj.1 hj.2
      _ = rho (lamL β ε) (muL ε) 2 * ∑ k ∈ range (N - 2), (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [show 2 + k - 2 = k by omega]
      _ ≤ rho (lamL β ε) (muL ε) 2 * 2 := by
          gcongr
          · exact (div_pos (hm 2) (hl 2)).le
          · have := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 0) (n := N - 2)
              (by norm_num) (by norm_num)
            simp only [Finset.range_eq_Ico]
            linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
      _ = 2 * rho (lamL β ε) (muL ε) 2 := by ring
  have hr2 : rho (lamL β ε) (muL ε) 2 * β ≤ 4 := by rwa [le_div_iff₀ hβ] at hrho2
  have hTβ : (∑ j ∈ Ico 2 N, P (lamL β ε) (muL ε) 1 j) * β ≤ 8 := by
    nlinarith [mul_le_mul_of_nonneg_right hsum hβ.le]
  rw [div_le_div_iff₀ (by linarith) hβ]
  nlinarith

end ACR.Hit
