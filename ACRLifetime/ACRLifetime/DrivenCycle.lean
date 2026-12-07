import Mathlib

/-!
# The driven cycle (Theorem 4.6 and Section 5.4 of arXiv:2612.00935)

States `A_n, B_n, D_n, E_n`. With `f(n) = 1 + n(n-1)`, `m = n+1`, `a = f n`, `g = f m`,
`h = ε m a`, `ℓ = a + ε n/m` and `𝒟 = a g + ℓ (g + h)`, the block `{A_n, D_m, E_n}` between
`B_n` and `B_m` is left upwards with probabilities `p_A = a g/𝒟`, `1 - p_D = h ℓ/𝒟`,
`p_E = p_A/m` (formula (4.3)), and the trace chain on the `B`-levels has rates
`λ_n = β + ε(100 a + n/m) p_A`, `μ_{n+1} = m + ε g (1 - p_D)` ((4.4), (5.9); `β = 1` in
Theorem 4.6).

Formalised here:
* the block probabilities are the unique solution of the first-step equations;
* the bounds (5.11): `1/5 ≤ p_A ≤ 1/2`, `n+1 ≤ μ_{n+1} ≤ 2(n+1)`,
  `β + 10 ε n(n+1) ≤ λ_n ≤ β + 51 ε n²` for `1 ≤ n < ⌊1/ε⌋`, and (4.5) `λ_n/μ_{n+1} ≥ 5 ε n`;
* Theorem 5.6(f): the cycle `B_n → A_n → D_{n+1} → B_{n+1} → B_n` has forward/backward rate
  ratio `100/(βε)`;
* Theorem 4.6, analytic core: for the reflected trace chain killed at level `1`, any solution of
  the mean-time equations satisfies `t₂ ≥ (5ε)^{N-2}(N-1)!/4` with `N = ⌊1/ε⌋`, and hence
  `liminf_{ε→0} ε log t₂ ≥ log 5 - 1 > 0`.

That the physical exit time dominates the reflected trace-chain time (trace-chain reduction and
monotone coupling) is a probabilistic step that we take as a hypothesis.
-/

open Finset Filter Topology Real

set_option linter.unusedSectionVars false

namespace ACR.Cycle

/-- `f(n) = 1 + n(n-1)`. -/
def f (n : ℕ) : ℝ := 1 + n * ((n : ℝ) - 1)

variable (β ε : ℝ)

def hh (n : ℕ) : ℝ := ε * ((n : ℝ) + 1) * f n
noncomputable def ell (n : ℕ) : ℝ := f n + ε * n / ((n : ℝ) + 1)
noncomputable def Dn (n : ℕ) : ℝ := f n * f (n + 1) + ell ε n * (f (n + 1) + hh ε n)
/-- Probability that the block is left at `B_{n+1}` from `A_n`. -/
noncomputable def pA (n : ℕ) : ℝ := f n * f (n + 1) / Dn ε n
/-- `1 - p_D`: probability that the block is left at `B_n` from `D_{n+1}`. -/
noncomputable def qD (n : ℕ) : ℝ := hh ε n * ell ε n / Dn ε n
/-- Birth rate `λ_n` of the trace chain. -/
noncomputable def lam (n : ℕ) : ℝ := β + ε * (100 * f n + n / ((n : ℝ) + 1)) * pA ε n
/-- Death rate `μ_{n+1}` of the trace chain. -/
noncomputable def muS (n : ℕ) : ℝ := ((n : ℝ) + 1) + ε * f (n + 1) * qD ε n

variable {β ε}

lemma f_ge_one (n : ℕ) : 1 ≤ f n := by
  unfold f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

lemma f_pos (n : ℕ) : 0 < f n := lt_of_lt_of_le one_pos (f_ge_one n)

lemma f_ge_half (n : ℕ) : (n : ℝ) * (n + 1) / 2 ≤ f n := by
  unfold f
  rcases n with _ | _ | n
  · simp
  · simp
  · push_cast; nlinarith

lemma f_le_sq {n : ℕ} (hn : 1 ≤ n) : f n ≤ (n : ℝ) ^ 2 := by
  unfold f; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma f_le_succ (n : ℕ) : f n ≤ f (n + 1) := by
  unfold f; push_cast; have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma f_succ (n : ℕ) : f (n + 1) = 1 + ((n : ℝ) + 1) * n := by unfold f; push_cast; ring

section block
variable (he : 0 ≤ ε)
include he

lemma hh_nonneg (n : ℕ) : 0 ≤ hh ε n := by
  unfold hh; have := f_pos n; positivity

lemma ell_ge (n : ℕ) : f n ≤ ell ε n := by
  unfold ell; have : (0 : ℝ) ≤ ε * n / ((n : ℝ) + 1) := by positivity
  linarith

lemma Dn_pos (n : ℕ) : 0 < Dn ε n := by
  unfold Dn
  have := f_pos n; have := f_pos (n + 1); have := hh_nonneg he n
  have := ell_ge he n
  have : 0 ≤ ell ε n * (f (n + 1) + hh ε n) := by
    apply mul_nonneg <;> linarith
  nlinarith

/-- **Formula (4.3).** The block probabilities solve the first-step equations
`(2a+ε) p_A = a p_D + ε p_E`, `(g+h) p_D = g + h p_A`, `m p_E = p_A`. -/
lemma block_solves (n : ℕ) :
    (2 * f n + ε) * pA ε n = f n * (1 - qD ε n) + ε * (pA ε n / ((n : ℝ) + 1)) ∧
    (f (n + 1) + hh ε n) * (1 - qD ε n) = f (n + 1) + hh ε n * pA ε n ∧
    ((n : ℝ) + 1) * (pA ε n / ((n : ℝ) + 1)) = pA ε n := by
  have hD := Dn_pos he n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hl : ell ε n * ((n : ℝ) + 1) = f n * ((n : ℝ) + 1) + ε * n := by
    unfold ell; field_simp
  have hDd : Dn ε n = f n * f (n + 1) + ell ε n * (f (n + 1) + hh ε n) := rfl
  set D := Dn ε n
  set l := ell ε n
  set h := hh ε n
  set a := f n
  set g := f (n + 1)
  set m : ℝ := (n : ℝ) + 1
  have hmn : (n : ℝ) = m - 1 := by simp [m]
  refine ⟨?_, ?_, ?_⟩
  · unfold pA qD
    have e : (2 * a + ε) * (a * g / D) - (a * (1 - h * l / D) + ε * (a * g / D / m)) =
        a * g * (a * m + ε * (m - 1) - l * m) / (D * m) + a * (a * g + l * (g + h) - D) / D := by
      field_simp; ring
    have z1 : a * m + ε * (m - 1) - l * m = 0 := by rw [← hmn]; linarith
    have z2 : a * g + l * (g + h) - D = 0 := by linarith
    rw [z1, z2] at e; simp at e; linarith
  · unfold pA qD
    have e : (g + h) * (1 - h * l / D) - (g + h * (a * g / D)) =
        h * (D - a * g - l * (g + h)) / D := by
      field_simp; ring
    have z2 : D - a * g - l * (g + h) = 0 := by linarith
    rw [z2] at e; simp at e; linarith
  · field_simp

/-- The solution of the first-step equations is unique. -/
lemma block_unique (n : ℕ) {xA xD xE : ℝ}
    (e1 : (2 * f n + ε) * xA = f n * xD + ε * xE)
    (e2 : (f (n + 1) + hh ε n) * xD = f (n + 1) + hh ε n * xA)
    (e3 : ((n : ℝ) + 1) * xE = xA) :
    xA = pA ε n ∧ xD = 1 - qD ε n ∧ xE = pA ε n / ((n : ℝ) + 1) := by
  have hD := Dn_pos he n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgh : 0 < f (n + 1) + hh ε n := by have := f_pos (n + 1); have := hh_nonneg he n; linarith
  have hE : xE = xA / ((n : ℝ) + 1) := by field_simp; linarith
  have hA : xA * Dn ε n = f n * f (n + 1) := by
    unfold Dn ell
    have e1' : (2 * f n + ε) * xA * ((n : ℝ) + 1) = f n * xD * ((n : ℝ) + 1) + ε * xA := by
      rw [hE] at e1; field_simp at e1; linarith
    field_simp
    linear_combination ((n : ℝ) + 1) * (f (n + 1) + hh ε n) * 0 +
      (f (n + 1) + hh ε n) * e1' + f n * ((n : ℝ) + 1) * e2
  have hA' : xA = pA ε n := by unfold pA; field_simp; linarith
  refine ⟨hA', ?_, by rw [hE, hA']⟩
  have hD' : xD = (f (n + 1) + hh ε n * xA) / (f (n + 1) + hh ε n) := by
    field_simp; linarith
  rw [hD', hA']
  unfold pA qD
  field_simp
  unfold Dn; ring

end block

section bounds
variable (he : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) (hen : ε * ((n : ℝ) + 1) ≤ 1)
include he hn hen

lemma hh_le : hh ε n ≤ f (n + 1) := by
  unfold hh
  have h1 := f_le_succ n; have h2 := f_pos n
  calc ε * ((n : ℝ) + 1) * f n ≤ 1 * f n := by gcongr
    _ ≤ f (n + 1) := by linarith

lemma ell_le : ell ε n ≤ 2 * f n := by
  unfold ell
  have h1 := f_ge_one n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : ε * n / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm]; nlinarith [n.cast_nonneg (α := ℝ)]
  linarith

lemma Dn_bounds : 2 * (f n * f (n + 1)) ≤ Dn ε n ∧ Dn ε n ≤ 5 * (f n * f (n + 1)) := by
  have a1 := ell_ge he n; have a2 := ell_le he hn hen
  have a3 := hh_le he hn hen; have a4 := hh_nonneg he n
  have p1 := f_pos n; have p2 := f_pos (n + 1)
  unfold Dn
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ f (n + 1) + hh ε n),
    mul_le_mul_of_nonneg_right a2 (by linarith : 0 ≤ f (n + 1) + hh ε n)]

/-- `1/5 ≤ p_A ≤ 1/2`. -/
lemma pA_bounds : 1 / 5 ≤ pA ε n ∧ pA ε n ≤ 1 / 2 := by
  obtain ⟨d1, d2⟩ := Dn_bounds he hn hen
  have hD := Dn_pos he n
  have p := mul_pos (f_pos n) (f_pos (n + 1))
  unfold pA
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; linarith

end bounds

/-- **(5.11), death rates.** `n+1 ≤ μ_{n+1} ≤ 2(n+1)`, via `ε g (1 - p_D) ≤ ε h ≤ m`. -/
lemma muS_bounds (he : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) (hen : ε * ((n : ℝ) + 1) ≤ 1) :
    (n : ℝ) + 1 ≤ muS ε n ∧ muS ε n ≤ 2 * ((n : ℝ) + 1) := by
  obtain ⟨d1, -⟩ := Dn_bounds he hn hen
  have hD := Dn_pos he n
  have a2 := ell_le he hn hen
  have a4 := hh_nonneg he n
  have a1 := ell_ge he n
  have p1 := f_pos n; have p2 := f_pos (n + 1)
  have hq : 0 ≤ qD ε n := by
    unfold qD; exact div_nonneg (mul_nonneg a4 (by linarith)) hD.le
  have step : f (n + 1) * qD ε n ≤ hh ε n := by
    unfold qD
    rw [mul_div_assoc', div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left a2 (mul_nonneg p2.le a4)]
  have hfn := f_le_sq hn
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- `ε h = ε² (n+1) f n ≤ ε² (n+1)^2 n² / (n+1)^2 ...`; use `ε f n ≤ ε n² ≤ n/(n+1) ≤ 1`
  have hεf : ε ^ 2 * f n ≤ 1 := by
    have h1 : ε * n ≤ 1 := by nlinarith
    have h0 : 0 ≤ ε * n := by positivity
    calc ε ^ 2 * f n ≤ ε ^ 2 * (n : ℝ) ^ 2 := by gcongr
      _ = (ε * n) ^ 2 := by ring
      _ ≤ 1 := by nlinarith
  unfold muS
  constructor
  · have : 0 ≤ ε * f (n + 1) * qD ε n := by positivity
    linarith
  · have : ε * f (n + 1) * qD ε n ≤ (n : ℝ) + 1 := by
      calc ε * f (n + 1) * qD ε n = ε * (f (n + 1) * qD ε n) := by ring
        _ ≤ ε * hh ε n := by gcongr
        _ = ((n : ℝ) + 1) * (ε ^ 2 * f n) := by unfold hh; ring
        _ ≤ ((n : ℝ) + 1) * 1 := by gcongr
        _ = (n : ℝ) + 1 := by ring
    linarith

/-- **(5.11), birth rates.** `β + 10 ε n(n+1) ≤ λ_n ≤ β + 51 ε n²`. -/
lemma lam_bounds (he : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) (hen : ε * ((n : ℝ) + 1) ≤ 1) :
    β + 10 * ε * n * (n + 1) ≤ lam β ε n ∧ lam β ε n ≤ β + 51 * ε * (n : ℝ) ^ 2 := by
  obtain ⟨b1, b2⟩ := pA_bounds he hn hen
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have r1 : (0 : ℝ) ≤ n / ((n : ℝ) + 1) := by positivity
  have r2 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hm]; linarith
  have fh := f_ge_half n; have fs := f_le_sq hn
  have hp : 0 ≤ pA ε n := by linarith
  unfold lam
  constructor
  · have h1 : 100 * ((n : ℝ) * (n + 1) / 2) ≤ 100 * f n + n / ((n : ℝ) + 1) := by linarith
    have : ε * (100 * ((n : ℝ) * (n + 1) / 2)) * (1 / 5) ≤
        ε * (100 * f n + n / ((n : ℝ) + 1)) * pA ε n :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 he) b1 (by norm_num)
        (mul_nonneg he (by linarith))
    nlinarith
  · have : ε * (100 * f n + n / ((n : ℝ) + 1)) * pA ε n ≤ 51 * ε * (n : ℝ) ^ 2 := by
      have h2 : 100 * f n + n / ((n : ℝ) + 1) ≤ 100 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 := by nlinarith
      calc ε * (100 * f n + n / ((n : ℝ) + 1)) * pA ε n
          ≤ ε * (100 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 he) b2 hp (by positivity)
        _ ≤ 51 * ε * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    linarith

/-- **(4.5).** For `β = 1`: `λ_n/μ_{n+1} ≥ 5 ε n`. -/
lemma ratio_ge (he : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) (hen : ε * ((n : ℝ) + 1) ≤ 1) :
    5 * ε * n ≤ lam 1 ε n / muS ε n := by
  obtain ⟨l1, -⟩ := lam_bounds (β := 1) he hn hen
  obtain ⟨m1, m2⟩ := muS_bounds he hn hen
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmu : 0 < muS ε n := by linarith
  rw [le_div_iff₀ hmu]
  have : 0 ≤ 5 * ε * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left m2 this]

/-- **Theorem 5.6(f).** Forward and backward rate products of the cycle
`B_n → A_n → D_{n+1} → B_{n+1} → B_n`. -/
def cycleFwd (ε : ℝ) (n : ℕ) : ℝ := 100 * ε * f n * f n * f (n + 1) * ((n : ℝ) + 1)
def cycleBwd (β ε : ℝ) (n : ℕ) : ℝ := β * (ε * f (n + 1)) * (ε * ((n : ℝ) + 1) * f n) * f n

theorem cycle_ratio (n : ℕ) (he : 0 < ε) (hb : 0 < β) :
    cycleFwd ε n / cycleBwd β ε n = 100 / (β * ε) ∧
      (cycleFwd ε n = cycleBwd β ε n ↔ β * ε = 100) := by
  have p1 := f_pos n; have p2 := f_pos (n + 1)
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hB : 0 < cycleBwd β ε n := by unfold cycleBwd; positivity
  constructor
  · unfold cycleFwd cycleBwd; field_simp
  · unfold cycleFwd cycleBwd
    constructor
    · intro h
      have : (β * ε - 100) * (ε * f n * f n * f (n + 1) * ((n : ℝ) + 1)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exfalso; have : 0 < ε * f n * f n * f (n + 1) * ((n : ℝ) + 1) := by positivity
        linarith
    · intro h
      have : β * (ε * f (n + 1)) * (ε * ((n : ℝ) + 1) * f n) * f n =
          (β * ε) * (ε * f n * f n * f (n + 1) * ((n : ℝ) + 1)) := by ring
      rw [this, h]; ring

/-! ### Theorem 4.6: reflected trace chain killed at level 1 -/

/-- Mean-time equations of the birth–death chain on `{1, …, N}` killed at `1` and reflected at
`N` (Norris, Theorem 3.3.3). -/
structure ReflSys (lam mu : ℕ → ℝ) (N : ℕ) (t : ℕ → ℝ) : Prop where
  bot : t 1 = 0
  mid : ∀ i, 2 ≤ i → i < N → lam i * (t (i + 1) - t i) + mu i * (t (i - 1) - t i) = -1
  top : mu N * (t (N - 1) - t N) = -1

/-- Downward recursion: `t_i - t_{i-1} ≥ (1/μ_i) Π_{n=i}^{N-1} λ_n/μ_{n+1}`. -/
lemma refl_increment {lam mu : ℕ → ℝ} {N : ℕ} {t : ℕ → ℝ} (h : ReflSys lam mu N t)
    (hmu : ∀ i, 2 ≤ i → i ≤ N → 0 < mu i) (hlam : ∀ i, 2 ≤ i → i < N → 0 ≤ lam i)
    (hN : 2 ≤ N) :
    ∀ k, k ≤ N - 2 → (1 / mu (N - k)) * ∏ n ∈ Ico (N - k) N, lam n / mu (n + 1) ≤
      t (N - k) - t (N - k - 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := h.top
    have hm := hmu N hN le_rfl
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [div_le_iff₀ hm]; linarith
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    set i := N - (k + 1) with hi
    have hi1 : N - k = i + 1 := by omega
    have hi2 : N - (k + 1) - 1 = i - 1 := by omega
    rw [hi1] at ih
    rw [hi2]
    have hi1' : i + 1 - 1 = i := by omega
    rw [hi1'] at ih
    have hmi := hmu i (by omega) (by omega)
    have hmi1 := hmu (i + 1) (by omega) (by omega)
    have hli := hlam i (by omega) (by omega)
    have heq := h.mid i (by omega) (by omega)
    have hprod : ∏ n ∈ Ico i N, lam n / mu (n + 1) =
        lam i / mu (i + 1) * ∏ n ∈ Ico (i + 1) N, lam n / mu (n + 1) :=
      Finset.prod_eq_prod_Ico_succ_bot (by omega) _
    rw [hprod]
    have hP : 0 ≤ ∏ n ∈ Ico (i + 1) N, lam n / mu (n + 1) :=
      Finset.prod_nonneg fun n hn => by
        simp at hn
        rcases lt_or_eq_of_le (show n + 1 ≤ N by omega) with h' | h'
        · exact div_nonneg (hlam n (by omega) (by omega)) (hmu (n + 1) (by omega) (by omega)).le
        · exact div_nonneg (hlam n (by omega) (by omega)) (hmu (n + 1) (by omega) (by omega)).le
    -- `μ_i (t_i - t_{i-1}) = 1 + λ_i (t_{i+1} - t_i) ≥ λ_i (t_{i+1} - t_i)`
    have key : mu i * (t i - t (i - 1)) = 1 + lam i * (t (i + 1) - t i) := by linarith
    have : lam i * ((1 / mu (i + 1)) * ∏ n ∈ Ico (i + 1) N, lam n / mu (n + 1)) ≤
        lam i * (t (i + 1) - t i) := mul_le_mul_of_nonneg_left ih hli
    rw [one_div_mul_eq_div, div_le_iff₀ hmi]
    have e : lam i / mu (i + 1) * ∏ n ∈ Ico (i + 1) N, lam n / mu (n + 1) =
        lam i * ((1 / mu (i + 1)) * ∏ n ∈ Ico (i + 1) N, lam n / mu (n + 1)) := by ring
    rw [e]; linarith

/-- `t₂ ≥ (1/μ₂) Π_{n=2}^{N-1} λ_n/μ_{n+1}`. -/
lemma refl_lower {lam mu : ℕ → ℝ} {N : ℕ} {t : ℕ → ℝ} (h : ReflSys lam mu N t)
    (hmu : ∀ i, 2 ≤ i → i ≤ N → 0 < mu i) (hlam : ∀ i, 2 ≤ i → i < N → 0 ≤ lam i)
    (hN : 2 ≤ N) :
    (1 / mu 2) * ∏ n ∈ Ico 2 N, lam n / mu (n + 1) ≤ t 2 := by
  have := refl_increment h hmu hlam hN (N - 2) le_rfl
  have e : N - (N - 2) = 2 := by omega
  rw [e] at this
  have e2 : (2 : ℕ) - 1 = 1 := rfl
  rw [e2, h.bot, sub_zero] at this
  exact this

/-- The trace-chain rates of Theorem 4.6 (`β = 1`), indexed as `λ_n` and `μ_n`. -/
noncomputable def lamU (ε : ℝ) (n : ℕ) : ℝ := lam 1 ε n
noncomputable def muU (ε : ℝ) (n : ℕ) : ℝ := muS ε (n - 1)

lemma prod_Ico_two (N : ℕ) (hN : 2 ≤ N) :
    ∏ n ∈ Ico 2 N, (n : ℝ) = ((N - 1).factorial : ℝ) := by
  have h1 : ∏ n ∈ Ico 1 N, (n : ℝ) = ((N - 1).factorial : ℝ) := by
    have := Finset.prod_Ico_id_eq_factorial (N - 1)
    rw [show N - 1 + 1 = N by omega] at this
    rw [← this, Nat.cast_prod]
  rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < N)] at h1
  simpa using h1

/-- **Theorem 4.6, product bound.** For `0 < ε ≤ 1/4`, `N = ⌊1/ε⌋` and any solution `t` of the
reflected mean-time equations, `t₂ ≥ (5ε)^{N-2} (N-1)!/4`. -/
theorem ustar_product {ε : ℝ} (he : 0 < ε) (he4 : ε ≤ 1 / 4) {t : ℕ → ℝ}
    (h : ReflSys (lamU ε) (muU ε) ⌊1 / ε⌋₊ t) :
    (5 * ε) ^ (⌊1 / ε⌋₊ - 2) * ((⌊1 / ε⌋₊ - 1).factorial : ℝ) / 4 ≤ t 2 := by
  set N := ⌊1 / ε⌋₊ with hNdef
  have hN1 : (N : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hN4 : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ he]; linarith
  have hN : 2 ≤ N := by
    have : (4 : ℕ) ≤ N := Nat.le_floor (by exact_mod_cast hN4)
    omega
  -- `ε (n+1) ≤ 1` for `n + 1 ≤ N`
  have hen : ∀ n : ℕ, n + 1 ≤ N → ε * ((n : ℝ) + 1) ≤ 1 := by
    intro n hn
    have : ((n : ℝ) + 1) ≤ N := by exact_mod_cast hn
    have : ε * ((n : ℝ) + 1) ≤ ε * (1 / ε) := by gcongr; linarith
    rwa [mul_one_div_cancel he.ne'] at this
  have hmu : ∀ i, 2 ≤ i → i ≤ N → 0 < muU ε i := by
    intro i hi hiN
    unfold muU
    obtain ⟨m1, -⟩ := muS_bounds he.le (n := i - 1) (by omega)
      (hen _ (by omega))
    have : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) + 1 := by positivity
    linarith
  have hlam : ∀ i, 2 ≤ i → i < N → 0 ≤ lamU ε i := by
    intro i hi hiN
    obtain ⟨l1, -⟩ := lam_bounds (β := 1) he.le (n := i) (by omega) (hen _ (by omega))
    unfold lamU
    have : (0 : ℝ) ≤ 10 * ε * i * (i + 1) := by positivity
    linarith
  have base := refl_lower h hmu hlam hN
  -- each factor is at least `5 ε n`
  have hfac : ∀ n ∈ Ico 2 N, 5 * ε * (n : ℝ) ≤ lamU ε n / muU ε (n + 1) := by
    intro n hn
    simp at hn
    have := ratio_ge he.le (n := n) (by omega) (hen _ (by omega))
    simpa [lamU, muU] using this
  have hprod : ∏ n ∈ Ico 2 N, (5 * ε * (n : ℝ)) ≤ ∏ n ∈ Ico 2 N, lamU ε n / muU ε (n + 1) :=
    Finset.prod_le_prod (fun n _ => by positivity) hfac
  have hprod' : ∏ n ∈ Ico 2 N, (5 * ε * (n : ℝ)) =
      (5 * ε) ^ (N - 2) * ((N - 1).factorial : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, prod_Ico_two N hN]
  -- `μ₂ ≤ 4`
  have hmu2 : muU ε 2 ≤ 4 := by
    obtain ⟨-, m2⟩ := muS_bounds he.le (n := 1) le_rfl (by
      have := hen 1 (by omega); simpa using this)
    unfold muU; norm_num at m2 ⊢; linarith
  have hmu2p := hmu 2 le_rfl hN
  have hP : 0 ≤ (5 * ε) ^ (N - 2) * ((N - 1).factorial : ℝ) := by positivity
  calc (5 * ε) ^ (N - 2) * ((N - 1).factorial : ℝ) / 4
      ≤ (5 * ε) ^ (N - 2) * ((N - 1).factorial : ℝ) / muU ε 2 := by
        gcongr
    _ = (1 / muU ε 2) * ∏ n ∈ Ico 2 N, (5 * ε * (n : ℝ)) := by rw [hprod']; ring
    _ ≤ (1 / muU ε 2) * ∏ n ∈ Ico 2 N, lamU ε n / muU ε (n + 1) := by
        gcongr
    _ ≤ t 2 := base

/-- Stirling-type lower bound `log (n!) ≥ n log n - n`. -/
lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial) := by
  have hx : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := Real.pow_div_factorial_le_exp (n : ℝ) hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (n : ℝ) ^ n ≤ Real.exp n * n.factorial := by
    rwa [div_le_iff₀ hf] at h
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
  linarith

lemma log_five_gt_one : 1 < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

/-- **Theorem 4.6, rate.** With `C = 2 log 5 + 1 + log 4`, for `0 < ε ≤ 1/4`,
`ε log t₂ ≥ (1 - ε)(log 5 - 1) - C ε`. -/
theorem ustar_log_bound {ε : ℝ} (he : 0 < ε) (he4 : ε ≤ 1 / 4) {t : ℕ → ℝ}
    (h : ReflSys (lamU ε) (muU ε) ⌊1 / ε⌋₊ t) :
    (1 - ε) * (Real.log 5 - 1) - (2 * Real.log 5 + 1 + Real.log 4) * ε ≤ ε * Real.log (t 2) := by
  have hb := ustar_product he he4 h
  set N := ⌊1 / ε⌋₊ with hNdef
  have hN1 : (N : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hN2 : 1 / ε < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN4 : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ he]; linarith
  have hN : 4 ≤ N := Nat.le_floor (by exact_mod_cast hN4)
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (5 * ε) ^ (N - 2) * ((N - 1).factorial : ℝ) / 4 := by
    have : (0 : ℝ) < (N - 1).factorial := by exact_mod_cast (N - 1).factorial_pos
    positivity
  have hlog := Real.log_le_log hpos hb
  -- expand the logarithm of the lower bound
  have hf : (0 : ℝ) < (N - 1).factorial := by exact_mod_cast (N - 1).factorial_pos
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hf.ne',
    Real.log_pow, Real.log_mul (by norm_num) he.ne'] at hlog
  have hst := log_factorial_ge (N - 1)
  have hc1 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc1] at hlog; rw [hc2] at hst
  -- `log ε ≥ -log (N+1)`
  have hle : -Real.log ((N : ℝ) + 1) ≤ Real.log ε := by
    have : 1 / ((N : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ he] at hN2; linarith
    have := Real.log_le_log (by positivity) this
    rwa [one_div, Real.log_inv] at this
  -- `(N-2) log (N+1) ≤ (N-1) log (N-1) + 2`
  have hbr : ((N : ℝ) - 2) * Real.log ((N : ℝ) + 1) ≤
      ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1) + 2 := by
    have hpos1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hq : Real.log ((N : ℝ) + 1) - Real.log ((N : ℝ) - 1) ≤ 2 / ((N : ℝ) - 1) := by
      rw [← Real.log_div (by positivity) hpos1.ne']
      have := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / ((N : ℝ) - 1) by positivity)
      have e : ((N : ℝ) + 1) / ((N : ℝ) - 1) - 1 = 2 / ((N : ℝ) - 1) := by
        field_simp; ring
      linarith
    have hl0 : 0 ≤ Real.log ((N : ℝ) - 1) := Real.log_nonneg (by linarith)
    have h2 : ((N : ℝ) - 2) * (2 / ((N : ℝ) - 1)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hpos1]; linarith
    have h3 : ((N : ℝ) - 2) * (Real.log ((N : ℝ) + 1) - Real.log ((N : ℝ) - 1)) ≤
        ((N : ℝ) - 2) * (2 / ((N : ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_left hq; linarith
    nlinarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
  have hLog : (N : ℝ) * (Real.log 5 - 1) - (2 * Real.log 5 + 1 + Real.log 4) ≤
      Real.log (t 2) := by
    have := mul_le_mul_of_nonneg_left hle hN0
    nlinarith
  have h5 := log_five_gt_one
  -- multiply by `ε`, use `ε N ≥ 1 - ε`
  have hεN : 1 - ε ≤ ε * N := by
    rw [div_lt_iff₀ he] at hN2; linarith
  have := mul_le_mul_of_nonneg_left hLog he.le
  nlinarith

/-- **Theorem 4.6 (analytic form).** If, for small `ε`, a quantity `E ε` (the mean exit time
`E^ε_{B_2} τ_{B_1}`) dominates the mean time `t₂` of the reflected trace chain, then
`liminf_{ε→0} ε log E ε ≥ log 5 - 1 > 0`. -/
theorem ustar_liminf (E : ℝ → ℝ)
    (hE : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ t, ReflSys (lamU ε) (muU ε) ⌊1 / ε⌋₊ t ∧ t 2 ≤ E ε)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.log 5 - 1 - η ≤ ε * Real.log (E ε) := by
  have hlim : Tendsto (fun ε : ℝ => (1 - ε) * (Real.log 5 - 1) -
      (2 * Real.log 5 + 1 + Real.log 4) * ε) (𝓝[>] 0) (𝓝 (Real.log 5 - 1)) := by
    have : Tendsto (fun ε : ℝ => (1 - ε) * (Real.log 5 - 1) -
        (2 * Real.log 5 + 1 + Real.log 4) * ε) (𝓝 0) (𝓝 (Real.log 5 - 1)) := by
      have hc : Continuous (fun ε : ℝ => (1 - ε) * (Real.log 5 - 1) -
          (2 * Real.log 5 + 1 + Real.log 4) * ε) := by fun_prop
      convert hc.tendsto 0 using 2; simp
    exact this.mono_left nhdsWithin_le_nhds
  have hev := hlim.eventually (Ioi_mem_nhds (show Real.log 5 - 1 - η < Real.log 5 - 1 by linarith))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 4 :=
    (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hE, hev, hsmall, hpos] with ε ⟨t, ht, htE⟩ h1 h2 h3
  have hb := ustar_log_bound h3 h2 ht
  have ht2 : 0 < t 2 := by
    have := ustar_product h3 h2 ht
    have hN : 4 ≤ ⌊1 / ε⌋₊ := Nat.le_floor (by
      rw [le_div_iff₀ h3]; push_cast; linarith)
    have : (0 : ℝ) < (5 * ε) ^ (⌊1 / ε⌋₊ - 2) * ((⌊1 / ε⌋₊ - 1).factorial : ℝ) / 4 := by
      have : (0 : ℝ) < (⌊1 / ε⌋₊ - 1).factorial := by exact_mod_cast (⌊1 / ε⌋₊ - 1).factorial_pos
      positivity
    linarith
  have hl : Real.log (t 2) ≤ Real.log (E ε) := Real.log_le_log ht2 htE
  nlinarith [mul_le_mul_of_nonneg_left hl h3.le]

end ACR.Cycle
