import ACRLifetime.PoissonG

/-!
# The stochastic model of the minimal network (Theorem 7.1 of arXiv:2612.01996)

On the class `A + B = T` the copy number `b` of `B` is a birth–death chain on `{0, …, T}` with
birth rates `λ_b = (T - b)(ε μ₁ + κ₂ b)` (from `A → B` and `A + B → 2B`) and death rates
`ν_b = b (κ₁ + ε μ₂ (b - 1))` (from `B → A` and `2B → A + B`). Its stationary distribution is
given by detailed balance, `π(b+1)/π(b) = λ_b/ν_{b+1}`.
-/

open Finset Filter Topology Real

namespace ACR.Stoch

/-- Rate constants `κ₁, κ₂` of the original network and weights `μ₁, μ₂` of the completion. -/
structure Par where
  κ₁ : ℝ
  κ₂ : ℝ
  μ₁ : ℝ
  μ₂ : ℝ

/-- Positivity of the rate constants. -/
structure Par.Pos (p : Par) : Prop where
  k1 : 0 < p.κ₁
  k2 : 0 < p.κ₂
  m1 : 0 < p.μ₁
  m2 : 0 < p.μ₂

section Chain

variable (p : Par) (T : ℕ) (ε : ℝ)

/-- Birth rate `b → b + 1`. -/
def lam (b : ℕ) : ℝ := ((T : ℝ) - b) * (ε * p.μ₁ + p.κ₂ * b)
/-- Death rate `b → b - 1`. -/
def nu (b : ℕ) : ℝ := (b : ℝ) * (p.κ₁ + ε * p.μ₂ * ((b : ℝ) - 1))

/-- The stochastic mass-action propensities of the four reactions give these rates:
`A → B` at `ε μ₁ a`, `A + B → 2B` at `κ₂ a b`, `B → A` at `κ₁ b`, `2B → A + B` at
`ε μ₂ b (b - 1)`, with `a = T - b`. -/
lemma lam_eq (b : ℕ) : lam p T ε b =
    ε * p.μ₁ * ((T : ℝ) - b) + p.κ₂ * ((T : ℝ) - b) * b := by unfold lam; ring
omit T in
lemma nu_eq (b : ℕ) : nu p ε b = p.κ₁ * b + ε * p.μ₂ * (b * ((b : ℝ) - 1)) := by
  unfold nu; ring

/-- Unnormalized stationary weights `w(b) = Π_{j<b} λ_j / ν_{j+1}`. -/
noncomputable def w (b : ℕ) : ℝ :=
  ∏ j ∈ range b, lam p T ε j / nu p ε (j + 1)

/-- Normalizing constant. -/
noncomputable def Z : ℝ := ∑ b ∈ range (T + 1), w p T ε b

/-- The stationary distribution `π_{T,ε}` of `b` on `{0, …, T}`. -/
noncomputable def pst (b : ℕ) : ℝ := w p T ε b / Z p T ε

end Chain

variable {p : Par} (hc : p.Pos) {T : ℕ} {ε : ℝ}
include hc

lemma lam_pos (he : 0 < ε) {b : ℕ} (hb : b < T) : 0 < lam p T ε b := by
  have := hc.m1; have := hc.k2
  have : (b : ℝ) < T := by exact_mod_cast hb
  unfold lam; apply mul_pos (by linarith); positivity

lemma nu_pos (he : 0 ≤ ε) {b : ℕ} (hb : 0 < b) : 0 < nu p ε b := by
  have := hc.m2; have := hc.k1
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold nu; apply mul_pos (by positivity)
  have : 0 ≤ ε * p.μ₂ * ((b : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma w_pos (he : 0 < ε) {b : ℕ} (hb : b ≤ T) : 0 < w p T ε b := by
  unfold w
  refine Finset.prod_pos fun j hj => div_pos (lam_pos hc he ?_) (nu_pos hc he.le (by omega))
  simp at hj; omega

lemma Z_pos (he : 0 < ε) : 0 < Z p T ε :=
  Finset.sum_pos (fun b hb => w_pos hc he (by simp at hb; omega)) ⟨0, by simp⟩

/-- Detailed balance: `π(b) λ_b = π(b+1) ν_{b+1}`. -/
lemma detailed_balance (he : 0 < ε) (b : ℕ) :
    pst p T ε b * lam p T ε b =
      pst p T ε (b + 1) * nu p ε (b + 1) := by
  have hn := nu_pos hc he.le (Nat.succ_pos b)
  unfold pst
  rw [w, w, Finset.prod_range_succ]
  field_simp

/-- `π` is a probability distribution on `{0, …, T}`. -/
lemma pst_sum (he : 0 < ε) : ∑ b ∈ range (T + 1), pst p T ε b = 1 := by
  unfold pst; rw [← Finset.sum_div]; exact div_self (Z_pos hc he).ne'

/-- `π` solves the global balance equations `πQ = 0` of the birth–death chain on `{0, …, T}`
(it is the stationary distribution; uniqueness for an irreducible finite chain is standard). -/
lemma pst_stationary (he : 0 < ε) (b : ℕ) (hb : b ≤ T) :
    (if 0 < b then pst p T ε (b - 1) * lam p T ε (b - 1) else 0) +
    (if b < T then pst p T ε (b + 1) * nu p ε (b + 1) else 0) =
    pst p T ε b * ((if b < T then lam p T ε b else 0) +
      (if 0 < b then nu p ε b else 0)) := by
  have db := detailed_balance hc (T := T) he
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have hT : 0 < T ∨ T = 0 := by omega
    rcases hT with hT | hT
    · simp [hT, ← db 0]
    · subst hT; simp
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [hb0, if_true, Nat.add_sub_cancel]
    rw [db c]
    split_ifs with h
    · rw [← db (c + 1)]; ring
    · ring

omit hc in
/-- Probability that `A ∈ J`. -/
noncomputable def PA (p : Par) (T : ℕ) (ε : ℝ) (J : Finset ℕ) : ℝ :=
  ∑ a ∈ J, if a ≤ T then pst p T ε (T - a) else 0

section Formulas

variable (p) in
/-- `a* = κ₁/κ₂`. -/
noncomputable def astar : ℝ := p.κ₁ / p.κ₂
variable (p) in
/-- `θ(s) = (κ₁ + μ₂ s)/κ₂`. -/
noncomputable def θ (s : ℝ) : ℝ := (p.κ₁ + p.μ₂ * s) / p.κ₂
variable (p) in
/-- `C_T = (μ₁/κ₁) (T-1)! (κ₂/κ₁)^{T-1}`. -/
noncomputable def CT (T : ℕ) : ℝ := p.μ₁ / p.κ₁ * (T - 1).factorial * (p.κ₂ / p.κ₁) ^ (T - 1)

variable (p) in
/-- The ratio (7.3): `π(A = a+1)/π(A = a)`. -/
noncomputable def ratio (T : ℕ) (ε : ℝ) (a : ℕ) : ℝ :=
  ((T : ℝ) - a) * (p.κ₁ + ε * p.μ₂ * ((T : ℝ) - a - 1)) /
    (((a : ℝ) + 1) * (ε * p.μ₁ + p.κ₂ * ((T : ℝ) - a - 1)))

variable (p) in
/-- `v(a) = π(A = a)/π(A = 0)`. -/
noncomputable def v (T : ℕ) (ε : ℝ) (a : ℕ) : ℝ := ∏ j ∈ range a, ratio p T ε j

variable (p) in
/-- The correction product in (7.4). -/
noncomputable def corr (T : ℕ) (ε : ℝ) : ℝ :=
  ∏ b ∈ Ico 1 T, (1 + ε * p.μ₁ / (p.κ₂ * b)) / (1 + ε * p.μ₂ * b / p.κ₁)

variable (p) in
/-- `R = π(A = 0)/π(B = 0) = ε C_T · corr`, formula (7.4). -/
noncomputable def R (T : ℕ) (ε : ℝ) : ℝ := ε * CT p T * corr p T ε

lemma w_step (he : 0 < ε) {b : ℕ} (hb : b < T) :
    w p T ε b = w p T ε (b + 1) * ratio p T ε (T - 1 - b) := by
  have hl := lam_pos hc he hb
  have hn := nu_pos hc he.le (Nat.succ_pos b)
  have hcast : ((T - 1 - b : ℕ) : ℝ) = (T : ℝ) - 1 - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [show w p T ε (b + 1) = w p T ε b * (lam p T ε b / nu p ε (b + 1)) by
    rw [w, w, Finset.prod_range_succ], mul_assoc]
  have h1 : lam p T ε b / nu p ε (b + 1) * ratio p T ε (T - 1 - b) = 1 := by
    unfold lam nu ratio at *
    rw [hcast]
    have hd1 : (0 : ℝ) < (T : ℝ) - 1 - b + 1 := by
      have : (b : ℝ) < T := by exact_mod_cast hb
      linarith
    have hd2 : 0 < ε * p.μ₁ + p.κ₂ * ((T : ℝ) - ((T : ℝ) - 1 - b) - 1) := by
      have := hc.m1; have := hc.k2
      have : (0 : ℝ) ≤ b := by positivity
      nlinarith
    rw [div_mul_div_comm, div_eq_one_iff_eq (by
      apply mul_ne_zero hn.ne'
      exact mul_ne_zero hd1.ne' hd2.ne')]
    push_cast; ring
  rw [h1, mul_one]

lemma w_T_formula (he : 0 ≤ ε) (hT : 1 ≤ T) : w p T ε T = R p T ε := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  -- pointwise factorization of `λ_j / ν_{j+1}`
  have hfac : ∀ j ∈ range (n + 1), lam p (n + 1) ε j / nu p ε (j + 1) =
      (((n + 1 : ℕ) : ℝ) - j) / ((j : ℝ) + 1) *
        ((ε * p.μ₁ + p.κ₂ * j) / (p.κ₁ + ε * p.μ₂ * j)) := by
    intro j _
    unfold lam nu; push_cast
    rw [div_mul_div_comm]; congr 1; ring
  rw [w, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  -- the binomial-type factor is `1`
  have hone : ∏ j ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - j) / ((j : ℝ) + 1) = 1 := by
    rw [Finset.prod_div_distrib]
    have : ∏ j ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - j) = ∏ j ∈ range (n + 1), ((j : ℝ) + 1) := by
      rw [← Finset.prod_range_reflect (fun j : ℕ => ((j : ℝ) + 1))]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp at hj
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, div_self (Finset.prod_pos fun j _ => by positivity).ne']
  rw [hone, one_mul, Finset.prod_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  unfold R CT corr
  simp only [Nat.add_sub_cancel]
  rw [Finset.prod_Ico_eq_prod_range, show n + 1 - 1 = n by omega]
  rw [show ((n.factorial : ℕ) : ℝ) = ∏ j ∈ range n, ((j : ℝ) + 1) by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl]
  rw [show (p.κ₂ / p.κ₁) ^ n = ∏ _j ∈ range n, (p.κ₂ / p.κ₁) by
    rw [Finset.prod_const, Finset.card_range]]
  have hpt : ∀ j ∈ range n, (ε * p.μ₁ + p.κ₂ * ((j + 1 : ℕ) : ℝ)) /
      (p.κ₁ + ε * p.μ₂ * ((j + 1 : ℕ) : ℝ)) =
      ((j : ℝ) + 1) * (p.κ₂ / p.κ₁) * ((1 + ε * p.μ₁ / (p.κ₂ * ((1 + j : ℕ) : ℝ))) /
        (1 + ε * p.μ₂ * ((1 + j : ℕ) : ℝ) / p.κ₁)) := by
    intro j _
    push_cast
    have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : 0 < p.κ₁ + ε * p.μ₂ * ((j : ℝ) + 1) := by positivity
    have h3 : 0 < 1 + ε * p.μ₂ * (1 + (j : ℝ)) / p.κ₁ := by positivity
    field_simp; ring
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- `Z = 1 + R Σ_{a<T} v(a)`, and the weights are `w(T - a) = R v(a)`. -/
lemma w_reflect (he : 0 < ε) (hT : 1 ≤ T) :
    ∀ a, a ≤ T → w p T ε (T - a) = R p T ε * v p T ε a := by
  intro a
  induction a with
  | zero => intro _; simp [v, w_T_formula hc he.le hT]
  | succ a ih =>
    intro ha
    have h := w_step hc (T := T) he (b := T - (a + 1)) (by omega)
    rw [show T - (a + 1) + 1 = T - a by omega, show T - 1 - (T - (a + 1)) = a by omega] at h
    rw [h, ih (by omega : a ≤ T), v, v, Finset.prod_range_succ]; ring

end Formulas

section Explicit

variable (p) in
/-- `S = Σ_{a<T} v(a) = Σ_{a<T} π(A = a)/π(A = 0)`. -/
noncomputable def S (T : ℕ) (ε : ℝ) : ℝ := ∑ a ∈ range T, v p T ε a

lemma Z_eq (he : 0 < ε) (hT : 1 ≤ T) : Z p T ε = 1 + R p T ε * S p T ε := by
  unfold Z S
  rw [Finset.sum_range_succ', w]
  simp only [Finset.range_zero, Finset.prod_empty]
  rw [add_comm, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp at ha
  rw [show T - 1 - a + 1 = T - a by omega, w_reflect hc he hT a (by omega)]

lemma pst_zero (he : 0 < ε) (hT : 1 ≤ T) : pst p T ε 0 = 1 / (1 + R p T ε * S p T ε) := by
  rw [pst, Z_eq hc he hT, w]; simp

lemma pst_reflect (he : 0 < ε) (hT : 1 ≤ T) {a : ℕ} (ha : a ≤ T) :
    pst p T ε (T - a) = R p T ε * v p T ε a / (1 + R p T ε * S p T ε) := by
  rw [pst, Z_eq hc he hT, w_reflect hc he hT a ha]

/-- `π(A ∈ J) = R Σ_{a∈J} v(a) / (1 + R S)` when `J ⊆ {0, …, T-1}`. -/
lemma PA_eq (he : 0 < ε) (hT : 1 ≤ T) {J : Finset ℕ} (hJ : ∀ a ∈ J, a < T) :
    PA p T ε J = R p T ε * (∑ a ∈ J, v p T ε a) / (1 + R p T ε * S p T ε) := by
  unfold PA
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [if_pos (hJ a ha).le, pst_reflect hc he hT (hJ a ha).le]

lemma v_pos (he : 0 < ε) {a : ℕ} (ha : a ≤ T) : 0 < v p T ε a := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  unfold v
  refine Finset.prod_pos fun j hj => ?_
  simp at hj
  have h1 : (j : ℝ) + 1 ≤ T := by exact_mod_cast (show j + 1 ≤ T by omega)
  unfold ratio
  apply div_pos
  · apply mul_pos (by linarith)
    have : 0 ≤ (T : ℝ) - j - 1 := by linarith
    positivity
  · have : 0 ≤ (T : ℝ) - j - 1 := by linarith
    positivity

lemma S_ge_one (he : 0 < ε) (hT : 1 ≤ T) : 1 ≤ S p T ε := by
  unfold S
  rw [show T = T - 1 + 1 by omega, Finset.sum_range_succ']
  have : 0 ≤ ∑ a ∈ range (T - 1), v p (T - 1 + 1) ε (a + 1) :=
    Finset.sum_nonneg fun a ha => (v_pos hc he (by simp at ha; omega)).le
  simp [v] at this ⊢; linarith

end Explicit

section Poisson

variable {ι : Type*} {l : Filter ι} {Tf : ι → ℕ} {εf : ι → ℝ} {s : ℝ}

/-- For each fixed `j`, the ratio (7.3) tends to `θ(s)/(j+1)` when `T → ∞` and `ε T → s`. -/
lemma ratio_tendsto (hT : Tendsto Tf l atTop) (hs : Tendsto (fun i => εf i * Tf i) l (𝓝 s))
    (j : ℕ) : Tendsto (fun i => ratio p (Tf i) (εf i) j) l (𝓝 (θ p s / (j + 1))) := by
  have := hc.k2
  have hTr : Tendsto (fun i => ((Tf i : ℕ) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hT
  have hu : Tendsto (fun i => ((Tf i : ℝ))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hTr
  have hε : Tendsto εf l (𝓝 0) := by
    have := hs.mul hu
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hTr.eventually_gt_atTop 0] with i hi
    field_simp
  -- rewrite the ratio in terms of `u = 1/T`, `ε T` and `ε`
  have key : ∀ᶠ i in l, ratio p (Tf i) (εf i) j =
      (1 - j * (Tf i : ℝ)⁻¹) * (p.κ₁ + p.μ₂ * (εf i * Tf i - εf i * (j + 1))) /
        ((j + 1) * (εf i * p.μ₁ * (Tf i : ℝ)⁻¹ + p.κ₂ * (1 - (j + 1) * (Tf i : ℝ)⁻¹))) := by
    filter_upwards [hTr.eventually_gt_atTop 0] with i hi
    unfold ratio
    field_simp
    ring_nf
  have hnum : Tendsto (fun i => (1 - j * (Tf i : ℝ)⁻¹) *
      (p.κ₁ + p.μ₂ * (εf i * Tf i - εf i * (j + 1)))) l
      (𝓝 ((1 - j * 0) * (p.κ₁ + p.μ₂ * (s - 0 * (j + 1))))) :=
    (tendsto_const_nhds.sub (hu.const_mul _)).mul
      (tendsto_const_nhds.add ((hs.sub (hε.mul_const _)).const_mul _))
  have hden : Tendsto (fun i => (j + 1 : ℝ) * (εf i * p.μ₁ * (Tf i : ℝ)⁻¹ +
      p.κ₂ * (1 - (j + 1) * (Tf i : ℝ)⁻¹))) l
      (𝓝 ((j + 1) * (0 * p.μ₁ * 0 + p.κ₂ * (1 - (j + 1) * 0)))) :=
    ((hε.mul_const _).mul hu |>.add ((tendsto_const_nhds.sub (hu.const_mul _)).const_mul _))
      |>.const_mul _
  have hd0 : ((j : ℝ) + 1) * (0 * p.μ₁ * 0 + p.κ₂ * (1 - (j + 1) * 0)) ≠ 0 := by
    simp only [mul_zero, zero_mul, zero_add, sub_zero, mul_one]; positivity
  have := (hnum.div hden hd0).congr' (key.mono fun i h => h.symm)
  convert this using 2
  unfold θ
  simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_add, one_mul]
  field_simp

/-- `v(a) → θ(s)^a / a!`. -/
lemma v_tendsto (hT : Tendsto Tf l atTop) (hs : Tendsto (fun i => εf i * Tf i) l (𝓝 s))
    (a : ℕ) : Tendsto (fun i => v p (Tf i) (εf i) a) l (𝓝 (θ p s ^ a / a.factorial)) := by
  have := tendsto_finset_prod (range a) fun j _ => ratio_tendsto hc hT hs j
  convert this using 2
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl

lemma ratio_pos {T : ℕ} {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : j + 1 ≤ T) : 0 < ratio p T ε j := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have h1 : (j : ℝ) + 1 ≤ T := by exact_mod_cast hj
  have h2 : 0 ≤ (T : ℝ) - j - 1 := by linarith
  unfold ratio
  exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)

/-- The domination `ratio(j) ≤ 2θ(M)/(j+1)` for `j ≤ T - 2` and `0 ≤ εT ≤ M`. -/
lemma ratio_le {T : ℕ} {ε M : ℝ} (he : 0 ≤ ε) (hM : ε * T ≤ M) {j : ℕ} (hj : j + 2 ≤ T) :
    ratio p T ε j ≤ 2 * θ p M / (j + 1) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have hjT : ((j + 2 : ℕ) : ℝ) ≤ T := by exact_mod_cast hj
  push_cast at hjT
  have hx : 1 ≤ (T : ℝ) - j - 1 := by linarith
  have hxT : (T : ℝ) - j - 1 ≤ T := by
    have : (0:ℝ) ≤ j := by positivity
    linarith
  have hMpos : 0 ≤ M := le_trans (by positivity) hM
  unfold ratio θ
  rw [show (T : ℝ) - j = ((T : ℝ) - j - 1) + 1 by ring]
  generalize (T : ℝ) - j - 1 = x at hx hxT ⊢
  simp only [add_sub_cancel_right]
  have hd : 0 < ε * p.μ₁ + p.κ₂ * x := by nlinarith
  rw [show 2 * ((p.κ₁ + p.μ₂ * M) / p.κ₂) / ((j : ℝ) + 1) =
      2 * (p.κ₁ + p.μ₂ * M) / (((j : ℝ) + 1) * p.κ₂) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ε * p.μ₂ * x ≤ p.μ₂ * M := by
    have : ε * x ≤ M := le_trans (mul_le_mul_of_nonneg_left hxT he) hM
    nlinarith
  have h2 : (x + 1) ≤ 2 * x := by linarith
  have h3 : 0 ≤ p.κ₁ + ε * p.μ₂ * x := by
    have : 0 ≤ ε * p.μ₂ * x := mul_nonneg (by positivity) (by linarith)
    linarith
  have h4 : p.κ₂ * x ≤ ε * p.μ₁ + p.κ₂ * x := by nlinarith
  calc (x + 1) * (p.κ₁ + ε * p.μ₂ * x) * (((j : ℝ) + 1) * p.κ₂)
      ≤ (2 * x) * (p.κ₁ + p.μ₂ * M) * (((j : ℝ) + 1) * p.κ₂) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h2 (by linarith) h3 (by linarith)
    _ = 2 * (p.κ₁ + p.μ₂ * M) * (((j : ℝ) + 1) * (p.κ₂ * x)) := by ring
    _ ≤ 2 * (p.κ₁ + p.μ₂ * M) * (((j : ℝ) + 1) * (ε * p.μ₁ + p.κ₂ * x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- `S → e^{θ(s)}` (Tannery's theorem). -/
lemma S_tendsto (hT : Tendsto Tf l atTop) (hs : Tendsto (fun i => εf i * Tf i) l (𝓝 s))
    (hpos : ∀ᶠ i in l, 0 < εf i) :
    Tendsto (fun i => S p (Tf i) (εf i)) l (𝓝 (Real.exp (θ p s))) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  set M := |s| + 1
  set F : ι → ℕ → ℝ := fun i a => if a < Tf i then v p (Tf i) (εf i) a else 0
  have hSF : ∀ i, S p (Tf i) (εf i) = ∑' a, F i a := by
    intro i
    rw [tsum_eq_sum (s := range (Tf i))]
    · exact Finset.sum_congr rfl fun a ha => by simp at ha; simp [F, ha]
    · intro a ha; simp at ha; simp [F, not_lt.2 ha]
  have hlim : ∀ a, Tendsto (fun i => F i a) l (𝓝 (θ p s ^ a / a.factorial)) := by
    intro a
    refine (v_tendsto hc hT hs a).congr' ?_
    filter_upwards [hT.eventually_gt_atTop a] with i hi
    simp [F, hi]
  have hbound : ∀ᶠ i in l, ∀ a, ‖F i a‖ ≤ (2 * θ p M) ^ a / a.factorial := by
    have hM : ∀ᶠ i in l, εf i * Tf i ≤ M := by
      have : s < M := by simp only [M]; have := le_abs_self s; linarith
      exact hs.eventually (ge_mem_nhds this)
    filter_upwards [hM, hpos] with i hi he a
    simp only [F]
    split_ifs with ha
    · have hv := v_pos hc he (T := Tf i) (a := a) ha.le
      rw [Real.norm_eq_abs, abs_of_pos hv]
      calc v p (Tf i) (εf i) a = ∏ j ∈ range a, ratio p (Tf i) (εf i) j := rfl
        _ ≤ ∏ j ∈ range a, 2 * θ p M / ((j : ℝ) + 1) := by
          refine Finset.prod_le_prod (fun j hj => (ratio_pos hc he ?_).le) (fun j hj => ?_)
          · simp at hj; omega
          · simp at hj; exact ratio_le hc he.le hi (by omega)
        _ = (2 * θ p M) ^ a / a.factorial := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
            ← Finset.prod_range_add_one_eq_factorial]
          push_cast; rfl
    · have : 0 ≤ θ p M := by
        unfold θ; have : 0 ≤ M := by simp only [M]; positivity
        positivity
      simp; positivity
  have := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (2 * θ p M))
    hlim hbound
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact this.congr fun i => (hSF i).symm

end Poisson

section Bounds

/-- `exp(-ε μ₂ T² / κ₁) ≤ corr ≤ exp(ε μ₁ T / κ₂)`. -/
lemma corr_bounds {T : ℕ} {ε : ℝ} (he : 0 ≤ ε) :
    Real.exp (-(ε * p.μ₂ * T ^ 2 / p.κ₁)) ≤ corr p T ε ∧
      corr p T ε ≤ Real.exp (ε * p.μ₁ * T / p.κ₂) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have hb1 : ∀ b ∈ Ico 1 T, (1 : ℝ) ≤ b := fun b hb => by
    simp at hb; exact_mod_cast hb.1
  have hnum1 : ∀ b ∈ Ico 1 T, 1 ≤ 1 + ε * p.μ₁ / (p.κ₂ * b) := fun b hb => by
    have := hb1 b hb; have : 0 ≤ ε * p.μ₁ / (p.κ₂ * b) := by positivity
    linarith
  have hden1 : ∀ b ∈ Ico 1 T, 1 ≤ 1 + ε * p.μ₂ * b / p.κ₁ := fun b hb => by
    have := hb1 b hb; have : 0 ≤ ε * p.μ₂ * b / p.κ₁ := by positivity
    linarith
  constructor
  · calc Real.exp (-(ε * p.μ₂ * T ^ 2 / p.κ₁))
        ≤ Real.exp (∑ b ∈ Ico 1 T, -(ε * p.μ₂ * b / p.κ₁)) := by
          apply Real.exp_le_exp.2
          rw [Finset.sum_neg_distrib, neg_le_neg_iff]
          calc ∑ b ∈ Ico 1 T, ε * p.μ₂ * (b : ℝ) / p.κ₁
              ≤ ∑ _b ∈ Ico 1 T, ε * p.μ₂ * (T : ℝ) / p.κ₁ :=
                Finset.sum_le_sum fun b hb => by
                  simp at hb
                  have : (b : ℝ) ≤ T := by exact_mod_cast hb.2.le
                  gcongr
            _ ≤ ε * p.μ₂ * T ^ 2 / p.κ₁ := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                have : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
                have : 0 ≤ ε * p.μ₂ * (T : ℝ) / p.κ₁ := by positivity
                calc ((T - 1 : ℕ) : ℝ) * (ε * p.μ₂ * T / p.κ₁) ≤ T * (ε * p.μ₂ * T / p.κ₁) :=
                      mul_le_mul_of_nonneg_right (by assumption) this
                  _ = ε * p.μ₂ * T ^ 2 / p.κ₁ := by ring
      _ = ∏ b ∈ Ico 1 T, Real.exp (-(ε * p.μ₂ * b / p.κ₁)) := Real.exp_sum _ _
      _ ≤ ∏ b ∈ Ico 1 T, (1 + ε * p.μ₁ / (p.κ₂ * b)) / (1 + ε * p.μ₂ * b / p.κ₁) := by
          refine Finset.prod_le_prod (fun b _ => (Real.exp_pos _).le) fun b hb => ?_
          rw [Real.exp_neg, ← one_div]
          apply div_le_div₀ (by linarith [hnum1 b hb]) (hnum1 b hb) (by linarith [hden1 b hb])
          have := Real.add_one_le_exp (ε * p.μ₂ * b / p.κ₁); linarith
  · calc corr p T ε ≤ ∏ b ∈ Ico 1 T, (1 + ε * p.μ₁ / (p.κ₂ * b)) := by
          refine Finset.prod_le_prod (fun b hb => by
            have := hnum1 b hb; have := hden1 b hb; positivity) fun b hb => ?_
          exact div_le_self (by linarith [hnum1 b hb]) (hden1 b hb)
      _ ≤ ∏ b ∈ Ico 1 T, Real.exp (ε * p.μ₁ / p.κ₂) := by
          refine Finset.prod_le_prod (fun b hb => by linarith [hnum1 b hb]) fun b hb => ?_
          calc 1 + ε * p.μ₁ / (p.κ₂ * b) ≤ 1 + ε * p.μ₁ / p.κ₂ := by
                have := hb1 b hb
                gcongr
                nlinarith
            _ ≤ Real.exp (ε * p.μ₁ / p.κ₂) := by
                have := Real.add_one_le_exp (ε * p.μ₁ / p.κ₂); linarith
      _ = Real.exp (ε * p.μ₁ / p.κ₂) ^ (T - 1) := by
          rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ Real.exp (ε * p.μ₁ * T / p.κ₂) := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.2
          have : ((T - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
          have : 0 ≤ ε * p.μ₁ / p.κ₂ := by positivity
          calc ((T - 1 : ℕ) : ℝ) * (ε * p.μ₁ / p.κ₂) ≤ T * (ε * p.μ₁ / p.κ₂) :=
                mul_le_mul_of_nonneg_right (by assumption) this
            _ = ε * p.μ₁ * T / p.κ₂ := by ring

lemma CT_pos (T : ℕ) : 0 < CT p T := by
  have := hc.k1; have := hc.k2; have := hc.m1
  unfold CT; positivity

/-- `C_T` grows faster than any exponential: `K^T C_T / T² → ∞` for every `K > 0`. -/
lemma CT_superexp {K : ℝ} (hK : 0 < K) :
    Tendsto (fun T : ℕ => K ^ T * CT p T / (T : ℝ) ^ 2) atTop atTop := by
  have := hc.k1; have := hc.k2; have := hc.m1
  set f : ℕ → ℝ := fun T => K ^ T * CT p T / (T : ℝ) ^ 2
  -- choose `N` with `K (κ₂/κ₁) N / 4 ≥ 2`
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * p.κ₁ / (K * p.κ₂))
  set N' := N + 1
  have step : ∀ n, 2 * f (N' + n) ≤ f (N' + n + 1) := by
    intro n
    set T := N' + n
    have hT1 : (1 : ℝ) ≤ T := by simp only [T, N']; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hTN : (N : ℝ) + 1 ≤ T := by simp only [T, N']; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hfac : ((T + 1 - 1).factorial : ℝ) = T * ((T - 1).factorial : ℝ) := by
      rw [show T + 1 - 1 = (T - 1) + 1 by omega, Nat.factorial_succ]
      push_cast [show T - 1 + 1 = T by omega]; ring
    have hpow : (p.κ₂ / p.κ₁) ^ (T + 1 - 1) = (p.κ₂ / p.κ₁) * (p.κ₂ / p.κ₁) ^ (T - 1) := by
      rw [show T + 1 - 1 = (T - 1) + 1 by omega, pow_succ]; ring
    have hT0 : (0 : ℝ) < T := by linarith
    set A := K ^ T * (p.μ₁ / p.κ₁ * ((T - 1).factorial : ℝ) * (p.κ₂ / p.κ₁) ^ (T - 1))
    have hA : 0 < A := by positivity
    have e2 : f T = A / (T : ℝ) ^ 2 := by simp only [f, CT, A]
    have e1 : f (T + 1) = A * (K * (p.κ₂ / p.κ₁) * T) / ((T : ℝ) + 1) ^ 2 := by
      simp only [f, CT, A]; rw [hfac, hpow]; push_cast; ring
    have key : 2 * ((T : ℝ) + 1) ^ 2 ≤ K * (p.κ₂ / p.κ₁) * T * T ^ 2 := by
      have h1 : 8 * p.κ₁ / (K * p.κ₂) ≤ T := by linarith
      have h2 : 8 ≤ K * (p.κ₂ / p.κ₁) * T := by
        have : K * (p.κ₂ / p.κ₁) * T = (T * (K * p.κ₂)) / p.κ₁ := by field_simp
        rw [this, le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at h1; linarith
      nlinarith
    rw [show N' + n + 1 = T + 1 from rfl, e1, e2]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left key hA.le
    nlinarith
  have hg := tendsto_atTop_of_geom_le (v := fun n => f (N' + n)) (c := 2)
    (by simp only [f]; have := CT_pos hc (N' + 0); positivity) (by norm_num) step
  rw [← Filter.tendsto_add_atTop_iff_nat N']
  refine hg.congr fun n => ?_
  simp only [add_comm]

end Bounds

section Limits

variable (p) in
/-- `Σ_{a∈J} θ^a/a!`. -/
noncomputable def PJ (J : Finset ℕ) (t : ℝ) : ℝ := ∑ a ∈ J, t ^ a / a.factorial

variable (p) in
/-- `H(s) = P(Pois(θ(s)) ∈ J)`. -/
noncomputable def H (J : Finset ℕ) (s : ℝ) : ℝ := Real.exp (-θ p s) * PJ J (θ p s)

omit hc in
lemma θ_zero : θ p 0 = astar p := by simp [θ, astar]

variable {ι : Type*} {l : Filter ι} {Tf : ι → ℕ} {εf : ι → ℝ}

lemma SJ_tendsto {s : ℝ} (J : Finset ℕ) (hT : Tendsto Tf l atTop)
    (hs : Tendsto (fun i => εf i * Tf i) l (𝓝 s)) :
    Tendsto (fun i => ∑ a ∈ J, v p (Tf i) (εf i) a) l (𝓝 (PJ J (θ p s))) :=
  tendsto_finset_sum J fun a _ => v_tendsto hc hT hs a

omit hc in
lemma eventually_J_lt (J : Finset ℕ) (hT : Tendsto Tf l atTop) :
    ∀ᶠ i in l, ∀ a ∈ J, a < Tf i := by
  have : ∀ᶠ i in l, J.sup id < Tf i := hT.eventually_gt_atTop _
  filter_upwards [this] with i hi a ha
  exact lt_of_le_of_lt (Finset.le_sup (f := id) ha) hi

/-- **Theorem 7.1(b)(i).** If `T → ∞` and `ε C_T → u ∈ [0, ∞)`, then
`π(B = 0) → 1/(1 + u e^{a*})` and `π(A ∈ J) → H(0) u e^{a*}/(1 + u e^{a*})`. -/
theorem limit_i (J : Finset ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hT : Tendsto Tf l atTop)
    (hpos : ∀ᶠ i in l, 0 < εf i) (hu : Tendsto (fun i => εf i * CT p (Tf i)) l (𝓝 u)) :
    Tendsto (fun i => pst p (Tf i) (εf i) 0) l (𝓝 (1 / (1 + u * Real.exp (astar p)))) ∧
    Tendsto (fun i => PA p (Tf i) (εf i) J) l
      (𝓝 (H p J 0 * (u * Real.exp (astar p)) / (1 + u * Real.exp (astar p)))) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have hT1 : ∀ᶠ i in l, 1 ≤ Tf i := hT.eventually_ge_atTop 1
  -- `ε T² → 0`
  have hCT : Tendsto (fun i => ((Tf i : ℝ)) ^ 2 / CT p (Tf i)) l (𝓝 0) := by
    have := (CT_superexp hc one_pos).comp hT
    have h2 := this.inv_tendsto_atTop
    refine h2.congr' (Eventually.of_forall fun i => ?_)
    simp [Function.comp]
  have hεT2 : Tendsto (fun i => εf i * (Tf i : ℝ) ^ 2) l (𝓝 0) := by
    have := hu.mul hCT
    rw [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun i => ?_)
    have := CT_pos hc (Tf i)
    field_simp
  have hεT : Tendsto (fun i => εf i * Tf i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hεT2
    · filter_upwards [hpos] with i he; positivity
    · filter_upwards [hpos, hT1] with i he h1
      have : (1 : ℝ) ≤ Tf i := by exact_mod_cast h1
      nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0:ℝ) ≤ Tf i))
        (by linarith : (0:ℝ) ≤ (Tf i : ℝ) - 1)]
  -- `corr → 1`
  have hcorr : Tendsto (fun i => corr p (Tf i) (εf i)) l (𝓝 1) := by
    have hlo : Tendsto (fun i => Real.exp (-(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁))) l (𝓝 1) := by
      have : Tendsto (fun i => -(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁)) l (𝓝 0) := by
        have := (hεT2.mul_const (p.μ₂ / p.κ₁)).neg
        simp only [zero_mul, neg_zero] at this
        refine this.congr' (Eventually.of_forall fun i => ?_); ring
      simpa using (Real.continuous_exp.tendsto 0).comp this
    have hhi : Tendsto (fun i => Real.exp (εf i * p.μ₁ * Tf i / p.κ₂)) l (𝓝 1) := by
      have : Tendsto (fun i => εf i * p.μ₁ * Tf i / p.κ₂) l (𝓝 0) := by
        have := hεT.mul_const (p.μ₁ / p.κ₂)
        rw [zero_mul] at this
        refine this.congr' (Eventually.of_forall fun i => ?_); ring
      simpa using (Real.continuous_exp.tendsto 0).comp this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hpos] with i he; exact (corr_bounds hc he.le).1
    · filter_upwards [hpos] with i he; exact (corr_bounds hc he.le).2
  have hR : Tendsto (fun i => R p (Tf i) (εf i)) l (𝓝 u) := by
    simpa [R] using hu.mul hcorr
  have hS := S_tendsto hc hT hεT hpos
  have hSJ := SJ_tendsto hc J hT hεT
  rw [θ_zero] at hS hSJ
  have hden : 1 + u * Real.exp (astar p) ≠ 0 := by positivity
  constructor
  · have := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add (hR.mul hS)) hden
    refine this.congr' ?_
    filter_upwards [hpos, hT1] with i he h1
    rw [pst_zero hc he h1]; rfl
  · have := (hR.mul hSJ).div (tendsto_const_nhds.add (hR.mul hS)) hden
    convert this.congr' ?_ using 2
    · unfold H; rw [θ_zero, PJ]
      field_simp
      rw [Real.exp_neg]; field_simp
    · filter_upwards [hpos, hT1, eventually_J_lt J hT] with i he h1 hJ
      rw [PA_eq hc he h1 hJ]; rfl

/-- **Theorem 7.1(b)(ii).** If `T → ∞` and `ε T → s ∈ [0, ∞)`, and either `s > 0` or
`ε C_T → ∞`, then `π(B = 0) → 0` and `π(A ∈ J) → H(s)`. -/
theorem limit_ii (J : Finset ℕ) {s : ℝ} (hT : Tendsto Tf l atTop)
    (hpos : ∀ᶠ i in l, 0 < εf i) (hs : Tendsto (fun i => εf i * Tf i) l (𝓝 s))
    (hcase : 0 < s ∨ Tendsto (fun i => εf i * CT p (Tf i)) l atTop) :
    Tendsto (fun i => pst p (Tf i) (εf i) 0) l (𝓝 0) ∧
    Tendsto (fun i => PA p (Tf i) (εf i) J) l (𝓝 (H p J s)) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have hT1 : ∀ᶠ i in l, 1 ≤ Tf i := hT.eventually_ge_atTop 1
  set M := s + 1
  have hM : ∀ᶠ i in l, εf i * Tf i ≤ M := hs.eventually (ge_mem_nhds (by linarith))
  -- `ε C_T → ∞`
  have hεC : Tendsto (fun i => εf i * CT p (Tf i)) l atTop := by
    rcases hcase with hs' | h
    · have hC : Tendsto (fun i => CT p (Tf i) / Tf i) l atTop := by
        have := (CT_superexp hc one_pos).comp hT
        refine tendsto_atTop_mono' l ?_ this
        filter_upwards [hT1] with i h1
        have : (1 : ℝ) ≤ Tf i := by exact_mod_cast h1
        have hC := CT_pos hc (Tf i)
        simp only [Function.comp, one_pow, one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hC.le (by linarith : (0:ℝ) ≤ Tf i))
          (by linarith : (0:ℝ) ≤ (Tf i : ℝ) - 1)]
      refine (Tendsto.pos_mul_atTop hs' hs hC).congr' ?_
      filter_upwards [hT1] with i h1
      have : (0 : ℝ) < Tf i := by exact_mod_cast h1
      field_simp
    · exact h
  -- `R → ∞`
  have hRinf : Tendsto (fun i => R p (Tf i) (εf i)) l atTop := by
    set K := Real.exp (-(p.μ₂ * M / p.κ₁))
    have hK : Tendsto (fun i => K ^ (Tf i) * CT p (Tf i) / (Tf i : ℝ) ^ 2) l atTop :=
      (CT_superexp hc (Real.exp_pos _)).comp hT
    have hA : Tendsto (fun i => εf i * CT p (Tf i) * Real.exp (-(p.μ₂ / p.κ₁))) l atTop :=
      hεC.atTop_mul_const (Real.exp_pos _)
    rw [tendsto_atTop]
    intro b
    filter_upwards [hK.eventually_ge_atTop b, hA.eventually_ge_atTop b, hpos, hT1, hM]
      with i hKi hAi he h1 hMi
    have hT0 : (1 : ℝ) ≤ Tf i := by exact_mod_cast h1
    have hC := CT_pos hc (Tf i)
    have hlow := (corr_bounds hc (T := Tf i) he.le).1
    have hR : εf i * CT p (Tf i) * Real.exp (-(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁)) ≤
        R p (Tf i) (εf i) := by
      unfold R; exact mul_le_mul_of_nonneg_left hlow (by positivity)
    by_cases hsm : εf i * (Tf i : ℝ) ^ 2 ≤ 1
    · refine le_trans hAi (le_trans ?_ hR)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hc.k1]
      nlinarith
    · push_neg at hsm
      refine le_trans hKi (le_trans ?_ hR)
      have hKT : K ^ (Tf i) = Real.exp (-(p.μ₂ * M * Tf i / p.κ₁)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hKT]
      have hε2 : 1 / (Tf i : ℝ) ^ 2 ≤ εf i := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hexp : Real.exp (-(p.μ₂ * M * Tf i / p.κ₁)) ≤
          Real.exp (-(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁)) := by
        apply Real.exp_le_exp.2
        rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hc.k1]
        have : εf i * (Tf i : ℝ) ^ 2 ≤ M * Tf i := by nlinarith
        nlinarith
      calc Real.exp (-(p.μ₂ * M * Tf i / p.κ₁)) * CT p (Tf i) / (Tf i : ℝ) ^ 2
          = 1 / (Tf i : ℝ) ^ 2 * CT p (Tf i) * Real.exp (-(p.μ₂ * M * Tf i / p.κ₁)) := by ring
        _ ≤ εf i * CT p (Tf i) * Real.exp (-(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hε2 hC.le) hexp (Real.exp_pos _).le
            (by positivity)
  have hS := S_tendsto hc hT hs hpos
  have hSJ := SJ_tendsto hc J hT hs
  have hRinv : Tendsto (fun i => (R p (Tf i) (εf i))⁻¹) l (𝓝 0) := hRinf.inv_tendsto_atTop
  constructor
  · refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left l 1
      hRinf))
    · filter_upwards [hpos, hT1] with i he h1
      rw [pst_zero hc he h1]
      have := S_ge_one hc he h1
      have : 0 ≤ R p (Tf i) (εf i) := by
        unfold R; have := CT_pos hc (Tf i); have := (corr_bounds hc (T := Tf i) he.le).1
        have := Real.exp_pos (-(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁))
        have : 0 < corr p (Tf i) (εf i) := by linarith
        positivity
      positivity
    · filter_upwards [hpos, hT1] with i he h1
      rw [pst_zero hc he h1]
      have hS1 := S_ge_one hc he h1
      have hR0 : 0 ≤ R p (Tf i) (εf i) := by
        unfold R; have := CT_pos hc (Tf i); have := (corr_bounds hc (T := Tf i) he.le).1
        have := Real.exp_pos (-(εf i * p.μ₂ * (Tf i : ℝ) ^ 2 / p.κ₁))
        have : 0 < corr p (Tf i) (εf i) := by linarith
        positivity
      simp only [Function.comp, one_div]
      apply inv_anti₀ (by positivity)
      nlinarith
  · have hden : 0 + Real.exp (θ p s) ≠ 0 := by positivity
    have := hSJ.div (hRinv.add hS) hden
    convert this.congr' ?_ using 2
    · unfold H; rw [zero_add, Real.exp_neg]; field_simp
    · filter_upwards [hpos, hT1, eventually_J_lt J hT, hRinf.eventually_gt_atTop 0]
        with i he h1 hJ hR0
      rw [PA_eq hc he h1 hJ]
      simp only [Pi.div_apply]
      have hS1 := S_ge_one hc he h1
      field_simp

lemma pst_nonneg (he : 0 < ε) (b : ℕ) (hb : b ≤ T) : 0 ≤ pst p T ε b :=
  div_nonneg (w_pos hc he hb).le (Z_pos hc he).le

lemma pst_le_one (he : 0 < ε) (b : ℕ) (hb : b ≤ T) : pst p T ε b ≤ 1 := by
  rw [← pst_sum hc he (T := T)]
  exact Finset.single_le_sum (f := pst p T ε) (fun c hc' => pst_nonneg hc he c
    (by simp at hc'; omega)) (by simp; omega)

/-- Lower bound on the ratio for `T ≥ 2(j+1)`: `ratio(j) ≥ c_j · min(εT, T²)`. -/
lemma ratio_ge {T : ℕ} {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : 2 * (j + 1) ≤ T) :
    p.μ₂ / (8 * (j + 1) * max p.μ₁ p.κ₂) * min (ε * T) ((T : ℝ) ^ 2) ≤ ratio p T ε j := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have hjT : 2 * ((j : ℝ) + 1) ≤ T := by exact_mod_cast hj
  set K := max p.μ₁ p.κ₂
  have hK : 0 < K := lt_max_of_lt_left hc.m1
  have hT0 : (0 : ℝ) < T := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hx : (T : ℝ) / 2 ≤ (T : ℝ) - j - 1 := by linarith
  have hx' : (T : ℝ) - j - 1 ≤ T := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  -- `ratio ≥ ε μ₂ T² / (4 (j+1) K (ε + T))`
  have hnum : ε * p.μ₂ * (T : ℝ) ^ 2 / 4 ≤
      ((T : ℝ) - j) * (p.κ₁ + ε * p.μ₂ * ((T : ℝ) - j - 1)) := by
    have h1 : (T : ℝ) / 2 ≤ (T : ℝ) - j := by linarith
    have h2 : ε * p.μ₂ * ((T : ℝ) / 2) ≤ p.κ₁ + ε * p.μ₂ * ((T : ℝ) - j - 1) := by
      have : ε * p.μ₂ * ((T : ℝ) / 2) ≤ ε * p.μ₂ * ((T : ℝ) - j - 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      linarith
    calc ε * p.μ₂ * (T : ℝ) ^ 2 / 4 = ((T : ℝ) / 2) * (ε * p.μ₂ * ((T : ℝ) / 2)) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by linarith)
  have hden : (((j : ℝ) + 1) * (ε * p.μ₁ + p.κ₂ * ((T : ℝ) - j - 1))) ≤
      ((j : ℝ) + 1) * K * (ε + T) := by
    have : ε * p.μ₁ + p.κ₂ * ((T : ℝ) - j - 1) ≤ K * (ε + T) := by
      have h1 : ε * p.μ₁ ≤ ε * K := mul_le_mul_of_nonneg_left (le_max_left _ _) he.le
      have h2 : p.κ₂ * ((T : ℝ) - j - 1) ≤ K * T :=
        mul_le_mul (le_max_right _ _) hx' (by linarith) hK.le
      linarith
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hdpos : 0 < ((j : ℝ) + 1) * (ε * p.μ₁ + p.κ₂ * ((T : ℝ) - j - 1)) := by
    have : 0 ≤ (T : ℝ) - j - 1 := by linarith
    positivity
  have hmin : min (ε * T) ((T : ℝ) ^ 2) ≤ 2 * (ε * (T : ℝ) ^ 2) / (ε + T) := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total ε T with h | h
    · calc min (ε * T) ((T : ℝ) ^ 2) * (ε + T) ≤ ε * T * (ε + T) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ 2 * (ε * T ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos he hT0))]
    · calc min (ε * T) ((T : ℝ) ^ 2) * (ε + T) ≤ (T : ℝ) ^ 2 * (ε + T) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ 2 * (ε * T ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (T : ℝ))]
  calc p.μ₂ / (8 * (j + 1) * K) * min (ε * T) ((T : ℝ) ^ 2)
      ≤ p.μ₂ / (8 * (j + 1) * K) * (2 * (ε * (T : ℝ) ^ 2) / (ε + T)) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = (ε * p.μ₂ * (T : ℝ) ^ 2 / 4) / (((j : ℝ) + 1) * K * (ε + T)) := by
        field_simp; ring
    _ ≤ ((T : ℝ) - j) * (p.κ₁ + ε * p.μ₂ * ((T : ℝ) - j - 1)) /
          (((j : ℝ) + 1) * (ε * p.μ₁ + p.κ₂ * ((T : ℝ) - j - 1))) :=
        div_le_div₀ (le_trans (by positivity) hnum) hnum hdpos hden

/-- **Theorem 7.1(b)(iii).** If `T → ∞` and `ε T → ∞`, then `π(A ∈ J) → 0`. -/
theorem limit_iii (J : Finset ℕ) (hT : Tendsto Tf l atTop) (hpos : ∀ᶠ i in l, 0 < εf i)
    (hs : Tendsto (fun i => εf i * Tf i) l atTop) :
    Tendsto (fun i => PA p (Tf i) (εf i) J) l (𝓝 0) := by
  classical
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  set U := J.sup id
  have hT1 : ∀ᶠ i in l, 1 ≤ Tf i := hT.eventually_ge_atTop 1
  have hTr : Tendsto (fun i => ((Tf i : ℕ) : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hT
  have hT2 : Tendsto (fun i => ((Tf i : ℝ)) ^ 2) l atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hTr
  -- every ratio with `j ≤ U` tends to `∞`
  have hrat : ∀ j, Tendsto (fun i => ratio p (Tf i) (εf i) j) l atTop := by
    intro j
    have hmin : Tendsto (fun i => min (εf i * Tf i) ((Tf i : ℝ) ^ 2)) l atTop :=
      tendsto_atTop.2 fun b => ((hs.eventually_ge_atTop b).and (hT2.eventually_ge_atTop b)).mono
        fun i h => le_min h.1 h.2
    have hc' : 0 < p.μ₂ / (8 * (j + 1) * max p.μ₁ p.κ₂) := by
      have : 0 < max p.μ₁ p.κ₂ := lt_max_of_lt_left hc.m1
      positivity
    refine tendsto_atTop_mono' l ?_ (hmin.const_mul_atTop hc')
    filter_upwards [hpos, hT.eventually_ge_atTop (2 * (j + 1))] with i he hj
    exact ratio_ge hc he hj
  -- the product `Π_{j ∈ [a, U]} ratio j → ∞`
  have hprod' : ∀ a n, Tendsto (fun i => ∏ j ∈ Ico a (a + n + 1), ratio p (Tf i) (εf i) j) l
      atTop := by
    intro a n
    induction n with
    | zero => simpa using hrat a
    | succ n ih =>
      refine (ih.atTop_mul_atTop₀ (hrat (a + n + 1))).congr' (Eventually.of_forall fun i => ?_)
      show _ = ∏ j ∈ Ico a (a + n + 1 + 1), ratio p (Tf i) (εf i) j
      exact (Finset.prod_Ico_succ_top (by omega : a ≤ a + n + 1) _).symm
  have hprod : ∀ a, a ≤ U → Tendsto (fun i => ∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j) l
      atTop := by
    intro a ha
    have := hprod' a (U - a)
    rwa [show a + (U - a) + 1 = U + 1 by omega] at this
  -- bound each term
  have hterm : ∀ a ∈ J, Tendsto (fun i => (∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j)⁻¹) l
      (𝓝 0) := fun a ha => (hprod a (Finset.le_sup (f := id) ha)).inv_tendsto_atTop
  have hsum := tendsto_finset_sum J hterm
  simp only [Finset.sum_const_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [hpos] with i he
    unfold PA
    exact Finset.sum_nonneg fun a _ => by
      split_ifs with h
      · exact pst_nonneg hc he _ (by omega)
      · exact le_rfl
  · filter_upwards [hpos, hT1, hT.eventually_gt_atTop (U + 1)] with i he hTi hU
    unfold PA
    refine Finset.sum_le_sum fun a ha => ?_
    have haU : a ≤ U := Finset.le_sup (f := id) ha
    rw [if_pos (by omega)]
    -- `π(A = a) ≤ π(A = a)/π(A = U+1) = 1/Π`
    have h1 := pst_reflect hc he hTi (a := a) (by omega)
    have h2 := pst_reflect hc he hTi (a := U + 1) (by omega)
    have hvU : v p (Tf i) (εf i) (U + 1) =
        v p (Tf i) (εf i) a * ∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j := by
      unfold v
      rw [← Finset.prod_range_mul_prod_Ico _ (by omega : a ≤ U + 1)]
    have hle1 := pst_le_one hc he (T := Tf i) (Tf i - (U + 1)) (by omega)
    have hva := v_pos hc he (T := Tf i) (a := a) (by omega)
    have hP : 0 < ∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j :=
      Finset.prod_pos fun j hj => ratio_pos hc he (by simp at hj; omega)
    have hpa : 0 ≤ pst p (Tf i) (εf i) (Tf i - a) := pst_nonneg hc he _ (by omega)
    have key : pst p (Tf i) (εf i) (Tf i - a) =
        pst p (Tf i) (εf i) (Tf i - (U + 1)) * (∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j)⁻¹ := by
      rw [h1, h2, hvU]; field_simp
    rw [key]
    calc pst p (Tf i) (εf i) (Tf i - (U + 1)) * (∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j)⁻¹
        ≤ 1 * (∏ j ∈ Ico a (U + 1), ratio p (Tf i) (εf i) j)⁻¹ :=
          mul_le_mul_of_nonneg_right hle1 (inv_nonneg.2 hP.le)
      _ = _ := one_mul _

lemma v_le {T : ℕ} {ε M : ℝ} (he : 0 < ε) (hM : ε * T ≤ M) {a : ℕ} (ha : a < T) :
    v p T ε a ≤ (2 * θ p M) ^ a / a.factorial := by
  calc v p T ε a = ∏ j ∈ range a, ratio p T ε j := rfl
    _ ≤ ∏ j ∈ range a, 2 * θ p M / ((j : ℝ) + 1) := by
      refine Finset.prod_le_prod (fun j hj => (ratio_pos hc he ?_).le) (fun j hj => ?_)
      · simp at hj; omega
      · simp at hj; exact ratio_le hc he.le hM (by omega)
    _ = (2 * θ p M) ^ a / a.factorial := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        ← Finset.prod_range_add_one_eq_factorial]
      push_cast; rfl

/-- **Theorem 7.1(a).** For fixed `T ≥ 1`, `π_{T,ε}(B = 0) → 1` as `ε ↓ 0`. -/
theorem limit_a (hT : 1 ≤ T) :
    Tendsto (fun ε => pst p T ε 0) (𝓝[>] 0) (𝓝 1) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have hθ : 0 ≤ θ p T := by unfold θ; positivity
  set B := CT p T * Real.exp (p.μ₁ * T / p.κ₂) * (T * Real.exp (2 * θ p T))
  have hB : 0 ≤ B := by have := CT_pos hc T; positivity
  have hRS : Tendsto (fun ε => R p T ε * S p T ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by
      have : Tendsto (fun ε : ℝ => ε * B) (𝓝[>] 0) (𝓝 (0 * B)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using this)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      have he : 0 < ε := he
      have := S_ge_one hc he hT
      have hlow := (corr_bounds hc (T := T) he.le).1
      have : 0 < corr p T ε := lt_of_lt_of_le (Real.exp_pos _) hlow
      have := CT_pos hc T
      unfold R; positivity
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
        with ε he he1
      have he : 0 < ε := he
      have hcorr := (corr_bounds hc (T := T) he.le).2
      have hcorr' : corr p T ε ≤ Real.exp (p.μ₁ * T / p.κ₂) := by
        refine hcorr.trans (Real.exp_le_exp.2 ?_)
        rw [div_le_div_iff_of_pos_right hc.k2]
        have : 0 ≤ p.μ₁ * T := by positivity
        nlinarith [he1.2]
      have hS : S p T ε ≤ T * Real.exp (2 * θ p T) := by
        unfold S
        calc ∑ a ∈ range T, v p T ε a ≤ ∑ _a ∈ range T, Real.exp (2 * θ p T) := by
              refine Finset.sum_le_sum fun a ha => ?_
              simp at ha
              have hM : ε * T ≤ T := by
                have : (0 : ℝ) ≤ T := by positivity
                nlinarith [he1.2]
              exact (v_le hc he hM ha).trans (Real.pow_div_factorial_le_exp _ (by positivity) a)
          _ = T * Real.exp (2 * θ p T) := by simp
      have hlow := (corr_bounds hc (T := T) he.le).1
      have hcp : 0 < corr p T ε := lt_of_lt_of_le (Real.exp_pos _) hlow
      have hC := CT_pos hc T
      have hS1 := S_ge_one hc he hT
      unfold R
      calc ε * CT p T * corr p T ε * S p T ε
          ≤ ε * CT p T * Real.exp (p.μ₁ * T / p.κ₂) * (T * Real.exp (2 * θ p T)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hcorr' (by positivity)) hS
              (by linarith) (by positivity)
        _ = ε * B := by simp only [B]; ring
  have := (tendsto_const_nhds (x := (1:ℝ))).div (tendsto_const_nhds.add hRS)
    (by norm_num : (1:ℝ) + 0 ≠ 0)
  simp only [add_zero, div_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [pst_zero hc he hT]; rfl

end Limits


section PartC

/-! ### Theorem 7.1(c) -/

variable {L U : ℕ}

omit hc in
lemma H_eq_G (L U : ℕ) (s : ℝ) : H p (Finset.Icc L U) s = Pois.G L U (θ p s) := by
  unfold H PJ Pois.G Pois.q
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

lemma ratio_continuousOn {j : ℕ} (hj : j + 1 ≤ T) :
    ContinuousOn (fun ε => ratio p T ε j) (Set.Ioi 0) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  have h1 : ((j : ℝ) + 1) ≤ T := by exact_mod_cast hj
  unfold ratio
  refine (by fun_prop : Continuous fun ε : ℝ => ((T : ℝ) - j) *
    (p.κ₁ + ε * p.μ₂ * ((T : ℝ) - j - 1))).continuousOn.div
    (by fun_prop : Continuous fun ε : ℝ => ((j : ℝ) + 1) *
      (ε * p.μ₁ + p.κ₂ * ((T : ℝ) - j - 1))).continuousOn fun ε he => ?_
  have : (0 : ℝ) ≤ (T : ℝ) - j - 1 := by linarith
  have he : 0 < ε := he
  positivity

lemma v_continuousOn {a : ℕ} (ha : a ≤ T) : ContinuousOn (fun ε => v p T ε a) (Set.Ioi 0) := by
  unfold v
  exact continuousOn_finset_prod _ fun j hj => ratio_continuousOn hc (by simp at hj; omega)

lemma S_continuousOn : ContinuousOn (fun ε => S p T ε) (Set.Ioi 0) := by
  unfold S
  exact continuousOn_finset_sum _ fun a ha => v_continuousOn hc (by simp at ha; omega)

lemma R_continuousOn : ContinuousOn (fun ε => R p T ε) (Set.Ioi 0) := by
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  unfold R corr
  refine (continuousOn_id.mul continuousOn_const).mul (continuousOn_finset_prod _ fun b hb => ?_)
  have hb1 : (1 : ℝ) ≤ b := by simp at hb; exact_mod_cast hb.1
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ε he => ?_
  have he : 0 < ε := he
  positivity

/-- `π(A ∈ J)` is continuous in `ε > 0`. -/
lemma PA_continuousOn (hT : 1 ≤ T) (hJ : U < T) :
    ContinuousOn (fun ε => PA p T ε (Finset.Icc L U)) (Set.Ioi 0) := by
  have hJ' : ∀ a ∈ Finset.Icc L U, a < T := fun a ha => by simp at ha; omega
  have hSJ : ContinuousOn (fun ε => ∑ a ∈ Finset.Icc L U, v p T ε a) (Set.Ioi 0) :=
    continuousOn_finset_sum _ fun a ha => v_continuousOn hc (hJ' a ha).le
  have hR := R_continuousOn hc (T := T)
  have hS := S_continuousOn hc (T := T)
  have hden : ContinuousOn (fun ε => 1 + R p T ε * S p T ε) (Set.Ioi 0) :=
    continuousOn_const.add (hR.mul hS)
  refine ((hR.mul hSJ).div hden fun ε he => ?_).congr fun ε he => ?_
  · have he : 0 < ε := he
    have := S_ge_one hc he hT
    have hlow := (corr_bounds hc (T := T) he.le).1
    have : 0 < corr p T ε := lt_of_lt_of_le (Real.exp_pos _) hlow
    have := CT_pos hc T
    have : 0 < R p T ε := by unfold R; positivity
    positivity
  · exact PA_eq hc he hT hJ'

lemma PA_nonneg (he : 0 < ε) (J : Finset ℕ) : 0 ≤ PA p T ε J := by
  unfold PA
  exact Finset.sum_nonneg fun a _ => by
    split_ifs with h
    · exact pst_nonneg hc he _ (by omega)
    · exact le_rfl

/-- `π(A ∈ J) → 0` as `ε ↓ 0` when `T ∉ J`. -/
lemma PA_tendsto_zero (hT : 1 ≤ T) (hJ : U < T) :
    Tendsto (fun ε => PA p T ε (Finset.Icc L U)) (𝓝[>] 0) (𝓝 0) := by
  have hJ' : ∀ a ∈ Finset.Icc L U, a < T := fun a ha => by simp at ha; omega
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (limit_a hc (p := p) hT)
  rw [sub_self] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with ε he; exact PA_nonneg hc he _
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have he : 0 < ε := he
    rw [PA_eq hc he hT hJ', pst_zero hc he hT]
    have hS1 := S_ge_one hc he hT
    have hlow := (corr_bounds hc (T := T) he.le).1
    have : 0 < corr p T ε := lt_of_lt_of_le (Real.exp_pos _) hlow
    have := CT_pos hc T
    have hR : 0 < R p T ε := by unfold R; positivity
    have hSJ : ∑ a ∈ Finset.Icc L U, v p T ε a ≤ S p T ε := by
      unfold S
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by simp; exact hJ' a ha)
        fun a ha _ => (v_pos hc he (by simp at ha; omega)).le
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith

omit hc in
lemma ultra_limit {f : Ultrafilter ℕ} {x : ℕ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hx : ∀ᶠ T in (f : Filter ℕ), x T ∈ K) : ∃ u ∈ K, Tendsto x f (𝓝 u) := by
  obtain ⟨u, hu, hle⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map x f)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hx)
  exact ⟨u, hu, by simpa [Ultrafilter.coe_map] using hle⟩

omit hc in
lemma ultra_atTop {f : Ultrafilter ℕ} {y : ℕ → ℝ} (h : ¬ ∃ K, ∀ᶠ T in (f : Filter ℕ), y T ≤ K) :
    Tendsto y f atTop := by
  refine tendsto_atTop.2 fun K => ?_
  have h1 := not_exists.1 h K
  rw [← Ultrafilter.eventually_not] at h1
  exact h1.mono fun T hT => (not_le.1 hT).le

omit hc in
/-- From a frequently-true property along `atTop`, an ultrafilter on which it holds eventually. -/
lemma ultra_of_frequently {P : ℕ → Prop} (h : ∃ᶠ T in atTop, P T) :
    ∃ f : Ultrafilter ℕ, (f : Filter ℕ) ≤ atTop ∧ ∀ᶠ T in (f : Filter ℕ), P T := by
  haveI := Filter.frequently_iff_neBot.1 h
  refine ⟨Ultrafilter.of (atTop ⊓ 𝓟 {T | P T}), (Ultrafilter.of_le _).trans inf_le_left, ?_⟩
  exact Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))

/-- **Theorem 7.1(c).** Let `J = [L, U]` and `0 < p₀ < H(0)`. There is a unique `s₊ > 0` with
`H(s₊) = p₀` (`H > p₀` on `[0, s₊)`, `H < p₀` after). For all large `T` the set
`E_T = {ε > 0 : π_{T,ε}(A ∈ J) ≥ p₀}` is nonempty and compact; its least and largest elements
satisfy `C_T ε_min(T) → r₋ = p₀/(e^{a*}(H(0) - p₀))` and `T ε_max(T) → s₊`; and for every
`A₀ > r₋` there is `B₀ > 0` such that `π_{T,ε}(A ∈ J) ≥ p₀` for all `ε ∈ [A₀/C_T, B₀/T]` and all
large `T`. -/
theorem part_c (hLU : L ≤ U) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hpH : p₀ < H p (Finset.Icc L U) 0) :
    let J := Finset.Icc L U
    let E := fun T : ℕ => {ε : ℝ | 0 < ε ∧ p₀ ≤ PA p T ε J}
    let rm := p₀ / (Real.exp (astar p) * (H p J 0 - p₀))
    ∃ sp > 0, H p J sp = p₀ ∧ (∀ s, 0 ≤ s → s < sp → p₀ < H p J s) ∧
      (∀ s, sp < s → H p J s < p₀) ∧
      (∀ᶠ T in atTop, (E T).Nonempty ∧ IsCompact (E T)) ∧
      Tendsto (fun T => CT p T * sInf (E T)) atTop (𝓝 rm) ∧
      Tendsto (fun T : ℕ => (T : ℝ) * sSup (E T)) atTop (𝓝 sp) ∧
      ∀ A₀ > rm, ∃ B₀ > 0, ∀ᶠ T in atTop, ∀ ε ∈ Set.Icc (A₀ / CT p T) (B₀ / T),
        p₀ ≤ PA p T ε J := by
  intro J E rm
  have := hc.k1; have := hc.k2; have := hc.m1; have := hc.m2
  set H0 := H p J 0
  have hea : 0 < Real.exp (astar p) := Real.exp_pos _
  have hrm : 0 < rm := div_pos hp₀ (mul_pos hea (by linarith))
  -- the function `g(u) = H(0) u e^{a*}/(1 + u e^{a*})`
  set g : ℝ → ℝ := fun u => H0 * (u * Real.exp (astar p)) / (1 + u * Real.exp (astar p))
  have hg : ∀ u, 0 ≤ u → (g u < p₀ ↔ u < rm) ∧ (p₀ < g u ↔ rm < u) := by
    intro u hu
    have hd : 0 < 1 + u * Real.exp (astar p) := by positivity
    have hc' : 0 < Real.exp (astar p) * (H0 - p₀) := mul_pos hea (by linarith)
    constructor
    · simp only [g]
      rw [div_lt_iff₀ hd, show rm = p₀ / (Real.exp (astar p) * (H0 - p₀)) from rfl,
        lt_div_iff₀ hc']
      constructor <;> intro h <;> nlinarith
    · simp only [g]
      rw [lt_div_iff₀ hd, show rm = p₀ / (Real.exp (astar p) * (H0 - p₀)) from rfl,
        div_lt_iff₀ hc']
      constructor <;> intro h <;> nlinarith
  -- `s₊` from the unique crossing of the Poisson probability
  have hθ0 : θ p 0 = astar p := θ_zero
  have hast : 0 < astar p := div_pos hc.k1 hc.k2
  obtain ⟨tp, htp0, htpv, hgt, hlt⟩ := Pois.crossing hLU (t₀ := θ p 0) (by rw [hθ0]; exact hast)
    hp₀ (by rw [← H_eq_G]; exact hpH)
  set sp := (tp * p.κ₂ - p.κ₁) / p.μ₂
  have hθsp : θ p sp = tp := by simp only [θ, sp]; field_simp; ring
  have hθmono : ∀ s s', s < s' → θ p s < θ p s' := fun s s' h => by
    unfold θ; apply div_lt_div_of_pos_right _ hc.k2; nlinarith
  have hsp : 0 < sp := by
    have : θ p 0 < θ p sp := by rw [hθsp]; exact htp0
    by_contra h; push_neg at h
    rcases h.lt_or_eq with h | h
    · exact absurd (hθmono _ _ h) (not_lt.2 this.le)
    · rw [h] at this; exact lt_irrefl _ this
  have Hsp : H p J sp = p₀ := by rw [H_eq_G, hθsp, htpv]
  have Hgt : ∀ s, 0 ≤ s → s < sp → p₀ < H p J s := fun s hs1 hs2 => by
    rw [H_eq_G]
    refine hgt _ ?_ ?_
    · rcases hs1.lt_or_eq with h | h
      · exact (hθmono _ _ h).le
      · rw [← h]
    · rw [← hθsp]; exact hθmono _ _ hs2
  have Hlt : ∀ s, sp < s → H p J s < p₀ := fun s hs => by
    rw [H_eq_G]; exact hlt _ (by rw [← hθsp]; exact hθmono _ _ hs)
  refine ⟨sp, hsp, Hsp, Hgt, Hlt, ?_⟩
  -- (P1) no admissible `ε ≥ T`
  have hup : ∀ᶠ T : ℕ in atTop, ∀ ε, (T : ℝ) ≤ ε → PA p T ε J < p₀ := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hcon' : ∃ᶠ T : ℕ in atTop, ∃ ε, (T : ℝ) ≤ ε ∧ p₀ ≤ PA p T ε J :=
      hcon.mono fun T hT => by push_neg at hT; exact hT
    obtain ⟨f, hf, hP⟩ := ultra_of_frequently hcon'
    classical
    let εf : ℕ → ℝ := fun T => if h : ∃ ε, (T : ℝ) ≤ ε ∧ p₀ ≤ PA p T ε J then h.choose else 1
    have hεf : ∀ᶠ T : ℕ in (f : Filter ℕ), (T : ℝ) ≤ εf T ∧ p₀ ≤ PA p T (εf T) J :=
      hP.mono fun T h => by simp only [εf, dif_pos h]; exact h.choose_spec
    have hT1 : ∀ᶠ T in (f : Filter ℕ), 1 ≤ T := hf (eventually_ge_atTop 1)
    have hpos : ∀ᶠ T in (f : Filter ℕ), 0 < εf T := by
      filter_upwards [hεf, hT1] with T h h1
      have : (1 : ℝ) ≤ T := by exact_mod_cast h1
      linarith [h.1]
    have hTT : Tendsto (fun T : ℕ => (T : ℝ) * T) f atTop :=
      (tendsto_natCast_atTop_atTop.comp hf).atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.comp hf)
    have hs : Tendsto (fun T => εf T * (id T : ℕ)) f atTop := by
      refine tendsto_atTop_mono' _ ?_ hTT
      filter_upwards [hεf] with T h
      exact mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg T)
    have hlim := limit_iii hc J (l := f) (Tf := id) (tendsto_id.mono_left hf) hpos hs
    have := ge_of_tendsto hlim (hεf.mono fun T h => h.2)
    linarith
  -- (P2) good `T`
  have hgood : ∀ᶠ T : ℕ in atTop, 1 ≤ T ∧ U < T ∧ ∀ ε, (T : ℝ) ≤ ε → PA p T ε J < p₀ :=
    (eventually_ge_atTop 1).and ((eventually_gt_atTop U).and hup)
  have hcompact : ∀ T, 1 ≤ T → U < T → (∀ ε, (T : ℝ) ≤ ε → PA p T ε J < p₀) →
      IsCompact (E T) := by
    intro T h1 hU hT
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((PA_tendsto_zero hc (L := L) h1 hU).eventually (gt_mem_nhds hp₀))
    have hu : 0 < u := hu
    have hE : E T = Set.Icc u T ∩ (fun ε => PA p T ε J) ⁻¹' Set.Ici p₀ := by
      ext ε
      simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage,
        Set.mem_Ici]
      constructor
      · rintro ⟨he, hp⟩
        refine ⟨⟨?_, ?_⟩, hp⟩
        · by_contra h; push_neg at h
          exact absurd hp (not_le.2 (hsub ⟨he, h⟩))
        · by_contra h; push_neg at h
          exact absurd hp (not_le.2 (hT ε h.le))
      · rintro ⟨⟨h1, -⟩, hp⟩; exact ⟨lt_of_lt_of_le hu h1, hp⟩
    rw [hE]
    have hcont : ContinuousOn (fun ε => PA p T ε J) (Set.Icc u T) :=
      (PA_continuousOn hc h1 hU).mono fun ε he => lt_of_lt_of_le hu he.1
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
  -- (P3) nonemptiness
  have hne : ∀ᶠ T in atTop, p₀ < PA p T (sp / 2 / T) J := by
    have hs1 : 0 < sp / 2 := by positivity
    have hs : Tendsto (fun T => (fun T : ℕ => sp / 2 / T) T * ((id T : ℕ) : ℝ)) atTop
        (𝓝 (sp / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T h1
      have : (0 : ℝ) < T := by exact_mod_cast h1
      simp only [id]; field_simp
    have hpos : ∀ᶠ T in atTop, 0 < (fun T : ℕ => sp / 2 / T) T := by
      filter_upwards [eventually_ge_atTop 1] with T h1
      have : (0 : ℝ) < T := by exact_mod_cast h1
      positivity
    have := (limit_ii hc J (l := atTop) (Tf := id) tendsto_id hpos hs (Or.inl hs1)).2
    exact this.eventually (lt_mem_nhds (Hgt _ hs1.le (by linarith)))
  have hEgood : ∀ᶠ T in atTop, (E T).Nonempty ∧ IsCompact (E T) ∧ 1 ≤ T ∧ U < T := by
    filter_upwards [hgood, hne] with T ⟨h1, hU, hT⟩ hn
    refine ⟨⟨sp / 2 / T, ?_, hn.le⟩, hcompact T h1 hU hT, h1, hU⟩
    have : (0 : ℝ) < T := by exact_mod_cast h1
    positivity
  refine ⟨hEgood.mono fun T h => ⟨h.1, h.2.1⟩, ?_, ?_, ?_⟩
  · -- `C_T ε_min(T) → r₋`
    rw [tendsto_order]
    constructor
    · intro a ha
      by_contra hcon
      rw [Filter.not_eventually] at hcon
      obtain ⟨f, hf, hP⟩ := ultra_of_frequently (hcon.and_eventually hEgood)
      set m : ℕ → ℝ := fun T => sInf (E T)
      have hmE : ∀ᶠ T : ℕ in (f : Filter ℕ), m T ∈ E T :=
        hP.mono fun T h => h.2.2.1.sInf_mem h.2.1
      have hx : ∀ᶠ T : ℕ in (f : Filter ℕ), CT p T * m T ∈ Set.Icc 0 a := by
        filter_upwards [hP, hmE] with T h hm
        exact ⟨mul_nonneg (CT_pos hc T).le hm.1.le, not_lt.1 h.1⟩
      obtain ⟨u, hu, hlim⟩ := ultra_limit isCompact_Icc hx
      have hpos : ∀ᶠ T : ℕ in (f : Filter ℕ), 0 < m T := hmE.mono fun T h => h.1
      have hlim' : Tendsto (fun T => m T * CT p (id T)) f (𝓝 u) :=
        hlim.congr fun T => by simp only [id]; ring
      have := (limit_i hc J (l := f) (Tf := id) (εf := m) hu.1 (tendsto_id.mono_left hf)
        hpos hlim').2
      have hge := ge_of_tendsto this (hmE.mono fun T h => h.2)
      have := ((hg u hu.1).1).2 (lt_of_le_of_lt hu.2 ha)
      exact absurd hge (not_le.2 this)
    · intro b hb
      set u := (rm + b) / 2
      have hu : rm < u := by simp only [u]; linarith
      have hu0 : 0 < u := hrm.trans hu
      have hεu : Tendsto (fun T => (fun T : ℕ => u / CT p T) T * CT p (id T)) atTop (𝓝 u) :=
        tendsto_const_nhds.congr fun T => by
          have := CT_pos hc T; simp only [id]; field_simp
      have hpos : ∀ᶠ T in atTop, 0 < (fun T : ℕ => u / CT p T) T :=
        Eventually.of_forall fun T => div_pos hu0 (CT_pos hc T)
      have hlim := (limit_i hc J (l := atTop) (Tf := id) hu0.le tendsto_id hpos hεu).2
      have hev := hlim.eventually (lt_mem_nhds ((hg u hu0.le).2.2 hu))
      filter_upwards [hev, hEgood] with T hT hE
      have hmem : u / CT p T ∈ E T := ⟨div_pos hu0 (CT_pos hc T), hT.le⟩
      have hle : sInf (E T) ≤ u / CT p T := csInf_le ⟨0, fun x hx => hx.1.le⟩ hmem
      have hC := CT_pos hc T
      calc CT p T * sInf (E T) ≤ CT p T * (u / CT p T) := mul_le_mul_of_nonneg_left hle hC.le
        _ = u := by field_simp
        _ < b := by simp only [u]; linarith
  · -- `T ε_max(T) → s₊`
    rw [tendsto_order]
    constructor
    · intro a ha
      set s := (max a 0 + sp) / 2
      have hs0 : 0 < s := by simp only [s]; have := le_max_right a 0; linarith
      have hsa : a < s := by simp only [s]; have := le_max_left a 0; linarith
      have hssp : s < sp := by simp only [s]; have : max a 0 < sp := max_lt ha hsp; linarith
      have hεs : Tendsto (fun T => (fun T : ℕ => s / T) T * ((id T : ℕ) : ℝ)) atTop (𝓝 s) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with T h1
        have : (0 : ℝ) < T := by exact_mod_cast h1
        simp only [id]; field_simp
      have hpos : ∀ᶠ T in atTop, 0 < (fun T : ℕ => s / T) T := by
        filter_upwards [eventually_ge_atTop 1] with T h1
        have : (0 : ℝ) < T := by exact_mod_cast h1
        positivity
      have hlim := (limit_ii hc J (l := atTop) (Tf := id) tendsto_id hpos hεs (Or.inl hs0)).2
      have hev := hlim.eventually (lt_mem_nhds (Hgt s hs0.le hssp))
      filter_upwards [hev, hEgood] with T hT hE
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hE.2.2.1
      have hmem : s / T ∈ E T := ⟨by positivity, hT.le⟩
      have hle : s / T ≤ sSup (E T) := le_csSup hE.2.1.bddAbove hmem
      calc a < s := hsa
        _ = T * (s / T) := by field_simp
        _ ≤ T * sSup (E T) := mul_le_mul_of_nonneg_left hle hT0.le
    · intro b hb
      by_contra hcon
      rw [Filter.not_eventually] at hcon
      obtain ⟨f, hf, hP⟩ := ultra_of_frequently (hcon.and_eventually hEgood)
      set M : ℕ → ℝ := fun T => sSup (E T)
      have hME : ∀ᶠ T : ℕ in (f : Filter ℕ), M T ∈ E T :=
        hP.mono fun T h => h.2.2.1.sSup_mem h.2.1
      have hpos : ∀ᶠ T : ℕ in (f : Filter ℕ), 0 < M T := hME.mono fun T h => h.1
      have hyb : ∀ᶠ T : ℕ in (f : Filter ℕ), b ≤ M T * ((id T : ℕ) : ℝ) :=
        hP.mono fun T h => by simp only [id]; rw [mul_comm]; exact not_lt.1 h.1
      by_cases hbd : ∃ K, ∀ᶠ T : ℕ in (f : Filter ℕ), M T * ((id T : ℕ) : ℝ) ≤ K
      · obtain ⟨K, hK⟩ := hbd
        obtain ⟨z, hz, hlim⟩ := ultra_limit (isCompact_Icc (a := b) (b := K))
          (hyb.and hK |>.mono fun T h => ⟨h.1, h.2⟩)
        have hz0 : 0 < z := lt_of_lt_of_le (hsp.trans hb) hz.1
        have := (limit_ii hc J (l := f) (Tf := id) (εf := M) (tendsto_id.mono_left hf) hpos
          hlim (Or.inl hz0)).2
        have hge := ge_of_tendsto this (hME.mono fun T h => h.2)
        exact absurd hge (not_le.2 (Hlt z (lt_of_lt_of_le hb hz.1)))
      · have hlim := limit_iii hc J (l := f) (Tf := id) (εf := M) (tendsto_id.mono_left hf) hpos
          (ultra_atTop hbd)
        have := ge_of_tendsto hlim (hME.mono fun T h => h.2)
        linarith
  · -- uniform admissibility on `[A₀/C_T, B₀/T]`
    intro A₀ hA₀
    refine ⟨sp / 2, by positivity, ?_⟩
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hcon' : ∃ᶠ T : ℕ in atTop, ∃ ε, ε ∈ Set.Icc (A₀ / CT p T) (sp / 2 / T) ∧
        PA p T ε J < p₀ := hcon.mono fun T hT => by push_neg at hT; exact hT
    obtain ⟨f, hf, hP⟩ := ultra_of_frequently (hcon'.and_eventually (eventually_ge_atTop 1))
    classical
    let εf : ℕ → ℝ := fun T => if h : ∃ ε, ε ∈ Set.Icc (A₀ / CT p T) (sp / 2 / T) ∧
        PA p T ε J < p₀ then h.choose else 1
    have hεf : ∀ᶠ T : ℕ in (f : Filter ℕ), (εf T ∈ Set.Icc (A₀ / CT p T) (sp / 2 / T) ∧
        PA p T (εf T) J < p₀) ∧ 1 ≤ T :=
      hP.mono fun T h => by simp only [εf, dif_pos h.1]; exact ⟨h.1.choose_spec, h.2⟩
    have hA0 : 0 < A₀ := hrm.trans hA₀
    have hpos : ∀ᶠ T : ℕ in (f : Filter ℕ), 0 < εf T :=
      hεf.mono fun T h => lt_of_lt_of_le (div_pos hA0 (CT_pos hc T)) h.1.1.1
    have hx : ∀ᶠ T : ℕ in (f : Filter ℕ), εf T * ((id T : ℕ) : ℝ) ∈ Set.Icc 0 (sp / 2) := by
      filter_upwards [hεf, hpos] with T h he
      have hT0 : (0 : ℝ) < T := by exact_mod_cast h.2
      refine ⟨by simp only [id]; positivity, ?_⟩
      have := h.1.1.2
      simp only [id]
      rw [le_div_iff₀ hT0] at this; exact this
    obtain ⟨s, hs, hslim⟩ := ultra_limit isCompact_Icc hx
    have hHs : p₀ < H p J s := Hgt s hs.1 (by linarith [hs.2])
    have hy : ∀ᶠ T : ℕ in (f : Filter ℕ), A₀ ≤ εf T * CT p (id T) := by
      filter_upwards [hεf] with T h
      have := h.1.1.1
      simp only [id]
      rwa [div_le_iff₀ (CT_pos hc T)] at this
    have hlt : ∀ᶠ T : ℕ in (f : Filter ℕ), PA p (id T) (εf T) J < p₀ := hεf.mono fun T h => h.1.2
    by_cases hbd : ∃ K, ∀ᶠ T : ℕ in (f : Filter ℕ), εf T * CT p (id T) ≤ K
    · obtain ⟨K, hK⟩ := hbd
      obtain ⟨u, hu, hulim⟩ := ultra_limit (isCompact_Icc (a := A₀) (b := K))
        (hy.and hK |>.mono fun T h => ⟨h.1, h.2⟩)
      have := (limit_i hc J (l := f) (Tf := id) (εf := εf) (hA0.le.trans hu.1)
        (tendsto_id.mono_left hf) hpos hulim).2
      have hle := le_of_tendsto this (hlt.mono fun T h => h.le)
      exact absurd hle (not_le.2 ((hg u (hA0.le.trans hu.1)).2.2 (lt_of_lt_of_le hA₀ hu.1)))
    · have := (limit_ii hc J (l := f) (Tf := id) (εf := εf) (tendsto_id.mono_left hf) hpos
        hslim (Or.inr (ultra_atTop hbd))).2
      have hle := le_of_tendsto this (hlt.mono fun T h => h.le)
      linarith

end PartC

end ACR.Stoch
