import ACRLifetime.Minimal

/-!
# The EnvZ–OmpR model (Theorem 6.1 of arXiv:2612.01996)

Species, in order: `XD = 0`, `X = 1`, `XT = 2`, `Xp = 3`, `Y = 4`, `XpY = 5`, `Yp = 6`,
`XDYp = 7`; concentrations `d, x, t, p, y, u, q, v`.
-/

open Filter Topology Set

namespace ACR.EnvZ

noncomputable def net : List (Reaction 8) :=
  [⟨![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], 1⟩, ⟨![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], 2⟩,                       -- XD ⇄ X
   ⟨![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], 3 / 2⟩, ⟨![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], 1 / 2⟩,               -- X ⇄ XT
   ⟨![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], 1⟩,                                      -- XT → Xp
   ⟨![0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], 2⟩, ⟨![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0], 1⟩,           -- Xp + Y ⇄ XpY
   ⟨![0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0], 1⟩,                                -- XpY → X + Yp
   ⟨![1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], 1⟩, ⟨![0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 1, 0], 1 / 2⟩,       -- XD + Yp ⇄ XDYp
   ⟨![0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0, 0, 0], 1⟩]                                -- XDYp → XD + Y

noncomputable def comp (ε : ℝ) : List (Reaction 8) := completion net (fun _ => 1) ε

lemma comp_eq (ε : ℝ) : comp ε = net ++
    [⟨![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ε * 1⟩, ⟨![0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ε * 1⟩, ⟨![1, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ε * 1⟩] := by
  simp [comp, completion, net, hasReverse]

/-- The seven net fluxes `r₀, …, r₆` of the completed system. -/
noncomputable def flux (ε : ℝ) (z : Fin 8 → ℝ) : Fin 7 → ℝ :=
  ![z 0 - 2 * z 1, 3 / 2 * z 1 - 1 / 2 * z 2, z 2 - ε * z 3, 2 * z 3 * z 4 - z 5,
    z 5 - ε * z 1 * z 6, z 0 * z 6 - 1 / 2 * z 7, z 7 - ε * z 0 * z 4]

/-- The species balances. -/
noncomputable def bal (ε : ℝ) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let r := flux ε z
  ![-r 0 - r 5 + r 6, r 0 - r 1 + r 4, r 1 - r 2, r 2 - r 3, -r 3 + r 6, r 3 - r 4, r 4 - r 5,
    r 5 - r 6]

lemma field_comp (ε : ℝ) (z : Fin 8 → ℝ) (i : Fin 8) : field (comp ε) z i = bal ε z i := by
  rw [comp_eq]
  fin_cases i <;>
    simp [field, mono, net, bal, flux, Fin.prod_univ_succ] <;> ring

set_option linter.unusedSimpArgs false in
/-- Steady states: `r₀ = 0` and `r₁ = ⋯ = r₆`. -/
lemma bal_zero_iff (ε : ℝ) (z : Fin 8 → ℝ) :
    (∀ i, bal ε z i = 0) ↔
      flux ε z 0 = 0 ∧ flux ε z 1 = flux ε z 2 ∧ flux ε z 2 = flux ε z 3 ∧
      flux ε z 3 = flux ε z 4 ∧ flux ε z 4 = flux ε z 5 ∧ flux ε z 5 = flux ε z 6 := by
  constructor
  · intro h
    have h1 := h 1; have h2 := h 2; have h3 := h 3; have h5 := h 5; have h6 := h 6
    have h7 := h 7
    simp only [bal, Matrix.cons_val] at h1 h2 h3 h5 h6 h7
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> simp only [bal, Matrix.cons_val] <;> simp <;> linarith

section Param

variable (ε : ℝ)

noncomputable def h0 : ℝ := ε / 3 + ε ^ 2 / 8

/-- `R(y) = p/x`. -/
noncomputable def Rf (y : ℝ) : ℝ := (1 + 3 * ε / 8 + ε ^ 2 * y / 4) / (y + h0 ε)

/-- `q(y)`, formula (6.1). -/
noncomputable def qf (y : ℝ) : ℝ := y * (3 / 4 + ε * y / 2 + ε ^ 2 / 6) / (y + h0 ε)

/-- The steady state with given `x` and `y`. -/
noncomputable def recon (x y : ℝ) : Fin 8 → ℝ :=
  let p := Rf ε y * x
  let J := x - ε * p / 3
  ![2 * x, x, x + 2 / 3 * ε * p, p, y, J + ε * x * qf ε y, qf ε y, J + 2 * ε * x * y]

variable {ε}

lemma h0_nonneg (he : 0 ≤ ε) : 0 ≤ h0 ε := by unfold h0; positivity

lemma den_pos (he : 0 ≤ ε) {y : ℝ} (hy : 0 < y) : 0 < y + h0 ε := by
  have := h0_nonneg he; linarith

lemma Rf_pos (he : 0 ≤ ε) {y : ℝ} (hy : 0 < y) : 0 < Rf ε y := by
  have := den_pos he hy; unfold Rf; positivity

lemma qf_pos (he : 0 ≤ ε) {y : ℝ} (hy : 0 < y) : 0 < qf ε y := by
  have := den_pos he hy; unfold qf; positivity

/-- `u/x` from the paper. -/
lemma ux (he : 0 ≤ ε) {y : ℝ} (hy : 0 < y) :
    1 - ε * Rf ε y / 3 + ε * qf ε y =
      y * (1 + 3 * ε / 4 + ε ^ 3 / 12 + ε ^ 2 * y / 2) / (y + h0 ε) := by
  have := den_pos he hy
  unfold Rf qf h0 at *; field_simp; ring

/-- `v/x` from the paper. -/
lemma vx (he : 0 ≤ ε) {y : ℝ} (hy : 0 < y) :
    1 - ε * Rf ε y / 3 + 2 * ε * y =
      y * (1 + 2 * ε ^ 2 / 3 + ε ^ 3 / 6 + 2 * ε * y) / (y + h0 ε) := by
  have := den_pos he hy
  unfold Rf h0 at *; field_simp; ring

lemma recon_pos (he : 0 ≤ ε) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IsPos (recon ε x y) := by
  have hR := Rf_pos he hy; have hq := qf_pos he hy; have hd := den_pos he hy
  have hu : 0 < 1 - ε * Rf ε y / 3 + ε * qf ε y := by rw [ux he hy]; positivity
  have hv : 0 < 1 - ε * Rf ε y / 3 + 2 * ε * y := by rw [vx he hy]; positivity
  intro i
  fin_cases i <;> simp [recon]
  · positivity
  · exact hx
  · positivity
  · positivity
  · exact hy
  · nlinarith [mul_pos hx hu]
  · exact hq
  · nlinarith [mul_pos hx hv]

/-- The reconstructed point is a steady state. -/
lemma recon_steady (he : 0 ≤ ε) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ i, bal ε (recon ε x y) i = 0 := by
  have hd := den_pos he hy
  rw [bal_zero_iff]
  simp only [flux, recon, Matrix.cons_val]
  simp
  unfold Rf qf h0 at *
  (repeat' constructor)
  all_goals field_simp
  all_goals ring

/-- **Parametrization of the positive steady states** (for `ε ≥ 0`): they are exactly the points
`recon ε x y` with `x, y > 0`. -/
lemma steady_iff (he : 0 ≤ ε) (z : Fin 8 → ℝ) :
    IsPosSteady (comp ε) z ↔ 0 < z 1 ∧ 0 < z 4 ∧ z = recon ε (z 1) (z 4) := by
  constructor
  · rintro ⟨hpos, hf⟩
    refine ⟨hpos 1, hpos 4, ?_⟩
    have hb : ∀ i, bal ε z i = 0 := fun i => by rw [← field_comp]; exact hf i
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := (bal_zero_iff ε z).1 hb
    simp only [flux, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
    simp at e0 e1 e2 e3 e4 e5
    have hx := hpos 1; have hy := hpos 4
    have hd := den_pos he hy
    set d := z 0; set x := z 1; set t := z 2; set p := z 3; set y := z 4; set u := z 5
    set q := z 6; set v := z 7
    have hd2 : d = 2 * x := by linarith
    have ht : t = x + 2 / 3 * ε * p := by linarith
    have hu : u = (t - ε * p) + ε * x * q := by linarith
    have hv : v = (t - ε * p) + ε * d * y := by linarith
    have A : 2 * p * y = 2 * x - 2 / 3 * ε * p + ε * x * q := by rw [hu, ht] at e2; linarith
    have B : 4 * x * q = 3 * x - ε * p + 2 * ε * x * y := by
      rw [hv, ht, hd2] at e4; rw [hu, ht] at e4; linarith
    have hR : p * (y + h0 ε) = x * (1 + 3 * ε / 8 + ε ^ 2 * y / 4) := by
      unfold h0; linear_combination (4 * A + ε * B) / 8
    have hp : p = Rf ε y * x := by
      unfold Rf; rw [div_mul_eq_mul_div, eq_div_iff hd.ne']; linarith
    have hq4 : 4 * x * (q * (y + h0 ε)) = 4 * x * (y * (3 / 4 + ε * y / 2 + ε ^ 2 / 6)) := by
      unfold h0 at hR ⊢; linear_combination (y + (ε / 3 + ε ^ 2 / 8)) * B - ε * hR
    have hq : q = qf ε y := by
      have h4x : (4 * x) ≠ 0 := by positivity
      have := mul_left_cancel₀ h4x hq4
      unfold qf; rw [eq_div_iff hd.ne']; exact this
    funext i
    fin_cases i
    · show d = 2 * x; exact hd2
    · rfl
    · show t = x + 2 / 3 * ε * (Rf ε y * x); rw [← hp]; exact ht
    · show p = Rf ε y * x; exact hp
    · rfl
    · show u = x - ε * (Rf ε y * x) / 3 + ε * x * qf ε y
      rw [← hp, ← hq, hu, ht]; ring
    · show q = qf ε y; exact hq
    · show v = x - ε * (Rf ε y * x) / 3 + 2 * ε * x * y
      rw [← hp, hv, ht, hd2]; ring
  · rintro ⟨hx, hy, hz⟩
    rw [hz]
    exact ⟨recon_pos he hx hy, fun i => by rw [field_comp]; exact recon_steady he hx hy i⟩

/-- Total EnvZ `E = d + x + t + p + u + v`. -/
def Etot (z : Fin 8 → ℝ) : ℝ := z 0 + z 1 + z 2 + z 3 + z 5 + z 7

/-- Total OmpR `U = y + u + q + v`. -/
def Utot (z : Fin 8 → ℝ) : ℝ := z 4 + z 5 + z 6 + z 7

variable (ε) in
/-- `D_X(y)` with `E = x D_X(y)`. -/
noncomputable def DX (y : ℝ) : ℝ := 6 + Rf ε y + ε * qf ε y + 2 * ε * y

variable (ε) in
/-- Numerator of `H`. -/
noncomputable def Nf (y : ℝ) : ℝ := 2 - 2 / 3 * ε * Rf ε y + ε * qf ε y + 2 * ε * y

variable (ε) in
/-- `H(y)`, so that `U = y + q(y) + E H(y)`. -/
noncomputable def Hf (y : ℝ) : ℝ := Nf ε y / DX ε y

lemma Etot_recon (x y : ℝ) : Etot (recon ε x y) = x * DX ε y := by
  simp [Etot, recon, DX]; ring

lemma Utot_recon (x y : ℝ) : Utot (recon ε x y) = y + qf ε y + x * Nf ε y := by
  simp [Utot, recon, Nf]; ring

variable (ε) in
noncomputable def h1 : ℝ := 2 + 3 / 4 * ε + 2 * ε * h0 ε
variable (ε) in
noncomputable def h2 : ℝ := 2 * ε + 1 / 2 * ε ^ 2
variable (ε) in
noncomputable def d0 : ℝ := 1 + 3 / 8 * ε + 6 * h0 ε
variable (ε) in
noncomputable def d1 : ℝ := h1 ε + 4 + 1 / 4 * ε ^ 2 + 1 / 6 * ε ^ 3

lemma den_pos' (he : 0 < ε) {y : ℝ} (hy : 0 ≤ y) : 0 < y + h0 ε := by
  unfold h0; positivity

lemma Nf_mul {y : ℝ} (hd : 0 < y + h0 ε) :
    Nf ε y * (y + h0 ε) = h1 ε * y + h2 ε * y ^ 2 := by
  have hd' := hd.ne'
  unfold Nf Rf qf; field_simp; unfold h1 h2 h0; ring

lemma DX_mul {y : ℝ} (hd : 0 < y + h0 ε) :
    DX ε y * (y + h0 ε) = d0 ε + d1 ε * y + h2 ε * y ^ 2 := by
  have hd' := hd.ne'
  unfold DX Rf qf; field_simp; unfold d0 d1 h1 h2 h0; ring

lemma d0_pos (he : 0 ≤ ε) : 0 < d0 ε := by have := h0_nonneg he; unfold d0; positivity
lemma h1_pos (he : 0 ≤ ε) : 0 < h1 ε := by have := h0_nonneg he; unfold h1; positivity
lemma h2_nonneg (he : 0 ≤ ε) : 0 ≤ h2 ε := by unfold h2; positivity
lemma h1_lt_d1 (he : 0 ≤ ε) : h1 ε < d1 ε := by
  unfold d1; have : 0 ≤ 1 / 4 * ε ^ 2 + 1 / 6 * ε ^ 3 := by positivity
  linarith

lemma Dpoly_pos (he : 0 ≤ ε) {y : ℝ} (hy : 0 ≤ y) : 0 < d0 ε + d1 ε * y + h2 ε * y ^ 2 := by
  have := d0_pos he; have := h1_pos he; have := h1_lt_d1 he; have := h2_nonneg he
  have : 0 ≤ d1 ε := by linarith
  positivity

lemma DX_pos (he : 0 ≤ ε) {y : ℝ} (hy : 0 ≤ y) (hd : 0 < y + h0 ε) : 0 < DX ε y := by
  have h := DX_mul hd
  have := Dpoly_pos he hy
  by_contra hneg; push_neg at hneg
  have : DX ε y * (y + h0 ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hd.le
  linarith

/-- Closed form of `H`. -/
lemma Hf_eq {y : ℝ} (hd : 0 < y + h0 ε) :
    Hf ε y = (h1 ε * y + h2 ε * y ^ 2) / (d0 ε + d1 ε * y + h2 ε * y ^ 2) := by
  rw [Hf, ← Nf_mul hd, ← DX_mul hd, mul_div_mul_right _ _ hd.ne']

/-- `H` is strictly increasing on `[0, ∞)` (closed form). -/
lemma Hpoly_strictMonoOn (he : 0 ≤ ε) :
    StrictMonoOn (fun y => (h1 ε * y + h2 ε * y ^ 2) / (d0 ε + d1 ε * y + h2 ε * y ^ 2))
      (Ici 0) := by
  intro y hy y' hy' hlt
  simp only [mem_Ici] at hy hy'
  have D := Dpoly_pos he hy; have D' := Dpoly_pos he hy'
  simp only
  rw [div_lt_div_iff₀ D D']
  have := d0_pos he; have := h1_pos he; have := h1_lt_d1 he; have := h2_nonneg he
  have key : (h1 ε * y' + h2 ε * y' ^ 2) * (d0 ε + d1 ε * y + h2 ε * y ^ 2) -
      (h1 ε * y + h2 ε * y ^ 2) * (d0 ε + d1 ε * y' + h2 ε * y' ^ 2) =
      (y' - y) * (h1 ε * d0 ε + h2 ε * d0 ε * (y + y') + h2 ε * (d1 ε - h1 ε) * y * y') := by ring
  have : 0 < (y' - y) * (h1 ε * d0 ε + h2 ε * d0 ε * (y + y') + h2 ε * (d1 ε - h1 ε) * y * y') := by
    apply mul_pos (by linarith)
    have : 0 ≤ d1 ε - h1 ε := by linarith
    positivity
  linarith

lemma Hpoly_lt_one (he : 0 ≤ ε) {y : ℝ} (hy : 0 ≤ y) :
    (h1 ε * y + h2 ε * y ^ 2) / (d0 ε + d1 ε * y + h2 ε * y ^ 2) < 1 := by
  rw [div_lt_one (Dpoly_pos he hy)]
  have := d0_pos he; have := h1_lt_d1 he
  nlinarith

lemma Hpoly_nonneg (he : 0 ≤ ε) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (h1 ε * y + h2 ε * y ^ 2) / (d0 ε + d1 ε * y + h2 ε * y ^ 2) := by
  have := h1_pos he; have := h2_nonneg he; have := Dpoly_pos he hy; positivity

/-- `q` is nondecreasing, and strictly increasing when `ε > 0`. -/
lemma qf_sub {y y' : ℝ} (hd : 0 < y + h0 ε) (hd' : 0 < y' + h0 ε) :
    qf ε y' - qf ε y = (y' - y) * ((3 / 4 + ε ^ 2 / 6) * h0 ε + ε / 2 * h0 ε * (y + y') +
      ε / 2 * y * y') / ((y + h0 ε) * (y' + h0 ε)) := by
  have := hd.ne'; have := hd'.ne'
  unfold qf; field_simp; ring

lemma qf_strictMonoOn (he : 0 < ε) : StrictMonoOn (qf ε) (Ici 0) := by
  intro y hy y' hy' hlt
  simp only [mem_Ici] at hy hy'
  have hd := den_pos' he hy; have hd' := den_pos' he hy'
  have hh : 0 < h0 ε := by unfold h0; positivity
  have := qf_sub hd hd'
  have : 0 < qf ε y' - qf ε y := by rw [this]; apply div_pos _ (by positivity)
                                    apply mul_pos (by linarith); positivity
  linarith

variable (ε) in
/-- Closed form of `H`. -/
noncomputable def Hp (y : ℝ) : ℝ := (h1 ε * y + h2 ε * y ^ 2) / (d0 ε + d1 ε * y + h2 ε * y ^ 2)

/-- Totals of a reconstructed steady state: `E = x D_X`, `U = y + q + E H`. -/
lemma totals_recon (he : 0 ≤ ε) {x y : ℝ} (hy : 0 ≤ y) (hd : 0 < y + h0 ε) :
    Etot (recon ε x y) = x * DX ε y ∧
    Utot (recon ε x y) = y + qf ε y + Etot (recon ε x y) * Hp ε y := by
  refine ⟨Etot_recon x y, ?_⟩
  rw [Utot_recon, Etot_recon, Hp, ← Hf_eq hd, Hf]
  have := (DX_pos he hy hd).ne'
  field_simp

lemma qf_continuousOn (he : 0 < ε) : ContinuousOn (qf ε) (Ici 0) := by
  unfold qf
  exact (by fun_prop : Continuous fun y : ℝ => y * (3 / 4 + ε * y / 2 + ε ^ 2 / 6)).continuousOn.div
    (by fun_prop : Continuous fun y : ℝ => y + h0 ε).continuousOn fun y hy => (den_pos' he hy).ne'

lemma Hp_continuousOn (he : 0 ≤ ε) : ContinuousOn (Hp ε) (Ici 0) := by
  unfold Hp
  exact (by fun_prop : Continuous fun y : ℝ => h1 ε * y + h2 ε * y ^ 2).continuousOn.div
    (by fun_prop : Continuous fun y : ℝ => d0 ε + d1 ε * y + h2 ε * y ^ 2).continuousOn
    fun y hy => (Dpoly_pos he hy).ne'

lemma Hp_zero : Hp ε 0 = 0 := by simp [Hp]

lemma qf_zero : qf ε 0 = 0 := by simp [qf]

variable (ε) in
/-- `U` as a function of `y` at fixed `E`. -/
noncomputable def Uf (E y : ℝ) : ℝ := y + qf ε y + E * Hp ε y

lemma Uf_strictMonoOn (he : 0 < ε) {E : ℝ} (hE : 0 ≤ E) : StrictMonoOn (Uf ε E) (Ici 0) := by
  intro y hy y' hy' hlt
  have h1 := qf_strictMonoOn he hy hy' hlt
  have h2 := Hpoly_strictMonoOn he.le hy hy' hlt
  have := mul_le_mul_of_nonneg_left h2.le hE
  simp only [Uf, Hp] at *; linarith

/-- **Theorem 6.1, uniqueness.** For every `ε > 0` and `E, U > 0` the completed system has exactly
one positive steady state with these totals. -/
theorem existsUnique_steady (he : 0 < ε) {E U : ℝ} (hE : 0 < E) (hU : 0 < U) :
    ∃! z, IsPosSteady (comp ε) z ∧ Etot z = E ∧ Utot z = U := by
  have hc : ContinuousOn (Uf ε E) (Icc 0 U) :=
    ((continuousOn_id.add (qf_continuousOn he)).add
      (continuousOn_const.mul (Hp_continuousOn he.le))).mono fun y hy => hy.1
  have hUU : U ≤ Uf ε E U := by
    have := qf_pos he.le hU; have := Hpoly_nonneg he.le hU.le
    unfold Uf Hp; nlinarith
  obtain ⟨y, hy, hyU⟩ := intermediate_value_Icc hU.le hc
    (show U ∈ Icc (Uf ε E 0) (Uf ε E U) by simp [Uf, qf_zero, Hp_zero]; exact ⟨hU.le, by simpa [Uf] using hUU⟩)
  have hy0 : 0 < y := by
    rcases hy.1.eq_or_lt with h | h
    · subst h; simp [Uf, qf_zero, Hp_zero] at hyU; linarith
    · exact h
  have hd := den_pos' he hy0.le
  have hDX := DX_pos he.le hy0.le hd
  set x := E / DX ε y
  have hx : 0 < x := div_pos hE hDX
  have hEt : Etot (recon ε x y) = E := by
    rw [(totals_recon he.le hy0.le hd).1]; exact div_mul_cancel₀ E hDX.ne'
  refine ⟨recon ε x y, ⟨(steady_iff he.le _).2 ⟨by simpa [recon] using hx,
    by simpa [recon] using hy0, by simp [recon]⟩, hEt, ?_⟩, ?_⟩
  · rw [(totals_recon he.le hy0.le hd).2, hEt]; exact hyU
  rintro z ⟨hz, hzE, hzU⟩
  obtain ⟨hz1, hz4, hzr⟩ := (steady_iff he.le z).1 hz
  have hd' := den_pos' he hz4.le
  obtain ⟨tE, tU⟩ := totals_recon (x := z 1) he.le hz4.le hd'
  rw [← hzr] at tE tU
  rw [hzE] at tU
  have hyy : z 4 = y := (Uf_strictMonoOn he hE.le).injOn (show z 4 ∈ Ici (0:ℝ) from hz4.le)
    (show y ∈ Ici (0:ℝ) from hy0.le) (by rw [Uf, ← tU, hzU, hyU])
  have hxx : z 1 = x := by
    rw [hzE, hyy] at tE; simp only [x]; field_simp; linarith
  rw [hzr, hxx, hyy]

/-! ### The idealized system `ε = 0` -/

lemma field_net (z : Fin 8 → ℝ) (i : Fin 8) : field net z i = field (comp 0) z i := by
  rw [comp_eq]; simp [field, List.map_append, List.sum_append]

lemma qf_zero_eps {y : ℝ} (hy : 0 < y) : qf 0 y = 3 / 4 := by
  simp [qf, h0]; field_simp

/-- `U = y + u + q + v` is a conservation law of the original network; it contains `Yp`. -/
lemma nontrivial : NontrivialIn net 6 := by
  refine nontrivial_of_conservation (w := ![0, 0, 0, 0, 1, 1, 1, 1]) ?_ (by simp)
  intro r hr
  simp [net] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Reaction.vec, Fin.sum_univ_succ]

/-- **Theorem 6.1, the idealized system.** At `ε = 0` every positive steady state has
`q = a* = 3/4` (nontrivial ACR in `Yp`), and positive steady states with totals `E, U` exist
exactly when `E > 0` and `U > 3/4`. -/
theorem original :
    HasACR net 6 (3 / 4) ∧ NontrivialIn net 6 ∧
    ∀ E U, (∃ z, IsPosSteady net z ∧ Etot z = E ∧ Utot z = U) ↔ 0 < E ∧ 3 / 4 < U := by
  have hnet : ∀ z, IsPosSteady net z ↔ IsPosSteady (comp 0) z := by
    intro z; simp only [IsPosSteady, field_net]
  have hq : ∀ z, IsPosSteady net z → z 6 = 3 / 4 := by
    intro z hz
    obtain ⟨hz1, hz4, hzr⟩ := (steady_iff le_rfl z).1 ((hnet z).1 hz)
    rw [hzr]; simp [recon]; exact qf_zero_eps hz4
  have hd0 : ∀ y : ℝ, 0 < y → 0 < y + h0 0 := fun y hy => by simp [h0]; exact hy
  have hex : ∀ E U, (∃ z, IsPosSteady net z ∧ Etot z = E ∧ Utot z = U) ↔ 0 < E ∧ 3 / 4 < U := by
    intro E U
    constructor
    · rintro ⟨z, hz, hzE, hzU⟩
      obtain ⟨hz1, hz4, hzr⟩ := (steady_iff le_rfl z).1 ((hnet z).1 hz)
      obtain ⟨tE, tU⟩ := totals_recon (x := z 1) le_rfl hz4.le (hd0 _ hz4)
      rw [← hzr] at tE tU
      have hDX := DX_pos le_rfl hz4.le (hd0 _ hz4)
      have hEpos : 0 < E := by rw [← hzE, tE]; positivity
      refine ⟨hEpos, ?_⟩
      rw [← hzU, tU, qf_zero_eps hz4, hzE]
      have := Hpoly_nonneg le_rfl hz4.le
      have : 0 < Hp 0 (z 4) := by
        simp only [Hp, h1, h2, d0, d1, h0]; norm_num; positivity
      nlinarith
    · rintro ⟨hE, hU⟩
      let F : ℝ → ℝ := fun y => y + 3 / 4 + E * Hp 0 y
      have hc : ContinuousOn F (Icc 0 U) :=
        ((continuousOn_id.add continuousOn_const).add
          (continuousOn_const.mul (Hp_continuousOn le_rfl))).mono fun y hy => hy.1
      have hFU : U ≤ F U := by
        have := Hpoly_nonneg (ε := 0) le_rfl (show (0:ℝ) ≤ U by linarith)
        simp only [F, Hp] at *; nlinarith
      obtain ⟨y, hy, hyU⟩ := intermediate_value_Icc (show (0:ℝ) ≤ U by linarith) hc
        (show U ∈ Icc (F 0) (F U) by simp only [F, Hp_zero]; exact ⟨by linarith, hFU⟩)
      have hy0 : 0 < y := by
        rcases hy.1.eq_or_lt with h | h
        · subst h; simp [F, Hp_zero] at hyU; linarith
        · exact h
      have hd := hd0 y hy0
      have hDX := DX_pos le_rfl hy0.le hd
      refine ⟨recon 0 (E / DX 0 y) y, (hnet _).2 ((steady_iff le_rfl _).2
        ⟨by simp [recon]; positivity, by simpa [recon] using hy0, by simp [recon]⟩), ?_, ?_⟩
      · rw [(totals_recon le_rfl hy0.le hd).1]; field_simp
      · rw [(totals_recon le_rfl hy0.le hd).2, (totals_recon le_rfl hy0.le hd).1, qf_zero_eps hy0]
        rw [← hyU]; simp only [F]; field_simp
  refine ⟨⟨?_, hq⟩, nontrivial, hex⟩
  obtain ⟨z, hz, -⟩ := (hex 1 1).2 ⟨one_pos, by norm_num⟩
  exact ⟨z, hz⟩

end Param

section Window

/-- Band edges `c± = (1 ± δ) a*`, `a* = 3/4`. -/
noncomputable def cp (δ : ℝ) : ℝ := (1 + δ) * (3 / 4)
noncomputable def cm (δ : ℝ) : ℝ := (1 - δ) * (3 / 4)

noncomputable def Bf (ε c : ℝ) : ℝ := 3 / 4 + ε ^ 2 / 6 - c
noncomputable def sf (ε c : ℝ) : ℝ := Real.sqrt (Bf ε c ^ 2 + 2 * c * ε * h0 ε)
/-- `w = ε y` at the band edge `c`. -/
noncomputable def wr (ε c : ℝ) : ℝ := -Bf ε c + sf ε c
/-- The value `y` with `q(y) = c`. -/
noncomputable def yr (ε c : ℝ) : ℝ := wr ε c / ε

/-- `λ` as a function of `y` along the ray `(E, U) = λ(1, r)`. -/
noncomputable def Lf (ε r y : ℝ) : ℝ := (y + qf ε y) / (r - Hp ε y)

/-- Admissibility of `λ` on the ray `(E, U) = λ(1, r)`. -/
def Adm (r δ ε l : ℝ) : Prop :=
  ∀ z, IsPosSteady (comp ε) z → Etot z = l → Utot z = r * l → z 6 ∈ Icc (cm δ) (cp δ)

/-- The window `Λ_δ(ε) = λ_ε(y₊)`. -/
noncomputable def Λ (r δ ε : ℝ) : ℝ := Lf ε r (yr ε (cp δ))

variable {ε c r δ : ℝ}

lemma sf_sq (he : 0 ≤ ε) (hc : 0 ≤ c) : sf ε c ^ 2 = Bf ε c ^ 2 + 2 * c * ε * h0 ε := by
  have := h0_nonneg he
  exact Real.sq_sqrt (by positivity)

lemma wr_quad (he : 0 ≤ ε) (hc : 0 ≤ c) :
    wr ε c ^ 2 / 2 + Bf ε c * wr ε c - c * ε * h0 ε = 0 := by
  have := sf_sq he hc; unfold wr; linear_combination this / 2

lemma Bf_lt_sf (he : 0 < ε) (hc : 0 < c) : Bf ε c < sf ε c := by
  have hh : 0 < h0 ε := by unfold h0; positivity
  unfold sf
  rcases lt_or_ge (Bf ε c) 0 with h | h
  · exact lt_of_lt_of_le h (Real.sqrt_nonneg _)
  · rw [Real.lt_sqrt h]
    have : 0 < 2 * c * ε * h0 ε := by positivity
    linarith

lemma wr_pos (he : 0 < ε) (hc : 0 < c) : 0 < wr ε c := by
  have := Bf_lt_sf he hc; unfold wr; linarith

lemma yr_pos (he : 0 < ε) (hc : 0 < c) : 0 < yr ε c := div_pos (wr_pos he hc) he

lemma qf_yr (he : 0 < ε) (hc : 0 < c) : qf ε (yr ε c) = c := by
  have hy := yr_pos he hc
  have hd := den_pos' he hy.le
  have hq := wr_quad he.le hc.le
  unfold qf; rw [div_eq_iff hd.ne']
  have key : yr ε c * (3 / 4 + ε * yr ε c / 2 + ε ^ 2 / 6) - c * (yr ε c + h0 ε) =
      (wr ε c ^ 2 / 2 + Bf ε c * wr ε c - c * ε * h0 ε) / ε := by
    unfold yr Bf; field_simp; ring
  rw [hq, zero_div] at key; linarith

lemma Lf_strictMonoOn (he : 0 < ε) (hr : 1 ≤ r) : StrictMonoOn (Lf ε r) (Ici 0) := by
  intro y hy y' hy' hlt
  have hH := Hpoly_strictMonoOn he.le hy hy' hlt
  have hH1 := Hpoly_lt_one he.le (show (0:ℝ) ≤ y' from hy')
  have hq := qf_strictMonoOn he hy hy' hlt
  have hq0 : 0 ≤ qf ε y := by
    have : (0:ℝ) ≤ y := hy
    rcases this.eq_or_lt with h | h
    · rw [← h, qf_zero]
    · exact (qf_pos he.le h).le
  have hy0 : (0:ℝ) ≤ y := hy
  simp only [Lf, Hp] at *
  have hdn : 0 < r - (h1 ε * y' + h2 ε * y' ^ 2) / (d0 ε + d1 ε * y' + h2 ε * y' ^ 2) := by
    linarith
  calc (y + qf ε y) / (r - (h1 ε * y + h2 ε * y ^ 2) / (d0 ε + d1 ε * y + h2 ε * y ^ 2))
      ≤ (y + qf ε y) / (r - (h1 ε * y' + h2 ε * y' ^ 2) / (d0 ε + d1 ε * y' + h2 ε * y' ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hdn (by linarith)
    _ < (y' + qf ε y') / (r - (h1 ε * y' + h2 ε * y' ^ 2) / (d0 ε + d1 ε * y' + h2 ε * y' ^ 2)) :=
        div_lt_div_of_pos_right (by linarith) hdn

/-- A steady state on the ray has `λ = λ_ε(y)` and `q = q(y)`. -/
lemma ray_steady (he : 0 < ε) (hr : 1 ≤ r) {z : Fin 8 → ℝ} (hz : IsPosSteady (comp ε) z)
    {l : ℝ} (hE : Etot z = l) (hU : Utot z = r * l) :
    l = Lf ε r (z 4) ∧ z 6 = qf ε (z 4) := by
  obtain ⟨hz1, hz4, hzr⟩ := (steady_iff he.le z).1 hz
  obtain ⟨tE, tU⟩ := totals_recon (x := z 1) he.le hz4.le (den_pos' he hz4.le)
  rw [← hzr] at tE tU
  refine ⟨?_, by rw [hzr]; simp [recon]⟩
  have h1 := Hpoly_lt_one he.le hz4.le
  have hden : 0 < r - Hp ε (z 4) := by simp only [Hp]; linarith
  rw [Lf, eq_div_iff hden.ne']
  rw [hE, hU] at tU; linarith

lemma adm_iff (he : 0 < ε) (hr : 1 ≤ r) (hδ : 0 < δ) (hδ1 : δ < 1) {l : ℝ} (hl : 0 < l) :
    Adm r δ ε l ↔ l ∈ Icc (Lf ε r (yr ε (cm δ))) (Lf ε r (yr ε (cp δ))) := by
  have hcm : 0 < cm δ := by unfold cm; nlinarith
  have hcp : 0 < cp δ := by unfold cp; positivity
  obtain ⟨z, ⟨hz, hzE, hzU⟩, huniq⟩ :=
    existsUnique_steady he (E := l) (U := r * l) hl (by nlinarith)
  obtain ⟨hl', hq⟩ := ray_steady he hr hz hzE hzU
  have hz4 := hz.1 4
  have mz : z 4 ∈ Ici (0:ℝ) := hz4.le
  have mm : yr ε (cm δ) ∈ Ici (0:ℝ) := (yr_pos he hcm).le
  have mp : yr ε (cp δ) ∈ Ici (0:ℝ) := (yr_pos he hcp).le
  have hQ := qf_strictMonoOn he
  have hL := Lf_strictMonoOn he hr
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h z hz hzE hzU
    rw [hq, ← qf_yr he hcm] at h1
    rw [hq, ← qf_yr he hcp] at h2
    rw [hl']
    exact ⟨hL.monotoneOn mm mz ((hQ.le_iff_le mm mz).1 h1),
      hL.monotoneOn mz mp ((hQ.le_iff_le mz mp).1 h2)⟩
  · rintro ⟨h1, h2⟩ z' hz' hz'E hz'U
    have := huniq z' ⟨hz', hz'E, hz'U⟩
    subst this
    rw [hl'] at h1 h2
    rw [hq]
    constructor
    · rw [← qf_yr he hcm]; exact hQ.monotoneOn mm mz ((hL.le_iff_le mm mz).1 h1)
    · rw [← qf_yr he hcp]; exact hQ.monotoneOn mz mp ((hL.le_iff_le mz mp).1 h2)

end Window

section Limits

/-- `s* = 3δ/2`. -/
noncomputable def sstar (δ : ℝ) : ℝ := 3 / 2 * δ
/-- `h* = (1 + s*)/(3 + s*)`. -/
noncomputable def hstar (δ : ℝ) : ℝ := (1 + sstar δ) / (3 + sstar δ)

variable {ε c r δ : ℝ}

lemma tendsto_right {f : ℝ → ℝ} (hf : Continuous f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

lemma cont_h0 : Continuous h0 := by unfold h0; fun_prop
lemma cont_h1 : Continuous h1 := by unfold h1 h0; fun_prop
lemma cont_h2 : Continuous h2 := by unfold h2; fun_prop
lemma cont_d0 : Continuous d0 := by unfold d0 h0; fun_prop
lemma cont_d1 : Continuous d1 := by unfold d1 h1 h0; fun_prop
lemma cont_Bf (c : ℝ) : Continuous fun ε => Bf ε c := by unfold Bf; fun_prop
lemma cont_sf (c : ℝ) : Continuous fun ε => sf ε c := by unfold sf Bf h0; fun_prop
lemma cont_wr (c : ℝ) : Continuous fun ε => wr ε c := by unfold wr sf Bf h0; fun_prop

lemma wr_zero_cp (hδ : 0 < δ) : wr 0 (cp δ) = sstar δ := by
  have : Bf 0 (cp δ) = -(3 / 4 * δ) := by unfold Bf cp; ring
  simp only [wr, sf, this, h0]
  simp
  rw [Real.sqrt_sq (by positivity)]; unfold sstar; ring

lemma sstar_pos (hδ : 0 < δ) : 0 < sstar δ := by unfold sstar; positivity

/-- `H(w/ε)` written in the variable `w = ε y`. -/
noncomputable def Hw (ε w : ℝ) : ℝ :=
  (h1 ε * w + (2 + ε / 2) * w ^ 2) / (ε * d0 ε + d1 ε * w + (2 + ε / 2) * w ^ 2)

lemma Hp_div (he : 0 < ε) {w : ℝ} (hw : 0 ≤ w) : Hp ε (w / ε) = Hw ε w := by
  have hD := Dpoly_pos he.le (div_nonneg hw he.le)
  have hD' : 0 < ε * d0 ε + d1 ε * w + (2 + ε / 2) * w ^ 2 := by
    have := d0_pos he.le; have := h1_pos he.le; have := h1_lt_d1 he.le
    have : 0 ≤ d1 ε := by linarith
    positivity
  unfold Hp Hw
  rw [div_eq_div_iff hD.ne' hD'.ne']
  unfold h2; field_simp

lemma eps_Λ (he : 0 < ε) (hδ : 0 < δ) :
    ε * Λ r δ ε = (wr ε (cp δ) + ε * cp δ) / (r - Hw ε (wr ε (cp δ))) := by
  have hc : 0 < cp δ := by unfold cp; positivity
  have hw := wr_pos he hc
  unfold Λ Lf
  rw [qf_yr he hc, yr, Hp_div he hw.le]
  rw [mul_div_assoc']; congr 1; field_simp

/-- **Theorem 6.1, the limit (6.2).** `ε Λ_δ(ε) → s*/(r - h*)`. -/
theorem tendsto_eps_Λ (hr : 1 ≤ r) (hδ : 0 < δ) :
    Tendsto (fun ε => ε * Λ r δ ε) (𝓝[>] 0) (𝓝 (sstar δ / (r - hstar δ))) := by
  have hs := sstar_pos hδ
  have hw : Tendsto (fun ε => wr ε (cp δ)) (𝓝[>] 0) (𝓝 (sstar δ)) := by
    rw [← wr_zero_cp hδ]; exact tendsto_right (cont_wr _)
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_right continuous_id
  have hN : Tendsto (fun ε => h1 ε * wr ε (cp δ) + (2 + ε / 2) * wr ε (cp δ) ^ 2) (𝓝[>] 0)
      (𝓝 (h1 0 * sstar δ + (2 + 0 / 2) * sstar δ ^ 2)) :=
    ((tendsto_right cont_h1).mul hw).add (((tendsto_const_nhds.add (hid.div_const 2))).mul
      (hw.pow 2))
  have hD : Tendsto (fun ε => ε * d0 ε + d1 ε * wr ε (cp δ) + (2 + ε / 2) * wr ε (cp δ) ^ 2)
      (𝓝[>] 0) (𝓝 (0 * d0 0 + d1 0 * sstar δ + (2 + 0 / 2) * sstar δ ^ 2)) :=
    ((hid.mul (tendsto_right cont_d0)).add ((tendsto_right cont_d1).mul hw)).add
      ((tendsto_const_nhds.add (hid.div_const 2)).mul (hw.pow 2))
  have e1 : h1 0 = 2 := by simp [h1, h0]
  have e0 : d1 0 = 6 := by simp [d1, h1, h0]; norm_num
  have hD0 : 0 * d0 0 + d1 0 * sstar δ + (2 + 0 / 2) * sstar δ ^ 2 ≠ 0 := by
    rw [e0]; simp only [zero_mul, zero_add, zero_div, add_zero]; positivity
  have hHw := hN.div hD hD0
  have hval : (h1 0 * sstar δ + (2 + 0 / 2) * sstar δ ^ 2) /
      (0 * d0 0 + d1 0 * sstar δ + (2 + 0 / 2) * sstar δ ^ 2) = hstar δ := by
    rw [e1, e0]; simp only [zero_mul, zero_add, zero_div, add_zero]; unfold hstar
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [hval] at hHw
  have hh1 : hstar δ < 1 := by unfold hstar; rw [div_lt_one (by positivity)]; linarith
  have hlim := (hw.add (hid.mul_const (cp δ))).div (tendsto_const_nhds.sub hHw)
    (show r - hstar δ ≠ 0 by linarith)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (eps_Λ he hδ).symm

/-- The lower edge of the admissible interval tends to `c₋/r`. -/
lemma tendsto_lower (hr : 1 ≤ r) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ε => Lf ε r (yr ε (cm δ))) (𝓝[>] 0) (𝓝 (cm δ / r)) := by
  have hc : 0 < cm δ := by unfold cm; nlinarith
  have hB : ∀ ε, 0 ≤ ε → 3 / 4 * δ ≤ Bf ε (cm δ) := by
    intro ε he; unfold Bf cm; nlinarith [sq_nonneg ε]
  -- `y₋ = 2 c₋ h₀ / (s + B)`
  set ym : ℝ → ℝ := fun ε => 2 * cm δ * h0 ε / (sf ε (cm δ) + Bf ε (cm δ))
  have hym : ∀ ε, 0 < ε → yr ε (cm δ) = ym ε := by
    intro ε he
    have hpos : 0 < sf ε (cm δ) + Bf ε (cm δ) := by
      have := hB ε he.le; have := Real.sqrt_nonneg (Bf ε (cm δ) ^ 2 + 2 * cm δ * ε * h0 ε)
      unfold sf; linarith
    have hsq := sf_sq he.le hc.le
    simp only [ym, yr, wr]
    rw [div_eq_div_iff he.ne' hpos.ne']
    linear_combination hsq
  have hden0 : sf 0 (cm δ) + Bf 0 (cm δ) ≠ 0 := by
    have := hB 0 le_rfl; have := Real.sqrt_nonneg (Bf 0 (cm δ) ^ 2 + 2 * cm δ * 0 * h0 0)
    unfold sf; have : 0 < 3 / 4 * δ := by positivity
    linarith
  have hy : Tendsto ym (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_right cont_h0).const_mul (2 * cm δ)).div
      ((tendsto_right (cont_sf (cm δ))).add (tendsto_right (cont_Bf (cm δ)))) hden0
    simpa [h0] using this
  have hH : Tendsto (fun ε => Hp ε (ym ε)) (𝓝[>] 0) (𝓝 0) := by
    have hN : Tendsto (fun ε => h1 ε * ym ε + h2 ε * ym ε ^ 2) (𝓝[>] 0)
        (𝓝 (h1 0 * 0 + h2 0 * 0 ^ 2)) :=
      ((tendsto_right cont_h1).mul hy).add ((tendsto_right cont_h2).mul (hy.pow 2))
    have hD : Tendsto (fun ε => d0 ε + d1 ε * ym ε + h2 ε * ym ε ^ 2) (𝓝[>] 0)
        (𝓝 (d0 0 + d1 0 * 0 + h2 0 * 0 ^ 2)) :=
      ((tendsto_right cont_d0).add ((tendsto_right cont_d1).mul hy)).add
        ((tendsto_right cont_h2).mul (hy.pow 2))
    have := hN.div hD (by simp [d0, h0])
    simpa [Hp] using this
  have hr0 : r - 0 ≠ 0 := by linarith
  have hlim := (hy.add (tendsto_const_nhds (x := cm δ))).div
    ((tendsto_const_nhds (x := r)).sub hH) hr0
  simp only [zero_add, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he : 0 < ε := he
  simp only [Lf]
  rw [qf_yr he hc, hym ε he]
  rfl

/-- **Theorem 6.1, the window.** Along the ray `(E, U) = λ(1, r)`, `r ≥ 1`, for any fixed
`λ₁ > 3/(4r)` and every `0 < δ < 1`: for all small `ε > 0` the window is `Λ_δ(ε) = λ_ε(y₊)`, and
`ε Λ_δ(ε) → s*/(r - h*)`. -/
theorem window (hr : 1 ≤ r) (hδ : 0 < δ) (hδ1 : δ < 1) {l₁ : ℝ} (hl₁ : 3 / (4 * r) < l₁) :
    (∀ᶠ ε in 𝓝[>] 0, IsFiniteWindow (Adm r δ ε) l₁ (Λ r δ ε)) ∧
    Tendsto (fun ε => ε * Λ r δ ε) (𝓝[>] 0) (𝓝 (sstar δ / (r - hstar δ))) := by
  refine ⟨?_, tendsto_eps_Λ hr hδ⟩
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l₁ := lt_trans (by positivity) hl₁
  have hlow : ∀ᶠ ε in 𝓝[>] 0, Lf ε r (yr ε (cm δ)) < l₁ := by
    have : cm δ / r < l₁ := by
      have : cm δ / r < 3 / (4 * r) := by
        unfold cm; rw [div_lt_div_iff₀ hr0 (by positivity)]; nlinarith
      linarith
    exact (tendsto_lower hr hδ hδ1).eventually (gt_mem_nhds this)
  have hup : ∀ᶠ ε in 𝓝[>] 0, l₁ < Λ r δ ε := by
    have hL : 0 < sstar δ / (r - hstar δ) := by
      have hh1 : hstar δ < 1 := by
        unfold hstar; rw [div_lt_one (by have := sstar_pos hδ; positivity)]; linarith
      exact div_pos (sstar_pos hδ) (by linarith)
    have hlim := (tendsto_eps_Λ hr hδ).sub (tendsto_right (f := fun ε : ℝ => ε * l₁)
      (by fun_prop))
    simp only [zero_mul, sub_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hL), self_mem_nhdsWithin] with ε h he
    have he : 0 < ε := he
    have : 0 < ε * (Λ r δ ε - l₁) := by linarith [mul_sub ε (Λ r δ ε) l₁]
    have := (pos_iff_pos_of_mul_pos this).1 he
    linarith
  filter_upwards [hlow, hup, self_mem_nhdsWithin] with ε hlo hu he
  have he : 0 < ε := he
  refine ⟨hu.le, ?_, ?_⟩
  · intro l hl
    exact (adm_iff he hr hδ hδ1 (hl0.trans_le hl.1)).2 ⟨by linarith [hl.1], hl.2⟩
  · intro Λ' hΛ' hall
    have hΛ'1 : l₁ ≤ Λ' := le_trans hu.le hΛ'.le
    have := (adm_iff he hr hδ hδ1 (hl0.trans_le hΛ'1)).1 (hall Λ' ⟨hΛ'1, le_rfl⟩)
    exact absurd this.2 (not_le.2 hΛ')

/-- The numerical values quoted after Theorem 6.1 (`δ = 1/10`). -/
theorem limit_values :
    sstar (1 / 10) / (10 - hstar (1 / 10)) = 189 / 12140 ∧
    sstar (1 / 10) / (35 - hstar (1 / 10)) = 189 / 43640 := by
  unfold sstar hstar sstar; norm_num

end Limits

end ACR.EnvZ
