import ACRLifetime.Minimal

/-!
# Every positive rational exponent occurs (Theorem 5.2 of arXiv:2612.01996)

Species `A = 0`, `B = 1`, `Y = 2`, `C = 3`. For `k, m ≥ 1` the network
`kB → kA`, `kA + kB → 2kB`, `A + mY ⇄ C`, all rate constants `1`, completed with rate constant
`ε` on the reverses of the first two.
-/

open Filter Topology Set

namespace ACR.Realize

variable (k m : ℕ)

def r1 : Reaction 4 := ⟨![0, k, 0, 0], ![k, 0, 0, 0], 1⟩
def r2 : Reaction 4 := ⟨![k, k, 0, 0], ![0, 2 * k, 0, 0], 1⟩
def rbind : Reaction 4 := ⟨![1, 0, m, 0], ![0, 0, 0, 1], 1⟩
def runbind : Reaction 4 := ⟨![0, 0, 0, 1], ![1, 0, m, 0], 1⟩

def net : List (Reaction 4) := [r1 k, r2 k, rbind m, runbind m]

def comp (ε : ℝ) : List (Reaction 4) := completion (net k m) (fun _ => 1) ε

variable {k m}

lemma vec_ne {a b c d a' b' c' d' : ℕ} (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c' ∨ d ≠ d') :
    (![a, b, c, d] : Fin 4 → ℕ) ≠ ![a', b', c', d'] := by
  intro hv
  have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  simp at h0 h1 h2 h3
  omega

lemma comp_eq (hk : 0 < k) (ε : ℝ) : comp k m ε = net k m ++
    [⟨![k, 0, 0, 0], ![0, k, 0, 0], ε * 1⟩, ⟨![0, 2 * k, 0, 0], ![k, k, 0, 0], ε * 1⟩] := by
  have n1 : ¬ hasReverse (net k m) (r1 k) := by
    rintro ⟨r', hr', h1, h2⟩
    simp [net] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;>
      simp only [r1, r2, rbind, runbind] at h1 h2 <;> first
        | exact vec_ne (by omega) h1 | exact vec_ne (by omega) h2
  have n2 : ¬ hasReverse (net k m) (r2 k) := by
    rintro ⟨r', hr', h1, h2⟩
    simp [net] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;>
      simp only [r1, r2, rbind, runbind] at h1 h2 <;> exact vec_ne (by omega) h1
  have y3 : hasReverse (net k m) (rbind m) := ⟨runbind m, by simp [net], rfl, rfl⟩
  have y4 : hasReverse (net k m) (runbind m) := ⟨rbind m, by simp [net], rfl, rfl⟩
  have hf : (net k m).filter (fun r => decide ¬ hasReverse (net k m) r) = [r1 k, r2 k] := by
    show List.filter _ [r1 k, r2 k, rbind m, runbind m] = _
    simp only [List.filter_cons, n1, n2, y3, y4, not_false_eq_true, not_true_eq_false,
      decide_true, decide_false, List.filter_nil, if_true, if_false, Bool.false_eq_true]
  rw [comp, completion, hf]
  simp [r1, r2]

/-- The net rate `G` of the `kB → kA` channel (per unit of `k`). -/
def G (ε a b : ℝ) : ℝ := b ^ k - a ^ k * b ^ k - ε * a ^ k + ε * b ^ (2 * k)

lemma field_comp (hk : 0 < k) (ε : ℝ) (x : Fin 4 → ℝ) :
    field (comp k m ε) x 0 = k * G (k := k) ε (x 0) (x 1) - x 0 * x 2 ^ m + x 3 ∧
    field (comp k m ε) x 1 = -(k * G (k := k) ε (x 0) (x 1)) ∧
    field (comp k m ε) x 2 = -(m * (x 0 * x 2 ^ m - x 3)) ∧
    field (comp k m ε) x 3 = x 0 * x 2 ^ m - x 3 := by
  rw [comp_eq hk]
  simp [field, mono, net, r1, r2, rbind, runbind, G, Fin.prod_univ_four]
  (repeat' constructor) <;> ring

lemma field_net (x : Fin 4 → ℝ) :
    field (net k m) x 1 = -(k * G (k := k) 0 (x 0) (x 1)) ∧
    field (net k m) x 3 = x 0 * x 2 ^ m - x 3 := by
  simp [field, mono, net, r1, r2, rbind, runbind, G, Fin.prod_univ_four]
  constructor <;> ring

section Analysis

/-- `φ_ε(s) = s(1 + εs)/(ε + s)`, so that steady states satisfy `a^k = φ_ε(b^k)`. -/
noncomputable abbrev φ (ε s : ℝ) : ℝ := Minimal.aOf 1 1 1 1 ε s

/-- The steady-state value `a(b) = φ_ε(b^k)^{1/k}`. -/
noncomputable def abar (k : ℕ) (ε b : ℝ) : ℝ := φ ε (b ^ k) ^ ((k : ℝ)⁻¹)

/-- `λ(b) = a + b + a (m(a + b))^m` along the ray `U = mT`. -/
noncomputable def lam (k m : ℕ) (ε b : ℝ) : ℝ :=
  abar k ε b + b + abar k ε b * ((m : ℝ) * (abar k ε b + b)) ^ m

variable {ε : ℝ}

lemma params (he : 0 < ε) : Minimal.Params 1 1 1 1 ε := ⟨one_pos, one_pos, one_pos, one_pos, he⟩

lemma φ_nonneg (he : 0 < ε) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ φ ε s := Minimal.aOf_nonneg (params he) hs

lemma abar_nonneg (he : 0 < ε) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ abar k ε b :=
  Real.rpow_nonneg (φ_nonneg he (pow_nonneg hb _)) _

lemma abar_pos (he : 0 < ε) {b : ℝ} (hb : 0 < b) : 0 < abar k ε b :=
  Real.rpow_pos_of_pos (Minimal.aOf_pos (params he) (pow_pos hb _)) _

lemma abar_pow (hk : 0 < k) (he : 0 < ε) {b : ℝ} (hb : 0 ≤ b) :
    abar k ε b ^ k = φ ε (b ^ k) :=
  Real.rpow_inv_natCast_pow (φ_nonneg he (pow_nonneg hb _)) hk.ne'

lemma abar_one (he : 0 < ε) : abar k ε 1 = 1 := by
  simp only [abar, one_pow, Minimal.aOf]
  rw [show (1:ℝ) * (1 + ε * 1 * 1) / (ε * 1 + 1 * 1) = 1 by field_simp; ring, Real.one_rpow]

lemma abar_zero (hk : 0 < k) : abar k ε 0 = 0 := by
  simp [abar, Minimal.aOf, zero_pow hk.ne', Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hk.ne'))]

lemma abar_strictMonoOn (hk : 0 < k) (he : 0 < ε) : StrictMonoOn (abar k ε) (Ici 0) := by
  intro b hb b' hb' hlt
  simp only [mem_Ici] at hb hb'
  have h1 : b ^ k < b' ^ k := pow_lt_pow_left₀ hlt hb hk.ne'
  have h2 := Minimal.aOf_strictMonoOn (params he) (show b ^ k ∈ Ici (0:ℝ) from pow_nonneg hb _)
    (show b' ^ k ∈ Ici (0:ℝ) from pow_nonneg hb' _) h1
  exact Real.rpow_lt_rpow (φ_nonneg he (pow_nonneg hb _)) h2 (by positivity)

lemma abar_continuousOn (he : 0 < ε) : ContinuousOn (abar k ε) (Ici 0) := by
  have hφ : ContinuousOn (fun b : ℝ => φ ε (b ^ k)) (Ici 0) :=
    (Minimal.aOf_continuousOn (params he)).comp (continuous_pow k).continuousOn
      (fun b hb => pow_nonneg (show (0:ℝ) ≤ b from hb) _)
  exact hφ.rpow_const fun _ _ => Or.inr (by positivity)

lemma lam_strictMonoOn (hk : 0 < k) (he : 0 < ε) : StrictMonoOn (lam k m ε) (Ici 0) := by
  intro b hb b' hb' hlt
  have hb0 : (0:ℝ) ≤ b := hb
  have hb0' : (0:ℝ) ≤ b' := hb'
  have ha := abar_strictMonoOn hk he hb hb' hlt
  have h0 := abar_nonneg (k := k) he hb0
  have hp : ((m : ℝ) * (abar k ε b + b)) ^ m ≤ ((m : ℝ) * (abar k ε b' + b')) ^ m :=
    pow_le_pow_left₀ (by positivity) (by gcongr) m
  have : abar k ε b * ((m : ℝ) * (abar k ε b + b)) ^ m ≤
      abar k ε b' * ((m : ℝ) * (abar k ε b' + b')) ^ m :=
    mul_le_mul ha.le hp (by positivity) (abar_nonneg he hb0')
  unfold lam; linarith

lemma lam_continuousOn (he : 0 < ε) : ContinuousOn (lam k m ε) (Ici 0) := by
  have ha := abar_continuousOn (k := k) he
  unfold lam
  exact (ha.add continuousOn_id).add (ha.mul ((continuousOn_const.mul (ha.add continuousOn_id)).pow m))

lemma lam_zero (hk : 0 < k) : lam k m ε 0 = 0 := by simp [lam, abar_zero hk]

lemma le_lam (he : 0 < ε) {b : ℝ} (hb : 0 ≤ b) : b ≤ lam k m ε b := by
  have := abar_nonneg (k := k) he hb
  unfold lam; have : 0 ≤ abar k ε b * ((m : ℝ) * (abar k ε b + b)) ^ m := by positivity
  linarith

lemma lam_one (he : 0 < ε) : lam k m ε 1 = 2 + (2 * m) ^ m := by
  simp only [lam, abar_one he]; ring

/-- Positive steady states of the completion. -/
lemma steady_iff (hk : 0 < k) (he : 0 < ε) (z : Fin 4 → ℝ) :
    IsPosSteady (comp k m ε) z ↔
      0 < z 1 ∧ 0 < z 2 ∧ z 0 = abar k ε (z 1) ∧ z 3 = z 0 * z 2 ^ m := by
  obtain ⟨f0, f1, f2, f3⟩ := field_comp (m := m) hk ε z
  have hden : ∀ b : ℝ, 0 ≤ b → 0 < b ^ k + ε := fun b hb => by positivity
  have hG : ∀ a b : ℝ, 0 < a → 0 < b → (G (k := k) ε a b = 0 ↔ a = abar k ε b) := by
    intro a b ha hb
    have hφ : φ ε (b ^ k) = b ^ k * (1 + ε * b ^ k) / (b ^ k + ε) := by
      simp only [Minimal.aOf]; congr 1 <;> ring
    constructor
    · intro h
      have hak : a ^ k = φ ε (b ^ k) := by
        rw [hφ, eq_div_iff (hden b hb.le).ne']; unfold G at h; rw [mul_comm 2 k, pow_mul] at h
        linear_combination -h
      rw [abar, ← hak, Real.pow_rpow_inv_natCast ha.le hk.ne']
    · intro h
      have hak : a ^ k = φ ε (b ^ k) := by rw [h]; exact abar_pow hk he hb.le
      rw [hφ, eq_div_iff (hden b hb.le).ne'] at hak
      unfold G; rw [mul_comm 2 k, pow_mul]; linear_combination -hak
  constructor
  · rintro ⟨hpos, hf⟩
    have e1 := hf 1; rw [f1] at e1
    have e3 := hf 3; rw [f3] at e3
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have hG0 : G (k := k) ε (z 0) (z 1) = 0 := by
      have : (k : ℝ) * G (k := k) ε (z 0) (z 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hk'
    exact ⟨hpos 1, hpos 2, (hG _ _ (hpos 0) (hpos 1)).1 hG0, by linarith⟩
  · rintro ⟨h1, h2, h0, h3⟩
    have ha : 0 < z 0 := h0 ▸ abar_pos he h1
    have hG0 := (hG _ _ ha h1).2 h0
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact ha
      · exact h1
      · exact h2
      · change 0 < z 3; rw [h3]; positivity
    · fin_cases i
      · simp [f0, hG0, h3]
      · simp [f1, hG0]
      · simp [f2, h3]
      · simp [f3, h3]

/-- On the ray `(T, U) = λ(1, m)`, a positive steady state satisfies `λ = λ(b)`. -/
lemma ray_lam (hk : 0 < k) (he : 0 < ε) {z : Fin 4 → ℝ} (hz : IsPosSteady (comp k m ε) z) {l : ℝ}
    (hT : z 0 + z 1 + z 3 = l) (hU : z 2 + m * z 3 = m * l) :
    z 0 = abar k ε (z 1) ∧ lam k m ε (z 1) = l := by
  obtain ⟨h1, h2, h0, h3⟩ := (steady_iff hk he z).1 hz
  refine ⟨h0, ?_⟩
  have hy : z 2 = m * (z 0 + z 1) := by
    have : z 2 = m * l - m * z 3 := by linarith
    rw [this, ← hT]; ring
  rw [← hT, lam, ← h0, h3, hy]

/-- **Theorem 5.2, uniqueness.** For every `ε > 0` and `λ > 0` the ray `(T, U) = λ(1, m)` carries
exactly one positive steady state. -/
theorem existsUnique_on_ray (hk : 0 < k) (hm : 0 < m) (he : 0 < ε) {l : ℝ} (hl : 0 < l) :
    ∃! z : Fin 4 → ℝ, IsPosSteady (comp k m ε) z ∧ z 0 + z 1 + z 3 = l ∧
      z 2 + m * z 3 = m * l := by
  have hc : ContinuousOn (lam k m ε) (Icc 0 l) := (lam_continuousOn he).mono fun x hx => hx.1
  obtain ⟨b, hb, hbl⟩ := intermediate_value_Icc hl.le hc
    (show l ∈ Icc (lam k m ε 0) (lam k m ε l) by rw [lam_zero hk]; exact ⟨hl.le, le_lam he hl.le⟩)
  have hb0 : 0 < b := by
    rcases hb.1.eq_or_lt with h | h
    · subst h; rw [lam_zero hk] at hbl; linarith
    · exact h
  have ha := abar_pos (k := k) he hb0
  set a := abar k ε b with ha_def
  refine ⟨![a, b, m * (a + b), a * (m * (a + b)) ^ m], ⟨(steady_iff hk he _).2
    ⟨by simpa using hb0, ?_, by simp [a], by simp⟩, ?_, ?_⟩, ?_⟩
  · simp; have : (0:ℝ) < m := by exact_mod_cast hm
    positivity
  · simp; rw [← hbl, lam]
  · simp; rw [← hbl, lam]; ring
  rintro z ⟨hz, hzT, hzU⟩
  obtain ⟨h0, hl'⟩ := ray_lam hk he hz hzT hzU
  have h1 := hz.1 1
  have hb1 := (lam_strictMonoOn (m := m) hk he).injOn (show z 1 ∈ Ici (0:ℝ) from h1.le)
    (show b ∈ Ici (0:ℝ) from hb0.le) (hl'.trans hbl.symm)
  obtain ⟨-, h2, -, h3⟩ := (steady_iff hk he z).1 hz
  have hy : z 2 = m * (z 0 + z 1) := by
    have : z 2 = m * l - m * z 3 := by linarith
    rw [this, ← hzT]; ring
  ext i; fin_cases i
  · simp [h0, hb1, a]
  · simp [hb1]
  · simp [hy, h0, hb1, a]
  · simp [h3, hy, h0, hb1, a]

end Analysis

section Window

variable {δ ε : ℝ}

/-- `η = (1 + δ)^k - 1`. -/
noncomputable def η (k : ℕ) (δ : ℝ) : ℝ := (1 + δ) ^ k - 1

/-- `s₊ = b₊^k`, the positive root of `ε s² - η s - ε (1 + δ)^k = 0`. -/
noncomputable def splus (k : ℕ) (δ ε : ℝ) : ℝ :=
  (η k δ + Real.sqrt (η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k)) / (2 * ε)

/-- `b₊`, the value of `b` at which `a = 1 + δ`. -/
noncomputable def bplus (k : ℕ) (δ ε : ℝ) : ℝ := splus k δ ε ^ ((k : ℝ)⁻¹)

/-- The window `Λ_δ(ε) = λ(b₊)`. -/
noncomputable def Λ (k m : ℕ) (δ ε : ℝ) : ℝ := lam k m ε (bplus k δ ε)

/-- Admissibility of `λ` on the ray `(T, U) = λ(1, m)` with `a* = 1`. -/
def Adm (k m : ℕ) (δ ε l : ℝ) : Prop :=
  ∀ z, IsPosSteady (comp k m ε) z → z 0 + z 1 + z 3 = l → z 2 + m * z 3 = m * l →
    z 0 ∈ Icc (1 - δ) (1 + δ)

lemma η_pos (hk : 0 < k) (hδ : 0 < δ) : 0 < η k δ := by
  unfold η
  have : (1:ℝ) < (1 + δ) ^ k := one_lt_pow₀ (by linarith) hk.ne'
  linarith

lemma splus_quad (he : 0 < ε) (hδ : 0 < δ) :
    ε * splus k δ ε ^ 2 - η k δ * splus k δ ε - ε * (1 + δ) ^ k = 0 := by
  have hD : 0 ≤ η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k := by positivity
  set q := Real.sqrt (η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k)
  have hq : q ^ 2 = η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k := Real.sq_sqrt hD
  have h1 : 2 * ε * splus k δ ε - η k δ = q := by
    have : splus k δ ε * (2 * ε) = η k δ + q := div_mul_cancel₀ _ (by positivity)
    linarith
  have h2 : 4 * ε * (ε * splus k δ ε ^ 2 - η k δ * splus k δ ε - ε * (1 + δ) ^ k) =
      (2 * ε * splus k δ ε - η k δ) ^ 2 - (η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k) := by ring
  rw [h1, hq, sub_self] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by positivity)

lemma splus_pos (hk : 0 < k) (he : 0 < ε) (hδ : 0 < δ) : 0 < splus k δ ε := by
  have := η_pos hk hδ; unfold splus; positivity

lemma eps_splus (he : 0 < ε) :
    ε * splus k δ ε = (η k δ + Real.sqrt (η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k)) / 2 := by
  unfold splus; field_simp

lemma abar_bplus (hk : 0 < k) (he : 0 < ε) (hδ : 0 < δ) : abar k ε (bplus k δ ε) = 1 + δ := by
  have hs := splus_pos hk he hδ
  have hq := splus_quad (k := k) he hδ
  have hpow : bplus k δ ε ^ k = splus k δ ε := Real.rpow_inv_natCast_pow hs.le hk.ne'
  have hφ : φ ε (splus k δ ε) = (1 + δ) ^ k := by
    simp only [Minimal.aOf]
    rw [div_eq_iff (by positivity)]
    unfold η at hq; linear_combination hq
  rw [abar, hpow, hφ, Real.pow_rpow_inv_natCast (by linarith) hk.ne']

lemma one_lt_bplus (hk : 0 < k) (he : 0 < ε) (hδ : 0 < δ) : 1 < bplus k δ ε := by
  have hb : 0 ≤ bplus k δ ε := Real.rpow_nonneg (splus_pos hk he hδ).le _
  by_contra h; push_neg at h
  have := (abar_strictMonoOn hk he).monotoneOn (show bplus k δ ε ∈ Ici (0:ℝ) from hb)
    (show (1:ℝ) ∈ Ici 0 by norm_num) h
  rw [abar_bplus hk he hδ, abar_one he] at this; linarith

/-- **Theorem 5.2, the window.** For every `ε > 0`, the window along the ray starting at
`λ₁ = 2 + (2m)^m` is exactly `Λ_δ(ε) = λ(b₊)`. -/
theorem window (hk : 0 < k) (hm : 0 < m) (he : 0 < ε) (hδ : 0 < δ) :
    IsFiniteWindow (Adm k m δ ε) (2 + (2 * m) ^ m) (Λ k m δ ε) := by
  have hb1 := one_lt_bplus hk he hδ
  have hmono := lam_strictMonoOn (m := m) hk he
  have hA := abar_strictMonoOn hk he
  have m1 : (1:ℝ) ∈ Ici 0 := by norm_num
  have mb : bplus k δ ε ∈ Ici (0:ℝ) := by simp only [mem_Ici]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← lam_one he, Λ]; exact hmono.monotoneOn m1 mb hb1.le
  · rintro l ⟨hl1, hl2⟩ z hz hT hU
    obtain ⟨h0, hlz⟩ := ray_lam hk he hz hT hU
    have mz : z 1 ∈ Ici (0:ℝ) := (hz.1 1).le
    have hz1 : 1 ≤ z 1 := (hmono.le_iff_le m1 mz).1 (by rw [lam_one he, hlz]; exact hl1)
    have hz2 : z 1 ≤ bplus k δ ε := (hmono.le_iff_le mz mb).1 (by rw [hlz]; exact hl2)
    have a1 : 1 ≤ z 0 := by rw [h0, ← abar_one (k := k) he]; exact hA.monotoneOn m1 mz hz1
    have a2 : z 0 ≤ 1 + δ := by rw [h0, ← abar_bplus hk he hδ]; exact hA.monotoneOn mz mb hz2
    exact ⟨by linarith, a2⟩
  · intro Λ' hΛ' hall
    have hl1 : 2 + (2 * (m : ℝ)) ^ m ≤ Λ' := by
      rw [← lam_one he]; exact le_trans (hmono.monotoneOn m1 mb hb1.le) hΛ'.le
    have hpos : 0 < Λ' := by
      have : (0:ℝ) < 2 + (2 * (m : ℝ)) ^ m := by positivity
      linarith
    obtain ⟨z, ⟨hz, hT, hU⟩, -⟩ := existsUnique_on_ray hk hm he hpos
    obtain ⟨h0, hlz⟩ := ray_lam hk he hz hT hU
    have mz : z 1 ∈ Ici (0:ℝ) := (hz.1 1).le
    have hz2 : bplus k δ ε < z 1 := (hmono.lt_iff_lt mb mz).1 (by rw [hlz]; exact hΛ')
    have a2 : 1 + δ < z 0 := by rw [h0, ← abar_bplus hk he hδ]; exact hA mb mz hz2
    have := (hall Λ' ⟨hl1, le_rfl⟩ z hz hT hU).2
    linarith

/-- `D = ((1 + δ)^k - 1)^{1/k}`. -/
noncomputable def D (k : ℕ) (δ : ℝ) : ℝ := η k δ ^ ((k : ℝ)⁻¹)

/-- The constant `K_{k,m,δ}`. -/
noncomputable def K (k m : ℕ) (δ : ℝ) : ℝ :=
  if m = 1 then (2 + δ) * D k δ else (1 + δ) * (m : ℝ) ^ m * D k δ ^ m

lemma tendsto_eps_bplus (hk : 0 < k) (hδ : 0 < δ) :
    Tendsto (fun ε => ε ^ ((k : ℝ)⁻¹) * bplus k δ ε) (𝓝[>] 0) (𝓝 (D k δ)) := by
  have hη := η_pos hk hδ
  have hg : Tendsto (fun ε : ℝ => (η k δ + Real.sqrt (η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k)) / 2)
      (𝓝[>] 0) (𝓝 (η k δ)) := by
    have hc : Continuous fun ε : ℝ =>
        (η k δ + Real.sqrt (η k δ ^ 2 + 4 * ε ^ 2 * (1 + δ) ^ k)) / 2 := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [Real.sqrt_sq hη.le]
  refine (hg.rpow_const (Or.inl hη.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he : 0 < ε := he
  rw [← eps_splus he, Real.mul_rpow he.le (splus_pos hk he hδ).le, bplus]

/-- **Theorem 5.2.** `Λ_δ(ε) ∼ K_{k,m,δ} ε^{-m/k}`, i.e. `ε^{m/k} Λ_δ(ε) → K_{k,m,δ}`. -/
theorem tendsto_window (hk : 0 < k) (hm : 0 < m) (hδ : 0 < δ) :
    Tendsto (fun ε => ε ^ ((m : ℝ) / k) * Λ k m δ ε) (𝓝[>] 0) (𝓝 (K k m δ)) := by
  set u : ℝ → ℝ := fun ε => ε ^ ((k : ℝ)⁻¹)
  set X : ℝ → ℝ := fun ε => ε ^ ((k : ℝ)⁻¹) * bplus k δ ε
  have hX : Tendsto X (𝓝[>] 0) (𝓝 (D k δ)) := tendsto_eps_bplus hk hδ
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 ((k : ℝ)⁻¹) (Or.inr (by positivity))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hk.ne'))] using this
  set H : ℝ → ℝ → ℝ := fun u X => u ^ m * (1 + δ) + u ^ (m - 1) * X +
    (1 + δ) * ((m : ℝ) * (u * (1 + δ) + X)) ^ m
  have hH : Tendsto (fun ε => H (u ε) (X ε)) (𝓝[>] 0) (𝓝 (H 0 (D k δ))) := by
    simp only [H]
    exact ((hu.pow m).mul_const _).add ((hu.pow (m - 1)).mul hX) |>.add
      (((((hu.mul_const _).add hX).const_mul _).pow m).const_mul _)
  have hval : H 0 (D k δ) = K k m δ := by
    simp only [H, K]
    split_ifs with h1
    · subst h1; simp; ring
    · have : m - 1 ≠ 0 := by omega
      simp [zero_pow hm.ne', zero_pow this]; ring
  rw [← hval]
  refine hH.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he : 0 < ε := he
  have hpow : ε ^ ((m : ℝ) / k) = u ε ^ m := by
    simp only [u]; rw [← Real.rpow_mul_natCast he.le]; congr 1; field_simp
  have hum : u ε ^ m = u ε ^ (m - 1) * u ε := by
    rw [← pow_succ]; congr 1; omega
  simp only [H, X, Λ, lam, abar_bplus hk he hδ]
  rw [hpow]
  rw [show u ε ^ m * (1 + δ + bplus k δ ε + (1 + δ) * (↑m * (1 + δ + bplus k δ ε)) ^ m) =
      u ε ^ m * (1 + δ) + u ε ^ m * bplus k δ ε +
        (1 + δ) * (u ε ^ m * (↑m * (1 + δ + bplus k δ ε)) ^ m) by ring]
  rw [← mul_pow, hum]
  simp only [u]; ring

end Window

end ACR.Realize
