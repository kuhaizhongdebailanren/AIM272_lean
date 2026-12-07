import ACRLifetime.Minimal

/-!
# Further steady states (Theorem 4.3 of arXiv:2612.01996)

Species `A = 0`, `B = 1`, `C = 2`. Network `2B + C → A + 2C`, `A + 2B + C → 4B`, `B ⇄ 2A`,
all rate constants `1`, completed with rate constant `ε` on the reverses of the first two.
-/

open Filter Topology Set

namespace ACR.Extra

def r1 : Reaction 3 := ⟨![0, 2, 1], ![1, 0, 2], 1⟩
def r2 : Reaction 3 := ⟨![1, 2, 1], ![0, 4, 0], 1⟩
def r3 : Reaction 3 := ⟨![0, 1, 0], ![2, 0, 0], 1⟩
def r4 : Reaction 3 := ⟨![2, 0, 0], ![0, 1, 0], 1⟩

def net : List (Reaction 3) := [r1, r2, r3, r4]

def comp (ε : ℝ) : List (Reaction 3) := completion net (fun _ => 1) ε

lemma comp_eq (ε : ℝ) : comp ε = net ++
    [⟨![1, 0, 2], ![0, 2, 1], ε * 1⟩, ⟨![0, 4, 0], ![1, 2, 1], ε * 1⟩] := by
  simp [comp, completion, net, hasReverse, r1, r2, r3, r4]

/-- The coefficient `f` of `v = (1, -2, 1)`. -/
def f (ε a b c : ℝ) : ℝ := b ^ 2 * c * (1 - a) + ε * (b ^ 4 - a * c ^ 2)

/-- The coefficient `g` of `w = (2, -1, 0)`. -/
def g (a b : ℝ) : ℝ := b - a ^ 2

/-- The right-hand side is `f v + g w`. -/
lemma field_comp (ε : ℝ) (x : Fin 3 → ℝ) :
    field (comp ε) x 0 = f ε (x 0) (x 1) (x 2) + 2 * g (x 0) (x 1) ∧
    field (comp ε) x 1 = -2 * f ε (x 0) (x 1) (x 2) - g (x 0) (x 1) ∧
    field (comp ε) x 2 = f ε (x 0) (x 1) (x 2) := by
  rw [comp_eq]
  simp [field, mono, net, r1, r2, r3, r4, f, g, Fin.prod_univ_three]
  (repeat' constructor) <;> ring

lemma field_net (x : Fin 3 → ℝ) :
    field net x 0 = f 0 (x 0) (x 1) (x 2) + 2 * g (x 0) (x 1) ∧
    field net x 1 = -2 * f 0 (x 0) (x 1) (x 2) - g (x 0) (x 1) ∧
    field net x 2 = f 0 (x 0) (x 1) (x 2) := by
  simp [field, mono, net, r1, r2, r3, r4, f, g, Fin.prod_univ_three]
  (repeat' constructor) <;> ring

lemma steady_iff (ε : ℝ) (z : Fin 3 → ℝ) :
    IsPosSteady (comp ε) z ↔ IsPos z ∧ f ε (z 0) (z 1) (z 2) = 0 ∧ g (z 0) (z 1) = 0 := by
  obtain ⟨h0, h1, h2⟩ := field_comp ε z
  constructor
  · rintro ⟨hp, hf⟩
    have e0 := hf 0; have e2 := hf 2
    rw [h0] at e0; rw [h2] at e2
    exact ⟨hp, e2, by linarith⟩
  · rintro ⟨hp, hf, hg⟩
    refine ⟨hp, fun i => ?_⟩
    fin_cases i <;> simp [h0, h1, h2, hf, hg]

/-- The total `T = a + 2b + 3c` is a conservation law; it contains `A`. -/
lemma conservation : IsConservation net ![1, 2, 3] := by
  intro r hr
  simp [net] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Reaction.vec, r1, r2, r3, r4, Fin.sum_univ_three]
  all_goals norm_num

lemma nontrivial : NontrivialIn net 0 := nontrivial_of_conservation conservation (by simp)

/-- The original system has nontrivial ACR in `A` with value `1`, and its feasible totals are
exactly `T > 3`. -/
theorem original :
    HasACR net 0 1 ∧ NontrivialIn net 0 ∧
    ∀ T, (∃ x, IsPosSteady net x ∧ x 0 + 2 * x 1 + 3 * x 2 = T) ↔ 3 < T := by
  have key : ∀ x, IsPosSteady net x → x 0 = 1 ∧ x 1 = 1 := by
    rintro x ⟨hp, hf⟩
    obtain ⟨h0, -, h2⟩ := field_net x
    have e0 := hf 0; have e2 := hf 2
    rw [h0] at e0; rw [h2] at e2
    unfold f at e2; unfold g at e0
    simp only [zero_mul, add_zero] at e2
    have hb := hp 1; have hc := hp 2
    have : x 1 ^ 2 * x 2 * (1 - x 0) = 0 := e2
    have ha1 : x 0 = 1 := by
      have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
    refine ⟨ha1, ?_⟩
    rw [ha1] at e0; simp [f] at e0; linarith
  refine ⟨⟨⟨![1, 1, 1], fun i => by fin_cases i <;> simp, fun i => ?_⟩, fun x hx => (key x hx).1⟩,
    nontrivial, fun T => ⟨?_, ?_⟩⟩
  · fin_cases i <;> simp [(field_net _).1, (field_net _).2.1, (field_net _).2.2, f, g]
  · rintro ⟨x, hx, hT⟩
    obtain ⟨h0, h1⟩ := key x hx
    have := hx.1 2; rw [h0, h1] at hT; linarith
  · intro hT
    refine ⟨![1, 1, (T - 3) / 3], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · fin_cases i <;> simp; linarith
    · fin_cases i <;> simp [(field_net _).1, (field_net _).2.1, (field_net _).2.2, f, g]
    · simp; ring

section Completion

/-- `c(a)` on the class `T` along `b = a²`. -/
noncomputable def cT (T a : ℝ) : ℝ := (T - a - 2 * a ^ 2) / 3

/-- `F_ε(a) = f(a, a², c(a)) / a`. -/
noncomputable def FF (ε T a : ℝ) : ℝ := a ^ 3 * cT T a * (1 - a) + ε * (a ^ 7 - cT T a ^ 2)

/-- `A_T = (√(1 + 8T) - 1)/4`, the largest `a` with `c(a) ≥ 0`. -/
noncomputable def AT (T : ℝ) : ℝ := (Real.sqrt (1 + 8 * T) - 1) / 4

variable {T : ℝ}

lemma AT_quad (hT : 0 ≤ T) : 2 * AT T ^ 2 + AT T = T := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 8 * T by linarith)
  unfold AT; nlinarith [hs]

lemma one_lt_AT (hT : 3 < T) : 1 < AT T := by
  unfold AT
  have : (5:ℝ) < Real.sqrt (1 + 8 * T) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  linarith

lemma cT_pos (hT : 3 < T) {a : ℝ} (ha : 0 ≤ a) (haT : a < AT T) : 0 < cT T a := by
  have hq := AT_quad (by linarith : (0:ℝ) ≤ T)
  unfold cT
  have : a + 2 * a ^ 2 < AT T + 2 * AT T ^ 2 := by nlinarith
  linarith

lemma cT_AT (hT : 0 ≤ T) : cT T (AT T) = 0 := by
  have := AT_quad hT; unfold cT; linarith

lemma FF_continuous (ε T : ℝ) : Continuous (FF ε T) := by unfold FF cT; fun_prop

/-- A root of `F_ε` in `(0, A_T)` gives a positive steady state `(a, a², c(a))` in the class `T`. -/
lemma steady_of_root (hT : 3 < T) {ε a : ℝ} (ha : 0 < a) (haT : a < AT T)
    (hF : FF ε T a = 0) :
    IsPosSteady (comp ε) ![a, a ^ 2, cT T a] ∧ a + 2 * a ^ 2 + 3 * cT T a = T := by
  have hc := cT_pos hT ha.le haT
  refine ⟨(steady_iff ε _).2 ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp <;> positivity
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have : f ε a (a ^ 2) (cT T a) = a * FF ε T a := by unfold f FF; ring
    rw [this, hF, mul_zero]
  · simp [g]
  · unfold cT; ring

/-- Intermediate value theorem in the form used below: a sign change on `[p, q]` gives a zero in
the open interval. -/
lemma root_between {F : ℝ → ℝ} (hF : Continuous F) {p q : ℝ} (hpq : p < q)
    (hsign : (F p < 0 ∧ 0 < F q) ∨ (0 < F p ∧ F q < 0)) : ∃ r ∈ Ioo p q, F r = 0 := by
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hpq.le hF.continuousOn
      (show (0:ℝ) ∈ Icc (F p) (F q) from ⟨h1.le, h2.le⟩)
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hr0⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hpq.le hF.continuousOn
      (show (0:ℝ) ∈ Icc (F q) (F p) from ⟨h2.le, h1.le⟩)
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hr0⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

lemma FF_zero_neg (hT : 3 < T) {ε : ℝ} (he : 0 < ε) : FF ε T 0 < 0 := by
  unfold FF cT; simp
  have : 0 < T / 3 := by linarith
  positivity

lemma FF_AT_pos (hT : 3 < T) {ε : ℝ} (he : 0 < ε) : 0 < FF ε T (AT T) := by
  have h1 := one_lt_AT hT
  unfold FF; rw [cT_AT (by linarith)]; simp; positivity

/-- At `ε = 0` the sign of `F_ε(x)` is the sign of `1 - x`; it persists for small `ε`. -/
lemma eventually_sign (hT : 3 < T) {x : ℝ} (hx : 0 < x) (hxT : x < AT T) (hx1 : x ≠ 1) :
    ∀ᶠ ε in 𝓝[>] 0, (x < 1 → 0 < FF ε T x) ∧ (1 < x → FF ε T x < 0) := by
  have hc := cT_pos hT hx.le hxT
  have hlim : Tendsto (fun ε => FF ε T x) (𝓝[>] 0) (𝓝 (x ^ 3 * cT T x * (1 - x))) := by
    have : Continuous fun ε => FF ε T x := by unfold FF; fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [FF] using h
  rcases lt_or_gt_of_ne hx1 with h1 | h1
  · have hP : 0 < x ^ 3 * cT T x * (1 - x) := by
      have : 0 < 1 - x := by linarith
      positivity
    filter_upwards [hlim.eventually (lt_mem_nhds hP)] with ε hε
    exact ⟨fun _ => hε, fun h => absurd h (by linarith)⟩
  · have hP : x ^ 3 * cT T x * (1 - x) < 0 := by
      have : 0 < x ^ 3 * cT T x := by positivity
      nlinarith
    filter_upwards [hlim.eventually (gt_mem_nhds hP)] with ε hε
    exact ⟨fun h => absurd h (by linarith), fun _ => hε⟩

/-- **Theorem 4.3.** For every fixed `T > 3` and every `η > 0`, for all sufficiently small `ε > 0`
the completion has positive steady states in the class `T` whose `a`-coordinates lie within `η`
of `0`, of `1` and of `A_T > 1`. -/
theorem three_limits (hT : 3 < T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0,
      (∃ z, IsPosSteady (comp ε) z ∧ z 0 + 2 * z 1 + 3 * z 2 = T ∧ z 0 < η) ∧
      (∃ z, IsPosSteady (comp ε) z ∧ z 0 + 2 * z 1 + 3 * z 2 = T ∧ |z 0 - 1| < η) ∧
      (∃ z, IsPosSteady (comp ε) z ∧ z 0 + 2 * z 1 + 3 * z 2 = T ∧ |z 0 - AT T| < η) := by
  have hA1 := one_lt_AT hT
  -- the five test points
  set l0 := min (η / 2) (1 / 2) with hl0
  have hl0p : 0 < l0 := lt_min (by linarith) (by norm_num)
  have hl0η : l0 < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hl01 : l0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set e1 := min (η / 2) (min (1 / 2) ((AT T - 1) / 2)) with he1
  have he1p : 0 < e1 := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have he1η : e1 < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he1h : e1 ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have he1A : e1 ≤ (AT T - 1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set hA := max (AT T - η / 2) ((1 + AT T) / 2) with hhA
  have hA1' : 1 < hA := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hAA : hA < AT T := max_lt (by linarith) (by linarith)
  have s0 := eventually_sign hT hl0p (by linarith) hl01.ne
  have s1 := eventually_sign hT (x := 1 - e1) (by linarith) (by linarith) (by linarith)
  have s2 := eventually_sign hT (x := 1 + e1) (by linarith) (by linarith) (by linarith)
  have s3 := eventually_sign hT (x := hA) (by linarith) hAA hA1'.ne'
  filter_upwards [s0, s1, s2, s3, self_mem_nhdsWithin] with ε h0 h1 h2 h3 he
  have he : 0 < ε := he
  have hc := FF_continuous ε T
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr, hr0⟩ := root_between hc hl0p (Or.inl ⟨FF_zero_neg hT he, h0.1 hl01⟩)
    exact ⟨_, (steady_of_root hT hr.1 (by linarith [hr.2]) hr0).1,
      by simpa using (steady_of_root hT hr.1 (by linarith [hr.2]) hr0).2, by simp; linarith [hr.2]⟩
  · obtain ⟨r, hr, hr0⟩ := root_between hc (show 1 - e1 < 1 + e1 by linarith)
      (Or.inr ⟨h1.1 (by linarith), h2.2 (by linarith)⟩)
    have hr0' : 0 < r := by linarith [hr.1]
    have hrA : r < AT T := by linarith [hr.2]
    refine ⟨_, (steady_of_root hT hr0' hrA hr0).1, by simpa using (steady_of_root hT hr0' hrA hr0).2,
      ?_⟩
    simp only [Matrix.cons_val_zero]
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
  · obtain ⟨r, hr, hr0⟩ := root_between hc hAA (Or.inl ⟨h3.2 hA1', FF_AT_pos hT he⟩)
    have hr0' : 0 < r := by linarith [hr.1]
    refine ⟨_, (steady_of_root hT hr0' hr.2 hr0).1, by simpa using (steady_of_root hT hr0' hr.2 hr0).2,
      ?_⟩
    simp only [Matrix.cons_val_zero]
    have : AT T - η / 2 ≤ hA := le_max_left _ _
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]

/-- Admissibility of the total `T` with tolerance `δ` (here `a* = 1`). -/
def Adm (δ ε T : ℝ) : Prop :=
  ∀ z, IsPosSteady (comp ε) z → z 0 + 2 * z 1 + 3 * z 2 = T → z 0 ∈ Icc (1 - δ) (1 + δ)

/-- **Theorem 4.3, consequence.** For every `T > 3` and `δ < 1`, the total `T` is not admissible
for small `ε`. -/
theorem not_adm (hT : 3 < T) {δ : ℝ} (hδ : δ < 1) : ∀ᶠ ε in 𝓝[>] 0, ¬ Adm δ ε T := by
  filter_upwards [three_limits hT (show 0 < 1 - δ by linarith)] with ε h hadm
  obtain ⟨z, hz, hzT, hz0⟩ := h.1
  have := (hadm z hz hzT).1
  linarith

end Completion

section Saddle

/-- `ṗ = f` in the coordinates `x = (1, 1, c) + p v + q w`, at `ε = 0`. -/
def Fpq (c p q : ℝ) : ℝ := f 0 (1 + p + 2 * q) (1 - 2 * p - q) (c + p)
/-- `q̇ = g` in the same coordinates. -/
def Gpq (p q : ℝ) : ℝ := g (1 + p + 2 * q) (1 - 2 * p - q)

/-- **Remark 4.4.** At `ε = 0` the linearization of `(ṗ, q̇) = (f, g)` at the steady state
`(1, 1, c)` is `[[-c, -2c], [-4, -5]]`, whose determinant `-3c` is negative: the ACR steady
state is a saddle in every class `T > 3`. -/
theorem saddle (c : ℝ) :
    HasDerivAt (fun p => Fpq c p 0) (-c) 0 ∧ HasDerivAt (fun q => Fpq c 0 q) (-2 * c) 0 ∧
    HasDerivAt (fun p => Gpq p 0) (-4) 0 ∧ HasDerivAt (fun q => Gpq 0 q) (-5) 0 ∧
    (-c) * (-5) - (-2 * c) * (-4) = -3 * c := by
  have hid := hasDerivAt_id (0:ℝ)
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · have e : (fun p => Fpq c p 0) = fun p => (1 - 2 * p) ^ 2 * (c + p) * (-p) := by
      funext p; simp [Fpq, f]
    rw [e]
    have := ((((hid.const_mul 2).const_sub 1).pow 2).mul (hid.const_add c)).mul hid.neg
    convert this using 1
    simp
  · have e : (fun q => Fpq c 0 q) = fun q => (1 - q) ^ 2 * c * (-(2 * q)) := by
      funext q; simp [Fpq, f]
    rw [e]
    have := ((((hid.const_sub 1).pow 2).mul_const c).mul (hid.const_mul 2).neg)
    convert this using 1
    simp; ring
  · have e : (fun p => Gpq p 0) = fun p => (1 - 2 * p) - (1 + p) ^ 2 := by
      funext p; simp [Gpq, g]
    rw [e]
    have := ((hid.const_mul 2).const_sub 1).sub ((hid.const_add 1).pow 2)
    convert this using 1; simp; norm_num
  · have e : (fun q => Gpq 0 q) = fun q => (1 - q) - (1 + 2 * q) ^ 2 := by
      funext q; simp [Gpq, g]
    rw [e]
    have := (hid.const_sub 1).sub (((hid.const_mul 2).const_add 1).pow 2)
    convert this using 1; simp; norm_num

end Saddle

end ACR.Extra
