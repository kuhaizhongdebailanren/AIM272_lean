import Mathlib

/-!
# Proposition 4.3 of arXiv:2612.00935: the analytic core

For `V(y) = e^{θ w·y_U}` the generator satisfies `Q_ε V = F_ε V` with
`F_ε(y) = Σ_r λ_r(y)(e^{θ δ_r} - 1)`; conditions (E1)–(E2) give, by reading off the reaction
table, `F_ε(y) ≤ C₀ + Σ_{i ∈ U} g_i(y_i)` with polynomials `g_i` of negative leading coefficient.
(A reaction with no unbounded reactant has `δ_r ≥ 0`, so a negative leading coefficient forces
`deg g_i ≥ 1`.) We prove the analytic step: then `F ≤ -1` once some `y_i` is large, `F` is
bounded above, and consequently `F V ≤ -V + B` for every `V ≥ 0`, which is condition (G) with
`c = 1`.
-/

open Filter Topology Finset

namespace ACR.Drift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A polynomial with negative leading coefficient and positive degree is bounded above on `ℕ`
and tends to `-∞`. -/
lemma poly_facts (p : Polynomial ℝ) (hl : p.leadingCoeff < 0) (hd : 0 < p.natDegree) :
    Tendsto (fun m : ℕ => p.eval (m : ℝ)) atTop atBot ∧ ∃ U, ∀ m : ℕ, p.eval (m : ℝ) ≤ U := by
  have ht : Tendsto (fun x : ℝ => p.eval x) atTop atBot :=
    Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p
      (by rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hd)];
          exact_mod_cast hd) hl.le
  have htn := ht.comp tendsto_natCast_atTop_atTop
  refine ⟨htn, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (htn.eventually (eventually_le_atBot 0))
  refine ⟨max 0 (∑ m ∈ range M, |p.eval (m : ℝ)|), fun m => ?_⟩
  rcases lt_or_le m M with h | h
  · refine le_trans (le_abs_self _) (le_trans ?_ (le_max_right _ _))
    exact single_le_sum (f := fun m : ℕ => |p.eval (m : ℝ)|) (fun _ _ => abs_nonneg _)
      (mem_range.2 h)
  · exact le_trans (hM m h) (le_max_left _ _)

/-- **Proposition 4.3, analytic step.** If `F(y) ≤ C₀ + Σ_i g_i(y_i)` with polynomials of
negative leading coefficient and positive degree, then `F ≤ -1` as soon as some coordinate is at
least `M`, and `F` is bounded above. -/
theorem drift_neg (F : (ι → ℕ) → ℝ) (C0 : ℝ) (g : ι → Polynomial ℝ)
    (hl : ∀ i, (g i).leadingCoeff < 0) (hd : ∀ i, 0 < (g i).natDegree)
    (hF : ∀ y, F y ≤ C0 + ∑ i, (g i).eval ((y i : ℕ) : ℝ)) :
    ∃ M : ℕ, ∃ Cb : ℝ, (∀ y : ι → ℕ, (∃ i, M ≤ y i) → F y ≤ -1) ∧ ∀ y, F y ≤ Cb := by
  choose ht U hU using fun i => poly_facts (g i) (hl i) (hd i)
  set T := ∑ i, U i
  -- for each `i`, a threshold beyond which `g_i ≤ -1 - C₀ - (T - U_i)`
  have hev : ∀ i, ∃ Mi : ℕ, ∀ m, Mi ≤ m → (g i).eval (m : ℝ) ≤ -1 - C0 - (T - U i) := fun i =>
    eventually_atTop.1 ((ht i).eventually (eventually_le_atBot _))
  choose Mi hMi using hev
  refine ⟨∑ i, Mi i, C0 + T, fun y ⟨i, hi⟩ => ?_, fun y => ?_⟩
  · have hMi' : Mi i ≤ y i :=
      le_trans (single_le_sum (f := Mi) (fun _ _ => Nat.zero_le _) (mem_univ i)) hi
    have h1 := hMi i (y i) hMi'
    have h2 : ∑ j, (g j).eval ((y j : ℕ) : ℝ) ≤ (g i).eval ((y i : ℕ) : ℝ) + (T - U i) := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      have : ∑ j ∈ univ.erase i, (g j).eval ((y j : ℕ) : ℝ) ≤ ∑ j ∈ univ.erase i, U j :=
        sum_le_sum fun j _ => hU j (y j)
      have e : T - U i = ∑ j ∈ univ.erase i, U j := by
        simp only [T]; rw [← add_sum_erase _ _ (mem_univ i)]; ring
      linarith
    linarith [hF y]
  · have : ∑ i, (g i).eval ((y i : ℕ) : ℝ) ≤ T := sum_le_sum fun i _ => hU i (y i)
    linarith [hF y]

/-- **Condition (G) with `c = 1`.** Under the conclusion of `drift_neg`, for every `V ≥ 0`
there is `B` with `F V ≤ -V + B` everywhere. -/
theorem geometric_drift (F V : (ι → ℕ) → ℝ) (hV : ∀ y, 0 ≤ V y) {M : ℕ} {Cb : ℝ}
    (hout : ∀ y : ι → ℕ, (∃ i, M ≤ y i) → F y ≤ -1) (hb : ∀ y, F y ≤ Cb) :
    ∃ B, ∀ y, F y * V y ≤ -V y + B := by
  set K : Finset (ι → ℕ) := Fintype.piFinset fun _ => range M
  refine ⟨∑ y ∈ K, (max Cb 0 + 1) * V y, fun y => ?_⟩
  have hB : 0 ≤ ∑ y ∈ K, (max Cb 0 + 1) * V y :=
    sum_nonneg fun y _ => mul_nonneg (by positivity) (hV y)
  by_cases hy : ∃ i, M ≤ y i
  · have := hout y hy
    nlinarith [hV y]
  · push_neg at hy
    have hK : y ∈ K := Fintype.mem_piFinset.2 fun i => mem_range.2 (hy i)
    have h1 : (max Cb 0 + 1) * V y ≤ ∑ y ∈ K, (max Cb 0 + 1) * V y :=
      single_le_sum (f := fun y => (max Cb 0 + 1) * V y)
        (fun y _ => mul_nonneg (by positivity) (hV y)) hK
    have h2 : F y * V y ≤ max Cb 0 * V y :=
      mul_le_mul_of_nonneg_right ((hb y).trans (le_max_left _ _)) (hV y)
    nlinarith

end ACR.Drift
