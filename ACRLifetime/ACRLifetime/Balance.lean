import Mathlib

/-!
# Detailed balance (Section 6 of arXiv:2612.00935): Propositions 6.2 and 6.4

Reversible pairs `r : y_r ⇄ y'_r` (`src r = y_r`, `tgt r = y'_r`) with rate constants
`κ⁺_r, κ⁻_r > 0`; net changes `D_r = y'_r - y_r`. Activities `c` satisfy detailed balance (6.1)
if `κ⁺_r c^{y_r} = κ⁻_r c^{y'_r}` for every pair.

* **Proposition 6.2.** Writing `log(κ⁺_r/κ⁻_r) = ξ_r + σ_r log ε`, bounded activities exist for
  all small `ε` iff `Dᵀ b = ξ` for some `b` and `Dᵀ α = σ` for some `α ≥ 0`. The converse
  direction uses that a finitely generated cone is closed (a standard fact, taken as a
  hypothesis).
* **Proposition 6.4.** Under detailed balance with activities in `(0, M]^d`, every positive
  steady state of the deterministic mass-action system is balanced pair by pair, and the positive
  steady states in a fixed stoichiometric class are bounded uniformly in the rate constants.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ACR.Balance

variable {d R : ℕ}

/-! ### Proposition 6.2 -/

/-- The cone `Dᵀ [0,∞)^d`. -/
def cone (Dm : Fin R → Fin d → ℝ) : Set (Fin R → ℝ) :=
  {w | ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ ∀ r, w r = ∑ i, Dm r i * α i}

/-- **Proposition 6.2** (logarithmic form: `u = log c`, `L = log M`). -/
theorem feasible_iff (Dm : Fin R → Fin d → ℝ) (ξ σ : Fin R → ℝ)
    (hclosed : IsClosed (cone Dm)) :
    (∃ L : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ u : Fin d → ℝ, (∀ i, u i ≤ L) ∧
        ∀ r, ∑ i, Dm r i * u i = ξ r + σ r * Real.log ε) ↔
      (∃ b : Fin d → ℝ, ∀ r, ∑ i, Dm r i * b i = ξ r) ∧
        ∃ α : Fin d → ℝ, (∀ i, 0 ≤ α i) ∧ ∀ r, ∑ i, Dm r i * α i = σ r := by
  constructor
  · rintro ⟨L, hev⟩
    -- the cone part, by closedness
    have hσ : σ ∈ cone Dm := by
      set w : ℝ → Fin R → ℝ := fun ε r =>
        σ r + (∑ i, Dm r i * L - ξ r) * (-Real.log ε)⁻¹ with hw
      have ht : Tendsto (fun ε : ℝ => (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop
      have hlim : Tendsto w (𝓝[>] 0) (𝓝 σ) := by
        rw [tendsto_pi_nhds]; intro r
        have := (ht.const_mul (∑ i, Dm r i * L - ξ r)).const_add (σ r)
        simpa [hw, mul_comm] using this
      have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ∈ cone Dm := by
        filter_upwards [hev, hsmall, hpos] with ε ⟨u, hu, hDu⟩ h1 h0
        have hl : 0 < -Real.log ε := by
          have := Real.log_neg h0 h1; linarith
        refine ⟨fun i => (L - u i) / (-Real.log ε), fun i => div_nonneg (by linarith [hu i]) hl.le,
          fun r => ?_⟩
        simp only [hw]
        have e : ∑ i, Dm r i * ((L - u i) / (-Real.log ε)) =
            (∑ i, Dm r i * L - ∑ i, Dm r i * u i) / (-Real.log ε) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, hDu r]
        set S := ∑ i, Dm r i * L
        set t := -Real.log ε with ht'
        have hlt : Real.log ε = -t := by rw [ht']; ring
        rw [hlt]
        field_simp
        ring
      exact hclosed.mem_of_tendsto hlim hmem
    obtain ⟨α, hα0, hα⟩ := hσ
    refine ⟨?_, α, hα0, fun r => (hα r).symm⟩
    obtain ⟨ε, u, -, hDu⟩ := hev.exists
    refine ⟨fun i => u i - Real.log ε * α i, fun r => ?_⟩
    have e : ∑ i, Dm r i * (u i - Real.log ε * α i) =
        ∑ i, Dm r i * u i - Real.log ε * ∑ i, Dm r i * α i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hDu r, ← hα r]; ring
  · rintro ⟨⟨b, hb⟩, α, hα0, hα⟩
    refine ⟨∑ i, |b i|, ?_⟩
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    filter_upwards [hsmall, hpos] with ε h1 h0
    have hl : Real.log ε ≤ 0 := Real.log_nonpos h0.le h1
    refine ⟨fun i => b i + α i * Real.log ε, fun i => ?_, fun r => ?_⟩
    · have : α i * Real.log ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hα0 i) hl
      have h2 : b i ≤ |b i| := le_abs_self _
      have h3 : |b i| ≤ ∑ j, |b j| :=
        Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg _) (mem_univ i)
      linarith
    · have e : ∑ i, Dm r i * (b i + α i * Real.log ε) =
          ∑ i, Dm r i * b i + (∑ i, Dm r i * α i) * Real.log ε := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hb r, hα r]

/-! ### Detailed balance and the logarithmic equations -/

variable (src tgt : Fin R → Fin d → ℕ)

/-- Net change `D_r = y'_r - y_r`. -/
def stoich (r : Fin R) (i : Fin d) : ℝ := (tgt r i : ℝ) - src r i

/-- `y^a = Π_i y_i^{a_i}`. -/
noncomputable def mono (y : Fin d → ℝ) (a : Fin d → ℕ) : ℝ := ∏ i, y i ^ a i

/-- Detailed balance (6.1). -/
def DB (kp km : Fin R → ℝ) (c : Fin d → ℝ) : Prop :=
  ∀ r, kp r * mono c (src r) = km r * mono c (tgt r)

/-- Positive steady state of the deterministic mass-action system. -/
def Steady (kp km : Fin R → ℝ) (y : Fin d → ℝ) : Prop :=
  ∀ i, ∑ r, (kp r * mono y (src r) - km r * mono y (tgt r)) * stoich src tgt r i = 0

variable {src tgt}

lemma log_mono {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) (a : Fin d → ℕ) :
    Real.log (mono y a) = ∑ i, (a i : ℝ) * Real.log (y i) := by
  unfold mono
  rw [Real.log_prod _ _ (fun i _ => (pow_pos (hy i) _).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_pow _ _

lemma mono_pos {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) (a : Fin d → ℕ) : 0 < mono y a :=
  Finset.prod_pos fun i _ => pow_pos (hy i) _

/-- Detailed balance in logarithmic form: `Dᵀ log c = log(κ⁺/κ⁻)`. -/
lemma DB_iff_log {kp km : Fin R → ℝ} {c : Fin d → ℝ} (hkp : ∀ r, 0 < kp r) (hkm : ∀ r, 0 < km r)
    (hc : ∀ i, 0 < c i) :
    DB src tgt kp km c ↔
      ∀ r, ∑ i, stoich src tgt r i * Real.log (c i) = Real.log (kp r) - Real.log (km r) := by
  have key : ∀ r, Real.log (kp r * mono c (src r)) - Real.log (km r * mono c (tgt r)) =
      Real.log (kp r) - Real.log (km r) - ∑ i, stoich src tgt r i * Real.log (c i) := by
    intro r
    rw [Real.log_mul (hkp r).ne' (mono_pos hc _).ne', Real.log_mul (hkm r).ne' (mono_pos hc _).ne',
      log_mono hc, log_mono hc]
    unfold stoich
    have : ∑ i, ((tgt r i : ℝ) - src r i) * Real.log (c i) =
        ∑ i, (tgt r i : ℝ) * Real.log (c i) - ∑ i, (src r i : ℝ) * Real.log (c i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  constructor
  · intro h r
    have := key r; rw [h r, sub_self] at this; linarith
  · intro h r
    have := key r; rw [h r, sub_self] at this
    have hp : 0 < kp r * mono c (src r) := mul_pos (hkp r) (mono_pos hc _)
    have hm : 0 < km r * mono c (tgt r) := mul_pos (hkm r) (mono_pos hc _)
    exact Real.log_injOn_pos hp hm (by linarith)

/-- **Balance of steady states** (proof of Proposition 6.4). At a positive steady state of a
detailed-balanced system every pair is balanced: `D_r · log(y/c) = 0`. -/
theorem steady_balanced {kp km : Fin R → ℝ} {c y : Fin d → ℝ} (hkp : ∀ r, 0 < kp r)
    (hkm : ∀ r, 0 < km r) (hc : ∀ i, 0 < c i) (hy : ∀ i, 0 < y i)
    (hdb : DB src tgt kp km c) (hss : Steady src tgt kp km y) :
    ∀ r, ∑ i, stoich src tgt r i * Real.log (y i / c i) = 0 := by
  set Jp := fun r => kp r * mono y (src r)
  set Jm := fun r => km r * mono y (tgt r)
  set ell := fun r => ∑ i, stoich src tgt r i * Real.log (y i / c i)
  have hJp : ∀ r, 0 < Jp r := fun r => mul_pos (hkp r) (mono_pos hy _)
  have hJm : ∀ r, 0 < Jm r := fun r => mul_pos (hkm r) (mono_pos hy _)
  -- `log J⁺_r - log J⁻_r = -ℓ_r`
  have hlog : ∀ r, Real.log (Jp r) - Real.log (Jm r) = - ell r := by
    intro r
    have hdl := (DB_iff_log hkp hkm hc).1 hdb r
    simp only [Jp, Jm, ell]
    rw [Real.log_mul (hkp r).ne' (mono_pos hy _).ne', Real.log_mul (hkm r).ne' (mono_pos hy _).ne',
      log_mono hy, log_mono hy]
    have e : ∑ i, stoich src tgt r i * Real.log (y i / c i) =
        ∑ i, (tgt r i : ℝ) * Real.log (y i) - ∑ i, (src r i : ℝ) * Real.log (y i) -
          ∑ i, stoich src tgt r i * Real.log (c i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.log_div (hy i).ne' (hc i).ne']; unfold stoich; ring
    rw [e, hdl]; ring
  -- `Σ_r (J⁺ - J⁻) ℓ_r = 0`
  have hsum : ∑ r, (Jp r - Jm r) * ell r = 0 := by
    simp only [ell, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hss i
    calc ∑ r, (Jp r - Jm r) * (stoich src tgt r i * Real.log (y i / c i))
        = (∑ r, (Jp r - Jm r) * stoich src tgt r i) * Real.log (y i / c i) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by simp only [Jp, Jm]; rw [this, zero_mul]
  -- each term `(J⁺ - J⁻)(log J⁺ - log J⁻)` is nonnegative and they sum to zero
  have hterm : ∀ r, 0 ≤ (Jp r - Jm r) * (Real.log (Jp r) - Real.log (Jm r)) := by
    intro r
    rcases le_total (Jp r) (Jm r) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [Real.log_le_log (hJp r) h])
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log (hJm r) h])
  have hsum' : ∑ r, (Jp r - Jm r) * (Real.log (Jp r) - Real.log (Jm r)) = 0 := by
    have : ∑ r, (Jp r - Jm r) * (Real.log (Jp r) - Real.log (Jm r)) =
        - ∑ r, (Jp r - Jm r) * ell r := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hlog r]; ring
    rw [this, hsum, neg_zero]
  intro r
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hterm r).1 hsum' r (mem_univ r)
  rcases mul_eq_zero.1 h0 with h | h
  · have : Jp r = Jm r := by linarith
    have := hlog r
    rw [show Jp r = Jm r by linarith, sub_self] at this
    show ell r = 0; linarith
  · have := hlog r
    show ell r = 0; linarith

/-- The span of the net-change vectors (the stoichiometric subspace). -/
def stoichSpace (src tgt : Fin R → Fin d → ℕ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range fun r => fun i => stoich src tgt r i)

lemma orth_of_mem {w : Fin d → ℝ} (hw : ∀ r, ∑ i, stoich src tgt r i * w i = 0)
    {v : Fin d → ℝ} (hv : v ∈ stoichSpace src tgt) : ∑ i, v i * w i = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact hw r
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]

/-- **Proposition 6.4.** Fix `M` and a class `y₀ + span{D_r}`. The positive steady states in
this class of all detailed-balanced systems with activities in `(0, M]^d` are bounded. -/
theorem steady_bounded (M : ℝ) (y0 : Fin d → ℝ) :
    ∃ B : ℝ, ∀ (kp km : Fin R → ℝ) (c y : Fin d → ℝ), (∀ r, 0 < kp r) → (∀ r, 0 < km r) →
      (∀ i, 0 < c i ∧ c i ≤ M) → DB src tgt kp km c → (∀ i, 0 < y i) →
      Steady src tgt kp km y → y - y0 ∈ stoichSpace src tgt → ‖y‖ ≤ B := by
  by_contra hcon
  push_neg at hcon
  choose kp km c y hkp hkm hc hdb hy hss hcl hbig using fun j : ℕ => hcon (j : ℝ)
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hny : ∀ j, 0 < ‖y j‖ := fun j => lt_of_le_of_lt (Nat.cast_nonneg j) (hbig j)
  set z : ℕ → Fin d → ℝ := fun j => ‖y j‖⁻¹ • y j with hz
  have hzn : ∀ j, ‖z j‖ = 1 := by
    intro j; simp only [hz, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hny j).ne'
  obtain ⟨v, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall)
    (x := z) (s := Metric.closedBall 0 1) (fun j => by simp [hzn j])
  -- `‖y (φ j)‖ → ∞`
  have hytop : Tendsto (fun j => ‖y (φ j)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    have := hbig (φ j)
    have : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
    linarith
  -- coordinates
  have hcoord : ∀ i, Tendsto (fun j => z (φ j) i) atTop (𝓝 (v i)) := fun i =>
    ((continuous_apply i).tendsto v).comp hlim
  have hv0 : ∀ i, 0 ≤ v i := by
    intro i
    refine ge_of_tendsto (hcoord i) (Eventually.of_forall fun j => ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hy _ i).le
  have hvn : ‖v‖ = 1 := by
    have := (continuous_norm.tendsto v).comp hlim
    simp only [Function.comp_def, hzn] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push_neg at h
    have : v = 0 := funext h
    rw [this, norm_zero] at hvn; exact zero_ne_one hvn
  have hvi0 : 0 < v i0 := lt_of_le_of_ne (hv0 i0) (Ne.symm hi0)
  -- `v` lies in the stoichiometric subspace
  have hvS : v ∈ stoichSpace src tgt := by
    have hcl' : IsClosed (stoichSpace src tgt : Set (Fin d → ℝ)) :=
      (stoichSpace src tgt).closed_of_finiteDimensional
    have hinv : Tendsto (fun j => ‖y (φ j)‖⁻¹) atTop (𝓝 0) := hytop.inv_tendsto_atTop
    have hconv : Tendsto (fun j => z (φ j) - ‖y (φ j)‖⁻¹ • y0) atTop (𝓝 v) := by
      have := hlim.sub (hinv.smul_const y0)
      simpa using this
    refine hcl'.mem_of_tendsto hconv (Eventually.of_forall fun j => ?_)
    have : z (φ j) - ‖y (φ j)‖⁻¹ • y0 = ‖y (φ j)‖⁻¹ • (y (φ j) - y0) := by
      simp only [hz, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ _ (hcl (φ j))
  -- eventually all coordinates with `v_i > 0` exceed `M'`
  have hev : ∀ᶠ j in atTop, ∀ i, 0 < v i → M' < y (φ j) i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hvi : 0 < v i
    · have h1 := (hcoord i).eventually (Ioi_mem_nhds (half_lt_self hvi))
      have h2 := hytop.eventually (eventually_gt_atTop (2 * M' / v i))
      filter_upwards [h1, h2] with j hj1 hj2 _
      have e : y (φ j) i = ‖y (φ j)‖ * z (φ j) i := by
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (hny _).ne', one_mul]
      rw [e]
      have : 2 * M' / v i * (v i / 2) = M' := by field_simp
      calc M' = 2 * M' / v i * (v i / 2) := this.symm
        _ < ‖y (φ j)‖ * z (φ j) i := by
          apply mul_lt_mul hj2 (le_of_lt hj1) (by positivity) (hny _).le
    · exact Eventually.of_forall fun j h => absurd h hvi
  obtain ⟨j, hj⟩ := hev.exists
  -- contradiction with the balance `v · log(y/c) = 0`
  have hbal := steady_balanced (hkp (φ j)) (hkm (φ j)) (fun i => (hc (φ j) i).1) (hy (φ j))
    (hdb (φ j)) (hss (φ j))
  have hzero := orth_of_mem hbal hvS
  have hterm : ∀ i, 0 ≤ v i * Real.log (y (φ j) i / c (φ j) i) := by
    intro i
    rcases eq_or_lt_of_le (hv0 i) with h | h
    · rw [← h, zero_mul]
    · have hgt := hj i h
      have hcM : c (φ j) i ≤ M' := le_trans (hc (φ j) i).2 (le_max_left _ _)
      have : 1 < y (φ j) i / c (φ j) i := by
        rw [one_lt_div (hc (φ j) i).1]; linarith
      exact mul_nonneg h.le (Real.log_pos this).le
  have hpos : 0 < v i0 * Real.log (y (φ j) i0 / c (φ j) i0) := by
    have hgt := hj i0 hvi0
    have hcM : c (φ j) i0 ≤ M' := le_trans (hc (φ j) i0).2 (le_max_left _ _)
    have : 1 < y (φ j) i0 / c (φ j) i0 := by
      rw [one_lt_div (hc (φ j) i0).1]; linarith
    exact mul_pos hvi0 (Real.log_pos this)
  have : 0 < ∑ i, v i * Real.log (y (φ j) i / c (φ j) i) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => hterm i) (mem_univ i0))
  linarith

end ACR.Balance
