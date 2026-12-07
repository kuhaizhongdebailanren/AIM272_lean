import Mathlib

/-!
# Mean costs of birth–death chains (Lemma 5.2, formula (5.3), of arXiv:2612.00935)

A birth–death chain on `{0, 1, 2, …}` with birth rates `λ_n` and death rates `μ_n` (`n ≥ 1`)
accumulates cost at rate `g_n` at level `n`. We kill it at `0`.

*Truncation.* `E_j[cost up to τ₀ ∧ τ_{N+1}]` is the unique solution of the finite system
`λ_y (c_{y+1} - c_y) + μ_y (c_{y-1} - c_y) = -g_y` (`1 ≤ y ≤ N`), `c₀ = c_{N+1} = 0`
(Norris, Theorem 3.3.3). For a non-explosive chain the mean cost up to `τ₀` is the increasing
limit of these truncated costs (monotone convergence); we take this as the definition.

*Formula (5.3).* With `R_n = λ_n/μ_{n+1}`, `W₁ = 1`, `W_m = Π_{n=1}^{m-1} R_n` and
`S_j = Σ_{i=1}^{j} 1/(μ_i W_i)`, if `S_j → ∞` (the chain reaches `0` almost surely) then
`E_j cost = Σ_{i=1}^{j} (1/(μ_i W_i)) Σ_{m ≥ i} g_m W_m = Σ_{m ≥ 1} g_m W_m S_{min(m,j)}`.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ACR.BD

variable (lam mu g : ℕ → ℝ)

/-- `W_m = Π_{n=1}^{m-1} λ_n/μ_{n+1}`. -/
noncomputable def W (m : ℕ) : ℝ := ∏ n ∈ Ico 1 m, lam n / mu (n + 1)

/-- `S_j = Σ_{i=1}^{j} 1/(μ_i W_i)`. -/
noncomputable def S (j : ℕ) : ℝ := ∑ i ∈ Icc 1 j, 1 / (mu i * W lam mu i)

/-- The truncated system. -/
def Sys (N : ℕ) (c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ c (N + 1) = 0 ∧
    ∀ y ∈ Icc 1 N, lam y * (c (y + 1) - c y) + mu y * (c (y - 1) - c y) = -g y

/-- The constant `K_N`. -/
noncomputable def K (N : ℕ) : ℝ :=
  (∑ m ∈ Icc 1 N, g m * W lam mu m * S lam mu m) / S lam mu (N + 1)

/-- Increments of the truncated solution. -/
noncomputable def δ (N i : ℕ) : ℝ :=
  ((∑ m ∈ Icc i N, g m * W lam mu m) - K lam mu g N) / (mu i * W lam mu i)

/-- The truncated mean cost `c^N_j = E_j[cost up to τ₀ ∧ τ_{N+1}]`. -/
noncomputable def cN (N j : ℕ) : ℝ := ∑ i ∈ Icc 1 j, δ lam mu g N i

/-- The mean cost up to `τ₀`: the increasing limit of the truncated costs `c^{N+j}_j`. -/
noncomputable def meanCost (j : ℕ) : ENNReal := ⨆ N, ENNReal.ofReal (cN lam mu g (N + j) j)

variable {lam mu g}

/-- Positivity of the rates. -/
structure Pos (lam mu : ℕ → ℝ) : Prop where
  lam_pos : ∀ n, 1 ≤ n → 0 < lam n
  mu_pos : ∀ n, 1 ≤ n → 0 < mu n

variable (hp : Pos lam mu)
include hp

lemma W_pos (m : ℕ) : 0 < W lam mu m :=
  Finset.prod_pos fun n hn => by
    simp at hn; exact div_pos (hp.lam_pos n hn.1) (hp.mu_pos (n + 1) (by omega))

lemma W_succ {m : ℕ} (hm : 1 ≤ m) : W lam mu (m + 1) = W lam mu m * (lam m / mu (m + 1)) := by
  unfold W; rw [Finset.prod_Ico_succ_top hm]

lemma S_pos {j : ℕ} (hj : 1 ≤ j) : 0 < S lam mu j := by
  unfold S
  exact Finset.sum_pos (fun i hi => by
    simp at hi; have := W_pos hp i; have := hp.mu_pos i hi.1; positivity) ⟨1, by simp; omega⟩

lemma S_succ (j : ℕ) : S lam mu (j + 1) = S lam mu j + 1 / (mu (j + 1) * W lam mu (j + 1)) := by
  unfold S; rw [Finset.sum_Icc_succ_top (by omega)]

lemma S_mono {i j : ℕ} (hij : i ≤ j) : S lam mu i ≤ S lam mu j := by
  unfold S
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hij) fun k hk _ => by
    simp at hk; have := W_pos hp k; have := hp.mu_pos k hk.1; positivity

/-- The truncated solution solves the truncated system. -/
lemma cN_sys (N : ℕ) : Sys lam mu g N (cN lam mu g N) := by
  refine ⟨by simp [cN], ?_, ?_⟩
  · -- `c_{N+1} = Σ_{m ≤ N} g W S_m - K S_{N+1} = 0`
    have hS := S_pos hp (j := N + 1) (by omega)
    unfold cN δ K
    have e1 : ∑ i ∈ Icc 1 (N + 1), ((∑ m ∈ Icc i N, g m * W lam mu m) -
        (∑ m ∈ Icc 1 N, g m * W lam mu m * S lam mu m) / S lam mu (N + 1)) /
          (mu i * W lam mu i) =
        ∑ i ∈ Icc 1 (N + 1), (∑ m ∈ Icc i N, g m * W lam mu m) / (mu i * W lam mu i) -
        (∑ m ∈ Icc 1 N, g m * W lam mu m * S lam mu m) / S lam mu (N + 1) * S lam mu (N + 1) := by
      rw [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, div_mul_cancel₀ _ hS.ne', sub_eq_zero]
    -- swap the double sum
    have : ∑ i ∈ Icc 1 (N + 1), (∑ m ∈ Icc i N, g m * W lam mu m) / (mu i * W lam mu i) =
        ∑ i ∈ Icc 1 (N + 1), ∑ m ∈ Icc 1 N,
          if i ≤ m then g m * W lam mu m / (mu i * W lam mu i) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_div, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp at hi ⊢; omega
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_filter, S, Finset.mul_sum]
    simp at hm
    refine Finset.sum_congr ?_ fun i _ => by ring
    ext i; simp; omega
  · intro y hy
    simp at hy
    have hW := W_pos hp y
    have hW1 := W_pos hp (y + 1)
    have hμ := hp.mu_pos y hy.1
    have hμ1 := hp.mu_pos (y + 1) (by omega)
    have hla := hp.lam_pos y hy.1
    have hup : cN lam mu g N (y + 1) - cN lam mu g N y = δ lam mu g N (y + 1) := by
      unfold cN; rw [Finset.sum_Icc_succ_top (by omega)]; ring
    have hdown : cN lam mu g N (y - 1) - cN lam mu g N y = -δ lam mu g N y := by
      unfold cN
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]; ring
    rw [hup, hdown]
    unfold δ
    rw [W_succ hp hy.1]
    have hsplit : ∑ m ∈ Icc y N, g m * W lam mu m =
        g y * W lam mu y + ∑ m ∈ Icc (y + 1) N, g m * W lam mu m := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega), Nat.Icc_succ_left]
    rw [hsplit]
    field_simp
    ring

/-- Uniqueness for the truncated system. -/
lemma sys_unique {N : ℕ} {c c' : ℕ → ℝ} (hc : Sys lam mu g N c) (hc' : Sys lam mu g N c') :
    ∀ y, y ≤ N + 1 → c y = c' y := by
  set d := fun y => c y - c' y
  have hd0 : d 0 = 0 := by simp [d, hc.1, hc'.1]
  have hdN : d (N + 1) = 0 := by simp [d, hc.2.1, hc'.2.1]
  have hrec : ∀ y ∈ Icc 1 N, lam y * (d (y + 1) - d y) = mu y * (d y - d (y - 1)) := by
    intro y hy
    have h1 := hc.2.2 y hy; have h2 := hc'.2.2 y hy
    simp only [d]; linarith
  -- `d_y = d_1 μ_1 S_y`
  have key : ∀ y, y ≤ N + 1 → d y = d 1 * S lam mu y * mu 1 := by
    intro y hy
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · interval_cases y
        · simp [hd0, S]
        · simp [S, W]; field_simp [(hp.mu_pos 1 le_rfl).ne']
      · obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
        have h1 := ih (z + 1) (by omega) (by omega)
        have h0 := ih z (by omega) (by omega)
        have hr := hrec (z + 1) (by simp; omega)
        have hla := hp.lam_pos (z + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hr
        have hW := W_pos hp (z + 1)
        have hW2 := W_succ hp (m := z + 1) (by omega)
        have hμ := hp.mu_pos (z + 1) (by omega)
        have hμ2 := hp.mu_pos (z + 2) (by omega)
        have hd : d (z + 2) = d (z + 1) + mu (z + 1) / lam (z + 1) * (d (z + 1) - d z) := by
          field_simp; linarith
        have hS1 := S_succ hp (lam := lam) (mu := mu) (z + 1)
        have hS0 := S_succ hp (lam := lam) (mu := mu) z
        rw [show z + 1 + 1 = z + 2 by ring] at hS1 hW2
        rw [hd, h1, h0, hS1]
        rw [hS0] at h1 ⊢
        rw [hW2]
        field_simp
        ring
  have hsN := key (N + 1) le_rfl
  rw [hdN] at hsN
  have hpos : 0 < S lam mu (N + 1) * mu 1 := by
    have := S_pos hp (j := N + 1) (by omega); have := hp.mu_pos 1 le_rfl
    positivity
  have hd1 : d 1 = 0 := by
    rcases mul_eq_zero.1 (show d 1 * (S lam mu (N + 1) * mu 1) = 0
      by rw [← mul_assoc]; exact hsN.symm) with h | h
    · exact h
    · exact absurd h hpos.ne'
  intro y hy
  have := key y hy
  rw [hd1, zero_mul, zero_mul] at this
  simp only [d] at this; linarith

omit hp in
/-- Green's-function form of the truncated cost:
`c^N_j = Σ_{m=1}^{N} g_m W_m (S_{min(m,j)} - S_m S_j / S_{N+1})`. -/
lemma cN_green (N j : ℕ) :
    cN lam mu g N j = ∑ m ∈ Icc 1 N, g m * W lam mu m *
      (S lam mu (min m j) - S lam mu m * S lam mu j / S lam mu (N + 1)) := by
  unfold cN δ K
  have e1 : ∑ i ∈ Icc 1 j, ((∑ m ∈ Icc i N, g m * W lam mu m) -
      (∑ m ∈ Icc 1 N, g m * W lam mu m * S lam mu m) / S lam mu (N + 1)) /
        (mu i * W lam mu i) =
      ∑ i ∈ Icc 1 j, (∑ m ∈ Icc i N, g m * W lam mu m) / (mu i * W lam mu i) -
      (∑ m ∈ Icc 1 N, g m * W lam mu m * S lam mu m) / S lam mu (N + 1) * S lam mu j := by
    rw [show S lam mu j = ∑ i ∈ Icc 1 j, 1 / (mu i * W lam mu i) from rfl, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  have e2 : ∑ i ∈ Icc 1 j, (∑ m ∈ Icc i N, g m * W lam mu m) / (mu i * W lam mu i) =
      ∑ m ∈ Icc 1 N, g m * W lam mu m * S lam mu (min m j) := by
    have : ∑ i ∈ Icc 1 j, (∑ m ∈ Icc i N, g m * W lam mu m) / (mu i * W lam mu i) =
        ∑ i ∈ Icc 1 j, ∑ m ∈ Icc 1 N,
          if i ≤ m then g m * W lam mu m / (mu i * W lam mu i) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_div, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp at hi ⊢; omega
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_filter, S, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun i _ => by ring
    ext i; simp; omega
  rw [e2, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **Formula (5.3).** If `S_j → ∞` (the chain reaches `0` almost surely) and the costs are
nonnegative, the mean cost from `j` is `Σ_{m ≥ 1} g_m W_m S_{min(m,j)}`. -/
theorem meanCost_eq (hg : ∀ n, 0 ≤ g n) (hS : Tendsto (S lam mu) atTop atTop) (j : ℕ) :
    meanCost lam mu g j = ∑' m, ENNReal.ofReal
      (if 1 ≤ m then g m * W lam mu m * S lam mu (min m j) else 0) := by
  set a : ℕ → ℝ := fun m => if 1 ≤ m then g m * W lam mu m * S lam mu (min m j) else 0
  have ha : ∀ m, 0 ≤ a m := fun m => by
    simp only [a]; split_ifs
    · have := W_pos hp m
      have hs : 0 ≤ S lam mu (min m j) := by
        have := S_mono hp (lam := lam) (mu := mu) (Nat.zero_le (min m j))
        have h0 : S lam mu 0 = 0 := by simp [S]
        linarith
      have := hg m; positivity
    · exact le_rfl
  -- the truncated cost as a sum of nonnegative terms
  set t : ℕ → ℕ → ℝ := fun N m => if 1 ≤ m ∧ m ≤ N then g m * W lam mu m *
    (S lam mu (min m j) - S lam mu m * S lam mu j / S lam mu (N + 1)) else 0
  have hcN : ∀ N, cN lam mu g (N + j) j = ∑ m ∈ range (N + j + 1), t (N + j) m := by
    intro N
    rw [cN_green]
    rw [Finset.range_eq_Ico]
    have : Icc 1 (N + j) = (Ico 0 (N + j + 1)).filter (fun m => 1 ≤ m ∧ m ≤ N + j) := by
      ext m; simp; omega
    rw [this, Finset.sum_filter]
  have hSpos : ∀ N, 0 < S lam mu (N + j + 1) := fun N => S_pos hp (by omega)
  have ht_le : ∀ N m, t (N + j) m ≤ a m := by
    intro N m
    simp only [t, a]
    split_ifs with h1 h2
    · have h0 : S lam mu 0 = 0 := by simp [S]
      have hs1 : 0 ≤ S lam mu m := by
        have := S_mono hp (lam := lam) (mu := mu) (Nat.zero_le m); linarith
      have hs2 : 0 ≤ S lam mu j := by
        have := S_mono hp (lam := lam) (mu := mu) (Nat.zero_le j); linarith
      have : 0 ≤ g m * W lam mu m * (S lam mu m * S lam mu j / S lam mu (N + j + 1)) := by
        have := W_pos hp m; have := hg m
        have := hSpos N
        positivity
      nlinarith
    · omega
    · have := ha m; simp only [a, if_pos ‹1 ≤ m›] at this; exact this
    · exact le_rfl
  have ht_nn : ∀ N m, 0 ≤ t (N + j) m := by
    intro N m
    simp only [t]
    split_ifs with h
    · -- `S_min S_max ≤ S_min S_{N+1}`
      have hmin := S_mono hp (lam := lam) (mu := mu) (Nat.zero_le (min m j))
      have h0 : S lam mu 0 = 0 := by simp [S]
      have hmin0 : 0 ≤ S lam mu (min m j) := by linarith
      have hprod : S lam mu m * S lam mu j = S lam mu (min m j) * S lam mu (max m j) := by
        rcases le_total m j with h' | h'
        · simp [min_eq_left h', max_eq_right h']
        · simp [min_eq_right h', max_eq_left h']; ring
      have hmax : S lam mu (max m j) ≤ S lam mu (N + j + 1) := S_mono hp (by omega)
      have := hSpos N
      have := W_pos hp m; have := hg m
      rw [hprod]
      have : S lam mu (min m j) * S lam mu (max m j) / S lam mu (N + j + 1) ≤
          S lam mu (min m j) := by
        rw [div_le_iff₀ (hSpos N)]
        exact mul_le_mul_of_nonneg_left hmax (by linarith)
      have : 0 ≤ S lam mu (min m j) - S lam mu (min m j) * S lam mu (max m j) /
          S lam mu (N + j + 1) := by linarith
      positivity
    · exact le_rfl
  have ht_lim : ∀ m, Tendsto (fun N => t (N + j) m) atTop (𝓝 (a m)) := by
    intro m
    have hinv : Tendsto (fun N => (S lam mu (N + j + 1))⁻¹) atTop (𝓝 0) :=
      (hS.comp (tendsto_add_atTop_nat (j + 1))).inv_tendsto_atTop.congr fun N => by
        simp [Function.comp, add_assoc]
    have hlim : Tendsto (fun N => g m * W lam mu m *
        (S lam mu (min m j) - S lam mu m * S lam mu j * (S lam mu (N + j + 1))⁻¹)) atTop
        (𝓝 (g m * W lam mu m * (S lam mu (min m j) - S lam mu m * S lam mu j * 0))) :=
      (tendsto_const_nhds.sub (hinv.const_mul _)).const_mul _
    simp only [mul_zero, sub_zero] at hlim
    simp only [a]
    split_ifs with h1
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hN
      simp only [t, show 1 ≤ m ∧ m ≤ N + j from ⟨h1, by omega⟩, div_eq_mul_inv, and_self, if_true]
    · exact tendsto_const_nhds.congr fun N => by simp [t, show ¬ (1 ≤ m) from h1]
  -- compare the two suprema
  unfold meanCost
  rw [ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    rw [hcN, ENNReal.ofReal_sum_of_nonneg fun m _ => ht_nn N m]
    refine le_trans ?_ (le_iSup _ (N + j + 1))
    exact Finset.sum_le_sum fun m _ => ENNReal.ofReal_le_ofReal (ht_le N m)
  · refine iSup_le fun M => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => ha m]
    have hlimM : Tendsto (fun N => ∑ m ∈ range M, t (N + j) m) atTop
        (𝓝 (∑ m ∈ range M, a m)) := tendsto_finset_sum _ fun m _ => ht_lim m
    have := (ENNReal.tendsto_ofReal hlimM)
    refine le_of_tendsto' this fun N => ?_
    refine le_trans ?_ (le_iSup _ N)
    apply ENNReal.ofReal_le_ofReal
    rw [hcN]
    have hz : ∀ m, N + j + 1 ≤ m → t (N + j) m = 0 := fun m hm => by
      simp only [t]; rw [if_neg (by omega)]
    calc ∑ m ∈ range M, t (N + j) m ≤ ∑ m ∈ range (max M (N + j + 1)), t (N + j) m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left _ _))
            fun m _ _ => ht_nn N m
      _ = ∑ m ∈ range (N + j + 1), t (N + j) m := by
          refine (Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) ?_).symm
          intro m hm hm'
          simp at hm hm'
          exact hz m hm'

/-- `W` decays geometrically once the ratios `R_n` are at most `1/2`. -/
lemma W_le_geom {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hR : ∀ n, n₀ ≤ n → lam n / mu (n + 1) ≤ 1 / 2) :
    ∀ m, n₀ ≤ m → W lam mu m ≤ W lam mu n₀ * (1 / 2) ^ (m - n₀) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [W_succ hp (by omega), show m + 1 - n₀ = (m - n₀) + 1 by omega, pow_succ]
    have h1 := hR m hm
    have hW := W_pos hp m
    have h2 : 0 ≤ lam m / mu (m + 1) := div_nonneg (hp.lam_pos m (by omega)).le
      (hp.mu_pos (m + 1) (by omega)).le
    calc W lam mu m * (lam m / mu (m + 1)) ≤ W lam mu n₀ * (1 / 2) ^ (m - n₀) * (1 / 2) :=
          mul_le_mul ih h1 h2 (mul_nonneg (W_pos hp n₀).le (by positivity))
      _ = W lam mu n₀ * ((1 / 2) ^ (m - n₀) * (1 / 2)) := by ring

/-- **Recurrence criterion.** If `μ_m W_m ≤ 1` eventually, then `S_j → ∞`: the chain reaches
`0` almost surely. -/
lemma S_tendsto_of (hev : ∀ᶠ m in atTop, mu m * W lam mu m ≤ 1) :
    Tendsto (S lam mu) atTop atTop := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  set M' := max M 1
  have hlow : ∀ j, M' ≤ j → ((j : ℝ) - M') ≤ S lam mu j := by
    intro j hj
    have h1 : ∑ i ∈ Ioc M' j, (1 : ℝ) ≤ ∑ i ∈ Ioc M' j, 1 / (mu i * W lam mu i) :=
      Finset.sum_le_sum fun i hi => by
        simp at hi
        have h := hM i (by omega)
        have hpos : 0 < mu i * W lam mu i := mul_pos (hp.mu_pos i (by omega)) (W_pos hp i)
        rw [le_div_iff₀ hpos]; linarith
    have h2 : ∑ i ∈ Ioc M' j, 1 / (mu i * W lam mu i) ≤ S lam mu j := by
      unfold S
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega)
        fun i hi _ => by
          simp at hi; have := hp.mu_pos i hi.1; have := W_pos hp i; positivity
    simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] at h1
    rw [Nat.cast_sub hj] at h1
    linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-(M' : ℝ))
    tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop M'] with j hj
  have := hlow j hj; linarith

/-- If `R_n ≤ 1/2` eventually and `μ_m ≤ A (m+1)^3`, then `μ_m W_m → 0`. -/
lemma muW_tendsto_zero {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hR : ∀ n, n₀ ≤ n → lam n / mu (n + 1) ≤ 1 / 2)
    {A : ℝ} (hA : 0 < A) (hmu : ∀ m, 1 ≤ m → mu m ≤ A * ((m : ℝ) + 1) ^ 3) :
    Tendsto (fun m => mu m * W lam mu m) atTop (𝓝 0) := by
  have hgeo := W_le_geom hp hn₀ hR
  have hW0 := W_pos hp n₀
  -- the bound `A (m+1)^3 W_{n₀} 2^{n₀} (1/2)^m → 0`
  have hlim : Tendsto (fun m : ℕ => A * W lam mu n₀ * 2 ^ n₀ * 8 *
      ((m : ℝ) ^ 3 * (1 / 2) ^ m + (1 / 2) ^ m)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
      (show |(1 / 2 : ℝ)| < 1 by norm_num [abs_of_pos])
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have := (h1.add h2).const_mul (A * W lam mu n₀ * 2 ^ n₀ * 8)
    simpa using this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (mul_pos (hp.mu_pos m hm) (W_pos hp m)).le
  · filter_upwards [eventually_ge_atTop n₀] with m hm
    have hmu' := hmu m (by omega)
    have hg := hgeo m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hcube : ((m : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) ^ 3 + 1) := by nlinarith [sq_nonneg (m : ℝ)]
    have hpow : (1 / 2 : ℝ) ^ (m - n₀) = 2 ^ n₀ * (1 / 2) ^ m := by
      have : m = (m - n₀) + n₀ := by omega
      conv_rhs => rw [this, pow_add]
      rw [one_div_pow (n := n₀), ← mul_assoc, mul_comm ((2 : ℝ) ^ n₀), mul_assoc,
        mul_one_div_cancel (by positivity), mul_one]
    calc mu m * W lam mu m ≤ A * ((m : ℝ) + 1) ^ 3 * (W lam mu n₀ * (1 / 2) ^ (m - n₀)) :=
          mul_le_mul hmu' hg (W_pos hp m).le (by positivity)
      _ ≤ A * (8 * ((m : ℝ) ^ 3 + 1)) * (W lam mu n₀ * (2 ^ n₀ * (1 / 2) ^ m)) := by
          rw [hpow]; gcongr
      _ = A * W lam mu n₀ * 2 ^ n₀ * 8 * ((m : ℝ) ^ 3 * (1 / 2) ^ m + (1 / 2) ^ m) := by ring

end ACR.BD
