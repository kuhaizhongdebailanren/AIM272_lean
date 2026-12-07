import ACRLifetime.Basic

/-!
# The error identity (Theorem 4.1 and Corollary 4.2 of arXiv:2612.01996)

We work with the matrix form `ẋ = Y A_K Ψ(x)` of Section 2. Complexes are indexed by a finite type
`Cx`; complex `c` has stoichiometric vector `y c`; `K c c'` is the rate constant of `c → c'`
(zero if there is no such reaction). Linkage classes are given by a labelling `lc`.
-/

open Finset Matrix Filter Topology

namespace ACR.General

variable {n : ℕ} {Cx : Type*} [Fintype Cx] [DecidableEq Cx]

/-- `Ψ(x) = (x^{y_c})_c`. -/
def Ψ (y : Cx → Fin n → ℕ) (x : Fin n → ℝ) : Cx → ℝ := fun c => mono x (y c)

/-- The matrix `A_K` with `(A_K)_{c' c} = K_{c → c'}` off the diagonal and
`(A_K)_{c c} = -Σ_d K_{c → d}` (self-loops cancel). -/
def Amat (K : Cx → Cx → ℝ) : Matrix Cx Cx ℝ :=
  fun c' c => K c c' - if c' = c then ∑ d, K c d else 0

/-- The complex matrix `Y`. -/
def Ymat (y : Cx → Fin n → ℕ) : Matrix (Fin n) Cx ℝ := fun i c => (y c i : ℝ)

/-- Steady states of the mass-action system with rate matrix `K`: `Y A_K Ψ(x) = 0`. -/
def Steady (y : Cx → Fin n → ℕ) (K : Cx → Cx → ℝ) (x : Fin n → ℝ) : Prop :=
  Ymat y *ᵥ (Amat K *ᵥ Ψ y x) = 0

/-- The space `I` of vectors whose entries sum to zero on every linkage class. -/
def Ispace {L : Type*} [DecidableEq L] (lc : Cx → L) : Submodule ℝ (Cx → ℝ) where
  carrier := {w | ∀ l, ∑ c ∈ univ.filter (fun c => lc c = l), w c = 0}
  add_mem' := by
    intro a b ha hb l; simp [Finset.sum_add_distrib, ha l, hb l]
  zero_mem' := by intro l; simp
  smul_mem' := by
    intro r a ha l; simp [← Finset.mul_sum, ha l]

/-- Reachability in the reaction graph of `K`. -/
def Reach (K : Cx → Cx → ℝ) : Cx → Cx → Prop := Relation.ReflTransGen fun a b => 0 < K a b

/-- A complex is terminal if it can be reached back from everything it reaches. -/
def Terminal (K : Cx → Cx → ℝ) (c : Cx) : Prop := ∀ c', Reach K c c' → Reach K c' c

lemma Amat_add (K μ : Cx → Cx → ℝ) (ε : ℝ) : Amat (K + ε • μ) = Amat K + ε • Amat μ := by
  ext c' c; simp only [Amat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  split_ifs <;> simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

lemma Amat_mem_I {L : Type*} [DecidableEq L] (lc : Cx → L) (K : Cx → Cx → ℝ)
    (hK : ∀ c d, K c d ≠ 0 → lc c = lc d) (w : Cx → ℝ) : Amat K *ᵥ w ∈ Ispace lc := by
  intro l
  simp only [mulVec, dotProduct, Amat]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : ∑ c' ∈ univ.filter (fun c' => lc c' = l), (K c c' - if c' = c then ∑ d, K c d else 0) * w c
      = w c * (∑ c' ∈ univ.filter (fun c' => lc c' = l), K c c' -
          if lc c = l then ∑ d, K c d else 0) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ring
  rw [this]
  apply mul_eq_zero_of_right
  split_ifs with hc
  · -- `Σ_d K c d = Σ_{d ∈ class} K c d`
    rw [sub_eq_zero, ← Finset.sum_filter_add_sum_filter_not univ (fun d => lc d = l)]
    have : ∑ d ∈ univ.filter (fun d => ¬ lc d = l), K c d = 0 :=
      Finset.sum_eq_zero fun d hd => by
        by_contra h; simp at hd; exact hd (hc ▸ (hK c d h).symm)
    rw [this, add_zero]
  · rw [sub_zero]
    exact Finset.sum_eq_zero fun d hd => by
      by_contra h; simp at hd; exact hc (hd ▸ hK c d h)

section Graph

variable {K : Cx → Cx → ℝ}

omit [Fintype Cx] [DecidableEq Cx] in
lemma Reach.trans' {a b c : Cx} (h1 : Reach K a b) (h2 : Reach K b c) : Reach K a c :=
  Relation.ReflTransGen.trans h1 h2

omit [Fintype Cx] [DecidableEq Cx] in
/-- A reaction out of a terminal complex lands in a terminal complex. -/
lemma terminal_of_step {a b : Cx} (ha : Terminal K a) (hab : 0 < K a b) : Terminal K b := by
  intro c hbc
  have hac : Reach K a c := Relation.ReflTransGen.head hab hbc
  exact (ha c hac).trans (Relation.ReflTransGen.single hab)

omit [DecidableEq Cx] in
/-- Every nonterminal complex reaches a terminal complex. -/
lemma reach_terminal (c : Cx) : ∃ t, Reach K c t ∧ Terminal K t := by
  classical
  induction hcard : (univ.filter (Reach K c)).card using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    by_cases hc : Terminal K c
    · exact ⟨c, Relation.ReflTransGen.refl, hc⟩
    · simp only [Terminal, not_forall] at hc
      obtain ⟨c', hcc', hback⟩ := hc
      have hsub : univ.filter (Reach K c') ⊂ univ.filter (Reach K c) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, Finset.mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩,
            by simpa using hback⟩
        · intro x hx; simp at hx ⊢; exact hcc'.trans hx
      obtain ⟨t, ht, htt⟩ := ih _ (hcard ▸ Finset.card_lt_card hsub) c' rfl
      exact ⟨t, hcc'.trans ht, htt⟩

omit [DecidableEq Cx] in
/-- **Maximum principle.** A function vanishing on terminal complexes and harmonic at every
nonterminal complex vanishes. -/
lemma max_principle (hK : ∀ a b, 0 ≤ K a b) (H : Cx → ℝ) (h0 : ∀ c, Terminal K c → H c = 0)
    (hharm : ∀ b, ¬ Terminal K b → ∑ c, K b c * H c = H b * ∑ d, K b d) : H = 0 := by
  classical
  -- one-sided statement, applied to `H` and `-H`
  have side : ∀ G : Cx → ℝ, (∀ c, Terminal K c → G c = 0) →
      (∀ b, ¬ Terminal K b → ∑ c, K b c * G c = G b * ∑ d, K b d) → ∀ c, G c ≤ 0 := by
    intro G hG0 hGh
    by_contra hneg; push_neg at hneg
    obtain ⟨c₀, hc₀⟩ := hneg
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ G ⟨c₀, mem_univ _⟩
    set M := G m
    have hM : 0 < M := lt_of_lt_of_le hc₀ (hm c₀ (mem_univ _))
    have prop : ∀ c, Reach K m c → G c = M := by
      intro c hmc
      induction hmc with
      | refl => rfl
      | tail _ hab ih =>
        rename_i a b _
        have hnt : ¬ Terminal K a := fun ht => by rw [hG0 a ht] at ih; linarith
        have hsum : ∑ c, K a c * (G c - M) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hGh a hnt, ih]; ring
        have hle : ∀ c ∈ univ, K a c * (G c - M) ≤ 0 := fun c _ =>
          mul_nonpos_of_nonneg_of_nonpos (hK a c) (by linarith [hm c (mem_univ _)])
        have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hsum b (mem_univ _)
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
    obtain ⟨t, hmt, ht⟩ := reach_terminal (K := K) m
    have := prop t hmt
    rw [hG0 t ht] at this; linarith
  funext c
  have h1 := side H h0 hharm c
  have h2 := side (fun c => -H c) (fun c hc => by simp [h0 c hc]) (fun b hb => by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, hharm b hb]) c
  simp at h2; simp; linarith

end Graph

section Block

open scoped Classical

variable (K : Cx → Cx → ℝ)

/-- The nonterminal complexes. -/
abbrev NT := {c : Cx // ¬ Terminal K c}

/-- The block `A_{N₀ N₀}` of the matrix of the original network. -/
noncomputable def Bmat : Matrix (NT K) (NT K) ℝ := fun a b => Amat K a.1 b.1

variable {K}

/-- No reaction leads from a terminal complex to a nonterminal one, so
`(A w)_{N₀} = A_{N₀N₀} w_{N₀}`. -/
lemma Amat_restrict (hK : ∀ a b, 0 ≤ K a b) (w : Cx → ℝ) (a : NT K) :
    (Amat K *ᵥ w) a.1 = (Bmat K *ᵥ fun b => w b.1) a := by
  classical
  simp only [mulVec, dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => ¬ Terminal K c)]
  have : ∑ c : {c // ¬ ¬ Terminal K c}, Amat K a.1 c.1 * w c.1 = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : Terminal K c.1 := not_not.1 c.2
    have hK0 : K c.1 a.1 = 0 := by
      by_contra h
      exact a.2 (terminal_of_step hc (lt_of_le_of_ne (hK _ _) (Ne.symm h)))
    have hne : a.1 ≠ c.1 := fun h => a.2 (h ▸ hc)
    simp [Amat, hK0, hne]
  rw [this, add_zero]; rfl

/-- **The nonterminal block is invertible** (maximum principle). -/
lemma Bmat_isUnit (hK : ∀ a b, 0 ≤ K a b) : IsUnit (Bmat K) := by
  classical
  rw [← Matrix.vecMul_injective_iff_isUnit]
  intro h₁ h₂ heq
  have hlin : ∀ h : NT K → ℝ, h ᵥ* Bmat K = 0 → h = 0 := by
    intro h hh
    let H : Cx → ℝ := fun c => if hc : ¬ Terminal K c then h ⟨c, hc⟩ else 0
    have hH0 : ∀ c, Terminal K c → H c = 0 := fun c hc => by simp [H, hc]
    have hharm : ∀ b, ¬ Terminal K b → ∑ c, K b c * H c = H b * ∑ d, K b d := by
      intro b hb
      have := congrFun hh ⟨b, hb⟩
      simp only [vecMul, dotProduct, Bmat, Amat, Pi.zero_apply] at this
      have e1 : ∑ c, K b c * H c = ∑ a : NT K, h a * K b a.1 := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun c => ¬ Terminal K c)]
        have : ∑ c : {c // ¬ ¬ Terminal K c}, K b c.1 * H c.1 = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [H, not_not.1 c.2]
        rw [this, add_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [H, c.2, mul_comm]
      have e3 : ∑ a : NT K, h a * (if a.1 = b then ∑ d, K b d else 0) = h ⟨b, hb⟩ * ∑ d, K b d := by
        rw [Finset.sum_eq_single ⟨b, hb⟩]
        · simp
        · intro a _ hne
          have : a.1 ≠ b := fun h' => hne (Subtype.ext h')
          simp [this]
        · simp
      have e4 : ∑ a : NT K, h a * K b a.1 - h ⟨b, hb⟩ * ∑ d, K b d = 0 := by
        calc ∑ a : NT K, h a * K b a.1 - h ⟨b, hb⟩ * ∑ d, K b d
            = ∑ a : NT K, h a * K b a.1 -
                ∑ a : NT K, h a * (if a.1 = b then ∑ d, K b d else 0) := by rw [e3]
          _ = ∑ a : NT K, h a * (K b a.1 - if a.1 = b then ∑ d, K b d else 0) := by
                rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
          _ = 0 := this
      rw [e1, show H b = h ⟨b, hb⟩ by simp [H, hb]]; linarith
    have := max_principle hK H hH0 hharm
    funext a
    have := congrFun this a.1
    simpa [H, a.2] using this
  simp only at heq
  have := hlin (h₁ - h₂) (by rw [sub_vecMul, heq, sub_self])
  exact sub_eq_zero.1 this

end Block

section Identity

open scoped Classical

lemma mono_add (x : Fin n → ℝ) (a b : Fin n → ℕ) : mono x (a + b) = mono x a * mono x b := by
  simp [mono, pow_add, Finset.prod_mul_distrib]

lemma mono_single (x : Fin n → ℝ) (i : Fin n) (k : ℕ) : mono x (Pi.single i k) = x i ^ k := by
  simp only [mono]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma mono_pos {x : Fin n → ℝ} (hx : IsPos x) (y : Fin n → ℕ) : 0 < mono x y :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

variable {y : Cx → Fin n → ℕ} {K μ : Cx → Cx → ℝ} {L : Type*} [DecidableEq L] {lc : Cx → L}

/-- **Theorem 4.1 (error identity).** Let the original system (rate matrix `K`) have deficiency
one, in the form `dim(ker Y ∩ I) = 1`, and a positive steady state `x*`, and let `u, v` be
nonterminal complexes with `v - u = k eᵢ`. Let the completion have rate matrix `K + ε μ`, where the
added reactions `μ` stay inside linkage classes. Then there are constants `γ_c`, depending only on
`K`, `μ` and `x*`, such that every positive steady state `z` of the completion satisfies
`zᵢ^k - (x*ᵢ)^k = ε Σ_c γ_c z^{y_c - u}`. -/
theorem error_identity (hK : ∀ a b, 0 ≤ K a b)
    (hlcK : ∀ c d, K c d ≠ 0 → lc c = lc d) (hlcμ : ∀ c d, μ c d ≠ 0 → lc c = lc d)
    (hdef : Module.finrank ℝ ↥(LinearMap.ker (Ymat y).mulVecLin ⊓ Ispace lc) = 1)
    {xs : Fin n → ℝ} (hxs : IsPos xs) (hss : Steady y K xs)
    {u v : Cx} (hu : ¬ Terminal K u) (hv : ¬ Terminal K v) {i : Fin n} {k : ℕ}
    (hyv : y v = y u + Pi.single i k) :
    ∃ γ : Cx → ℝ, ∀ (ε : ℝ) (z : Fin n → ℝ), IsPos z → Steady y (K + ε • μ) z →
      z i ^ k - xs i ^ k = ε * ∑ c, γ c * (Ψ y z c / Ψ y z u) := by
  set S := LinearMap.ker (Ymat y).mulVecLin ⊓ Ispace lc
  set B := Bmat K
  have hB : IsUnit B := Bmat_isUnit hK
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  set Binv := B⁻¹
  have hinv : Binv * B = 1 := Matrix.nonsing_inv_mul B hBdet
  let uN : NT K := ⟨u, hu⟩
  let vN : NT K := ⟨v, hv⟩
  set a := xs i ^ k
  refine ⟨fun c => ∑ b : NT K, (a * Binv uN b - Binv vN b) * Amat μ b.1 c, ?_⟩
  intro ε z hz hzs
  -- the vector `d = A₀ Ψ(x*)`
  set d := Amat K *ᵥ Ψ y xs
  have hdS : d ∈ S := ⟨LinearMap.mem_ker.2 hss, Amat_mem_I lc K hlcK _⟩
  have hd0 : d ≠ 0 := by
    intro h0
    have hr : B *ᵥ (fun b : NT K => Ψ y xs b.1) = 0 := by
      funext b; rw [← Amat_restrict hK]; simp [d] at h0; simp [h0]
    have hinj : (fun b : NT K => Ψ y xs b.1) = 0 := by
      have := congrArg (Binv *ᵥ ·) hr
      simpa [Matrix.mulVec_mulVec, hinv] using this
    have := congrFun hinj uN
    exact (mono_pos hxs (y u)).ne' (by simpa [Ψ, uN] using this)
  -- the vector `w = A_ε Ψ(z)` lies in the line spanned by `d`
  set w := Amat (K + ε • μ) *ᵥ Ψ y z
  have hwS : w ∈ S := by
    refine ⟨LinearMap.mem_ker.2 hzs, Amat_mem_I lc _ ?_ _⟩
    intro c e hce
    by_cases h1 : K c e = 0
    · have : μ c e ≠ 0 := by
        intro h2; apply hce; simp [h1, h2]
      exact hlcμ c e this
    · exact hlcK c e h1
  obtain ⟨η, hη⟩ := (finrank_eq_one_iff_of_nonzero' (⟨d, hdS⟩ : S)
    (by simpa using hd0)).1 hdef ⟨w, hwS⟩
  have hwd : w = η • d := by simpa using (congrArg Subtype.val hη).symm
  -- restrict to the nonterminal complexes
  set g : NT K → ℝ := fun b => (Amat μ *ᵥ Ψ y z) b.1
  have hres : B *ᵥ (fun b : NT K => Ψ y z b.1 - η * Ψ y xs b.1) = -ε • g := by
    funext b
    have h1 := congrFun hwd b.1
    simp only [w, Amat_add, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, d] at h1
    rw [Amat_restrict hK, Amat_restrict hK] at h1
    have : (B *ᵥ fun b : NT K => Ψ y z b.1 - η * Ψ y xs b.1) b =
        (B *ᵥ fun b : NT K => Ψ y z b.1) b - η * (B *ᵥ fun b : NT K => Ψ y xs b.1) b := by
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; simp only [Pi.smul_apply, smul_eq_mul, g]
    linarith
  have hsol : (fun b : NT K => Ψ y z b.1 - η * Ψ y xs b.1) = Binv *ᵥ (-ε • g) := by
    rw [← hres, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hU := congrFun hsol uN
  have hV := congrFun hsol vN
  simp only [uN, vN] at hU hV
  -- `Ψ(z)_v = zᵢ^k Ψ(z)_u` and `Ψ(x*)_v = (x*ᵢ)^k Ψ(x*)_u`
  have hzv : Ψ y z v = z i ^ k * Ψ y z u := by simp [Ψ, hyv, mono_add, mono_single]; ring
  have hxv : Ψ y xs v = a * Ψ y xs u := by simp [Ψ, hyv, mono_add, mono_single, a]; ring
  have hzu : 0 < Ψ y z u := mono_pos hz _
  rw [hzv, hxv] at hV
  -- combine
  have key : Ψ y z u * (z i ^ k - a) =
      ε * ∑ c, (∑ b : NT K, (a * Binv uN b - Binv vN b) * Amat μ b.1 c) * Ψ y z c := by
    have e1 : ∑ c, (∑ b : NT K, (a * Binv uN b - Binv vN b) * Amat μ b.1 c) * Ψ y z c =
        ∑ b : NT K, (a * Binv uN b - Binv vN b) * g b := by
      simp only [g, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1]
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hU hV
    have eU : ∑ b, Binv uN b * (-ε * g b) = -ε * ∑ b, Binv uN b * g b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have eV : ∑ b, Binv vN b * (-ε * g b) = -ε * ∑ b, Binv vN b * g b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have eW : ∑ b : NT K, (a * Binv uN b - Binv vN b) * g b =
        a * ∑ b, Binv uN b * g b - ∑ b, Binv vN b * g b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eW]
    rw [eU] at hU; rw [eV] at hV
    linear_combination (-a) * hU + hV
  have : ∑ c, (∑ b : NT K, (a * Binv uN b - Binv vN b) * Amat μ b.1 c) * (Ψ y z c / Ψ y z u) =
      (∑ c, (∑ b : NT K, (a * Binv uN b - Binv vN b) * Amat μ b.1 c) * Ψ y z c) / Ψ y z u := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, mul_div_assoc', eq_div_iff hzu.ne', ← key]; ring

/-- `|z^k - a^k| ≥ a^{k-1} |z - a|` for `z, a > 0`. -/
lemma pow_sub_ge {z a : ℝ} (hz : 0 < z) (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    a ^ (k - 1) * |z - a| ≤ |z ^ k - a ^ k| := by
  have hg := geom_sum₂_mul z a k
  have hsum : a ^ (k - 1) ≤ ∑ j ∈ Finset.range k, z ^ j * a ^ (k - 1 - j) := by
    have h0 : (0:ℕ) ∈ Finset.range k := Finset.mem_range.2 hk
    calc a ^ (k - 1) = z ^ 0 * a ^ (k - 1 - 0) := by simp
      _ ≤ ∑ j ∈ Finset.range k, z ^ j * a ^ (k - 1 - j) :=
        Finset.single_le_sum (f := fun j => z ^ j * a ^ (k - 1 - j))
          (fun j _ => by positivity) h0
  have hs0 : 0 ≤ ∑ j ∈ Finset.range k, z ^ j * a ^ (k - 1 - j) :=
    Finset.sum_nonneg fun j _ => by positivity
  rw [← hg, abs_mul, abs_of_nonneg hs0]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- **Theorem 4.1 with the bound (4.2) and Corollary 4.2.** -/
theorem error_identity_bound (hK : ∀ a b, 0 ≤ K a b)
    (hlcK : ∀ c d, K c d ≠ 0 → lc c = lc d) (hlcμ : ∀ c d, μ c d ≠ 0 → lc c = lc d)
    (hdef : Module.finrank ℝ ↥(LinearMap.ker (Ymat y).mulVecLin ⊓ Ispace lc) = 1)
    {xs : Fin n → ℝ} (hxs : IsPos xs) (hss : Steady y K xs)
    {u v : Cx} (hu : ¬ Terminal K u) (hv : ¬ Terminal K v) {i : Fin n} {k : ℕ} (hk : 0 < k)
    (hyv : y v = y u + Pi.single i k) :
    ∃ γ : Cx → ℝ,
      -- the identity (4.1)
      (∀ (ε : ℝ) (z : Fin n → ℝ), IsPos z → Steady y (K + ε • μ) z →
        z i ^ k - xs i ^ k = ε * ∑ c, γ c * (Ψ y z c / Ψ y z u)) ∧
      -- the bound (4.2), with `M = max |γ_c|`
      (∀ (ε : ℝ) (z : Fin n → ℝ), 0 ≤ ε → IsPos z → Steady y (K + ε • μ) z →
        |z i - xs i| ≤ (univ.sup' ⟨u, mem_univ u⟩ fun c => |γ c|) / xs i ^ (k - 1) *
          (ε * ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u)) ∧
      -- Corollary 4.2
      (∀ {m' : ℕ} (tot : (Fin n → ℝ) → (Fin m' → ℝ)) (c₀ : Fin m' → ℝ) (l₁ C m δ : ℝ),
        0 < l₁ → 0 < m → 0 < δ →
        (∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), ∀ l ≥ l₁, ∀ z, IsPos z → Steady y (K + ε • μ) z → tot z = l • c₀ →
          ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u ≤ C * l ^ m) →
        ∃ A > 0, ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), ∀ l ∈ Set.Icc l₁ (A * ε ^ (-1 / m)), ∀ z, IsPos z →
          Steady y (K + ε • μ) z → tot z = l • c₀ →
          z i ∈ Set.Icc ((1 - δ) * xs i) ((1 + δ) * xs i)) := by
  obtain ⟨γ, hγ⟩ := error_identity (μ := μ) hK hlcK hlcμ hdef hxs hss hu hv hyv
  set M := univ.sup' ⟨u, mem_univ u⟩ fun c => |γ c|
  have hM : ∀ c, |γ c| ≤ M := fun c => Finset.le_sup' (fun c => |γ c|) (mem_univ c)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM u)
  have ha := hxs i
  have hak : 0 < xs i ^ (k - 1) := pow_pos ha _
  -- the bound
  have bound : ∀ (ε : ℝ) (z : Fin n → ℝ), 0 ≤ ε → IsPos z → Steady y (K + ε • μ) z →
      |z i - xs i| ≤ M / xs i ^ (k - 1) *
        (ε * ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u) := by
    intro ε z he hz hzs
    have hid := hγ ε z hz hzs
    have hw : ∀ c, 0 ≤ Ψ y z c / Ψ y z u := fun c =>
      div_nonneg (mono_pos hz _).le (mono_pos hz _).le
    have h1 : |z i ^ k - xs i ^ k| ≤ M * (ε * ∑ c ∈ univ.filter (fun c => γ c ≠ 0),
        Ψ y z c / Ψ y z u) := by
      rw [hid, abs_mul, abs_of_nonneg he]
      have : |∑ c, γ c * (Ψ y z c / Ψ y z u)| ≤
          M * ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u := by
        rw [← Finset.sum_filter_ne_zero]
        calc |∑ c ∈ univ.filter (fun c => γ c * (Ψ y z c / Ψ y z u) ≠ 0),
              γ c * (Ψ y z c / Ψ y z u)|
            ≤ ∑ c ∈ univ.filter (fun c => γ c * (Ψ y z c / Ψ y z u) ≠ 0),
              |γ c * (Ψ y z c / Ψ y z u)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ c ∈ univ.filter (fun c => γ c ≠ 0), |γ c * (Ψ y z c / Ψ y z u)| := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
                exact fun h => hc (by simp [h])
              · intro c _ _; exact abs_nonneg _
          _ = ∑ c ∈ univ.filter (fun c => γ c ≠ 0), |γ c| * (Ψ y z c / Ψ y z u) :=
              Finset.sum_congr rfl fun c _ => by rw [abs_mul, abs_of_nonneg (hw c)]
          _ ≤ ∑ c ∈ univ.filter (fun c => γ c ≠ 0), M * (Ψ y z c / Ψ y z u) :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hM c) (hw c)
          _ = M * ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u := by
              rw [Finset.mul_sum]
      calc ε * |∑ c, γ c * (Ψ y z c / Ψ y z u)| ≤
          ε * (M * ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u) :=
            mul_le_mul_of_nonneg_left this he
        _ = _ := by ring
    have h2 := pow_sub_ge (hz i) ha hk
    rw [div_mul_eq_mul_div, le_div_iff₀ hak, mul_comm]
    linarith
  refine ⟨γ, hγ, bound, ?_⟩
  intro m' tot c₀ l₁ C m δ hl₁ hm hδ hC
  -- choose `A` with `M C A^m ≤ δ a* a*^{k-1}`
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set A := (δ * xs i * xs i ^ (k - 1) / ((M + 1) * C')) ^ (1 / m)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨A, hA, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with ε hε he l hl z hz hzs hzt
  have he : 0 < ε := he
  have hl0 : 0 < l := lt_of_lt_of_le hl₁ hl.1
  have hb := bound ε z he.le hz hzs
  have hs := hε l hl.1 z hz hzs hzt
  -- `ε l^m ≤ A^m`
  have hlm : ε * l ^ m ≤ δ * xs i * xs i ^ (k - 1) / ((M + 1) * C') := by
    have h1 : l ^ m ≤ (A * ε ^ (-1 / m)) ^ m := Real.rpow_le_rpow hl0.le hl.2 hm.le
    have h2 : (A * ε ^ (-1 / m)) ^ m = δ * xs i * xs i ^ (k - 1) / ((M + 1) * C') * ε⁻¹ := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg he.le _), ← Real.rpow_mul he.le,
        ← Real.rpow_mul (by positivity)]
      rw [show 1 / m * m = (1:ℝ) by field_simp, show -1 / m * m = (-1:ℝ) by field_simp,
        Real.rpow_one, Real.rpow_neg_one]
    rw [h2] at h1
    calc ε * l ^ m ≤ ε * (δ * xs i * xs i ^ (k - 1) / ((M + 1) * C') * ε⁻¹) :=
          mul_le_mul_of_nonneg_left h1 he.le
      _ = _ := by field_simp
  have hsum0 : 0 ≤ ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u :=
    Finset.sum_nonneg fun c _ => div_nonneg (mono_pos hz _).le (mono_pos hz _).le
  have hsC : ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u ≤ C' * l ^ m :=
    hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hl0.le _))
  have hfin : |z i - xs i| ≤ δ * xs i := by
    calc |z i - xs i| ≤ M / xs i ^ (k - 1) *
          (ε * ∑ c ∈ univ.filter (fun c => γ c ≠ 0), Ψ y z c / Ψ y z u) := hb
      _ ≤ (M + 1) / xs i ^ (k - 1) * (ε * (C' * l ^ m)) := by
          apply mul_le_mul (div_le_div_of_nonneg_right (by linarith) hak.le)
            (mul_le_mul_of_nonneg_left hsC he.le) (by positivity) (by positivity)
      _ = (M + 1) * C' / xs i ^ (k - 1) * (ε * l ^ m) := by ring
      _ ≤ (M + 1) * C' / xs i ^ (k - 1) * (δ * xs i * xs i ^ (k - 1) / ((M + 1) * C')) :=
          mul_le_mul_of_nonneg_left hlm (by positivity)
      _ = δ * xs i := by field_simp
  rw [abs_le] at hfin
  constructor <;> nlinarith

/-- Setting `ε = 0` in the identity recovers the Shinar–Feinberg theorem: every positive steady
state of the original system has `xᵢ = x*ᵢ`. -/
theorem shinar_feinberg (hK : ∀ a b, 0 ≤ K a b)
    (hlcK : ∀ c d, K c d ≠ 0 → lc c = lc d)
    (hdef : Module.finrank ℝ ↥(LinearMap.ker (Ymat y).mulVecLin ⊓ Ispace lc) = 1)
    {xs : Fin n → ℝ} (hxs : IsPos xs) (hss : Steady y K xs)
    {u v : Cx} (hu : ¬ Terminal K u) (hv : ¬ Terminal K v) {i : Fin n} {k : ℕ} (hk : 0 < k)
    (hyv : y v = y u + Pi.single i k) {z : Fin n → ℝ} (hz : IsPos z) (hzs : Steady y K z) :
    z i = xs i := by
  obtain ⟨γ, hγ⟩ := error_identity (μ := 0) hK hlcK (fun c d h => absurd rfl h) hdef hxs hss hu
    hv hyv
  have := hγ 0 z hz (by simpa using hzs)
  rw [zero_mul, sub_eq_zero] at this
  exact (pow_left_inj₀ (hz i).le (hxs i).le hk.ne').1 this

end Identity

end ACR.General
