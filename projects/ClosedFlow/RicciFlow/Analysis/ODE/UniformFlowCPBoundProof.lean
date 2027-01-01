/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.ODE.UniformFlowCPBound
import RicciFlow.Analysis.Calculus.SpatialJetTimeDerivative
import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Proof of `UniformFlowCPBoundStatement`

Take `η = ρ / 2`, `η' = 3ρ / 4`, `V' = B_{ρ/4}(K)`, `B = 3` and
`ε = 1 / (2 · 2^p (ρ + 1) p! 3^p)`.

* **Existence** (`exists_flow_of_small_field`). Since `‖X‖ ≤ 1/2` on the tube
  `T = [s₀ - ρ, s₀ + ρ] × B̄_ρ(K)` and `X` is Lipschitz on the compact `T`, Picard–Lindelöf
  (`IsPicardLindelof`, radius `ρ/2`, time `3ρ/4`) gives from every `z ∈ V'` a solution
  `θ(·, z)` on `[-3ρ/4, 3ρ/4]` staying in `B̄_{ρ/2}(z) ⊆ B_ρ(K)`. Joint smoothness follows from
  the foundation's `contDiffOn_solutionFamily_of_stays`, applied first to the backward family
  (initial point at the left end `σ = 0`), whose time-`3ρ/4` slice gives smooth initial data at
  `σ = -3ρ/4` for the forward family.
* **Bounds** (`flow_jet_bound`). With `Θ(σ, z) = (s₀ + σ, θ(σ, z))` put
  `Γ_τ(σ, z) = Θ(τσ, z)` for `τ ∈ [0, 1]`. Then `Γ_0(σ, z) = (s₀, z)` (all jets of order
  `≥ 1` have norm `≤ 1`), `Γ_1 = Θ`, and `∂_τ Γ_τ(w) = (σ, σ · X(Γ_τ(w)))`. By
  `hasDerivAt_iteratedFDeriv_spatial` the full jets `D^i Γ_τ(w)` are differentiable in `τ` with
  derivative `D^i ∂_τ Γ_τ(w)`, which by Leibniz and Faà di Bruno is `≤ 1 + 2^p (ρ+1) p! 3^p ε`
  as long as all `‖D^k Γ_τ(w)‖ ≤ 3`. A barrier argument
  (`image_norm_le_of_norm_deriv_right_lt_deriv_boundary`, barrier `1 + 2τ`) applied to the
  vector of jets of orders `1, …, p` closes the bootstrap: `‖D^i Θ(w)‖ ≤ 3`. The rescaling
  `σ ↦ τσ` turns the mixed time–space jets of `Θ` into spatial jets of a family, so no
  symmetry of higher derivatives is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal

namespace RicciFlow.Analysis.ODE

/-- Every natural order is at most `∞`. -/
theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl n

/-- Jets of order `≥ 1` of a continuous linear map have norm at most that of the map. -/
theorem norm_iteratedFDeriv_succ_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (n + 1) L x‖ ≤ ‖L‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  have hL : fderiv ℝ (⇑L) = fun _ => L := funext fun y => L.fderiv
  rw [hL]
  rcases n with _ | k
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_succ_const]
    simp

theorem norm_iteratedFDeriv_fst_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (x : E × F) :
    ‖iteratedFDeriv ℝ (n + 1) (fun y : E × F => y.1) x‖ ≤ 1 :=
  (norm_iteratedFDeriv_succ_clm_le (ContinuousLinearMap.fst ℝ E F) n x).trans
    (ContinuousLinearMap.norm_fst_le ℝ E F)

theorem norm_iteratedFDeriv_snd_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (x : E × F) :
    ‖iteratedFDeriv ℝ (n + 1) (fun y : E × F => y.2) x‖ ≤ 1 :=
  (norm_iteratedFDeriv_succ_clm_le (ContinuousLinearMap.snd ℝ E F) n x).trans
    (ContinuousLinearMap.norm_snd_le ℝ E F)

/-- **Barrier bootstrap.** If `‖φ 0‖ ≤ 1` and `‖φ'‖ ≤ 3/2` wherever `‖φ‖ ≤ 3` on `[0, 1)`, then
`‖φ 1‖ ≤ 3`. -/
theorem norm_le_three_of_bootstrap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ φ' : ℝ → G} (hφ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ) (h0 : ‖φ 0‖ ≤ 1)
    (hstep : ∀ τ ∈ Ico (0 : ℝ) 1, ‖φ τ‖ ≤ 3 → ‖φ' τ‖ ≤ 3 / 2) : ‖φ 1‖ ≤ 3 := by
  have hB : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := 0) (b := 1) (f := φ)
    (fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hφ x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simpa using h0) hB
    (fun x hx hEq => by
      have h3 : ‖φ x‖ ≤ 3 := by rw [hEq]; linarith [hx.2]
      have := hstep x hx h3
      linarith)
  have := key (right_mem_Icc.2 zero_le_one)
  linarith

/-- **Jet bootstrap for a family.** For a family `g τ` smooth jointly on `J × U` with
`∂_τ g τ = h τ`, if the jets of orders `1, …, p` of `g 0` at `w` are `≤ 1` and those of `h τ` are
`≤ 3/2` whenever those of `g τ` are `≤ 3`, then the jets of `g 1` at `w` are `≤ 3`. -/
theorem norm_iteratedFDeriv_le_three_of_bootstrap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g h : ℝ → E → F} {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U)
    (hJ01 : Icc (0 : ℝ) 1 ⊆ J) (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (J ×ˢ U))
    (hgd : ∀ τ ∈ J, ∀ y ∈ U, HasDerivAt (fun r => g r y) (h τ y) τ)
    {w : E} (hw : w ∈ U) (p : ℕ)
    (h0 : ∀ i, 1 ≤ i → i ≤ p → ‖iteratedFDeriv ℝ i (g 0) w‖ ≤ 1)
    (hstep : ∀ τ ∈ Ico (0 : ℝ) 1,
      (∀ k, 1 ≤ k → k ≤ p → ‖iteratedFDeriv ℝ k (g τ) w‖ ≤ 3) →
      ∀ i, 1 ≤ i → i ≤ p → ‖iteratedFDeriv ℝ i (h τ) w‖ ≤ 3 / 2) :
    ∀ i, 1 ≤ i → i ≤ p → ‖iteratedFDeriv ℝ i (g 1) w‖ ≤ 3 := by
  let φ : ℝ → ((j : Fin p) → ContinuousMultilinearMap ℝ (fun _ : Fin ((j : ℕ) + 1) => E) F) :=
    fun τ j => iteratedFDeriv ℝ ((j : ℕ) + 1) (g τ) w
  let φ' : ℝ → ((j : Fin p) → ContinuousMultilinearMap ℝ (fun _ : Fin ((j : ℕ) + 1) => E) F) :=
    fun τ j => iteratedFDeriv ℝ ((j : ℕ) + 1) (h τ) w
  have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := by
    intro τ hτ
    have hτJ := hJ01 hτ
    refine hasDerivAt_pi.2 fun j => ?_
    have H := RicciFlow.Analysis.Calculus.hasDerivAt_iteratedFDeriv_spatial hJ hU
      ((j : ℕ) + 1) (f := Function.uncurry g) (hg.of_le (natCast_le_infty _)) hτJ hw
    have heq : (fun y => deriv (fun r => Function.uncurry g (r, y)) τ) =ᶠ[𝓝 w] h τ :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun y hy => (hgd τ hτJ y hy).deriv
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) ((j : ℕ) + 1)).eq_of_nhds] at H
    exact H
  have hφ0 : ‖φ 0‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    exact h0 _ (by omega) (by have := j.isLt; omega)
  have hmain := norm_le_three_of_bootstrap hderiv hφ0 (fun τ hτ hφτ => by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    refine hstep τ hτ (fun k hk1 hkp => ?_) _ (by omega) (by have := j.isLt; omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact (norm_le_pi_norm (φ τ) ⟨m, by omega⟩).trans hφτ)
  intro i hi1 hip
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact (norm_le_pi_norm (φ 1) ⟨m, by omega⟩).trans hmain


/-- Picard–Lindelöf, keeping the confinement of the solution to the ball of the hypotheses. -/
theorem exists_picard_confined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E}
    {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := _root_.ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by
    rw [_root_.ODE.FunSpace.compProj_val, ← hα, _root_.ODE.FunSpace.next_apply₀],
    fun t ht => ?_, fun t => α.compProj_mem_closedBall hf.mul_max_le⟩
  apply _root_.ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [_root_.ODE.FunSpace.compProj_of_mem ht', _root_.ODE.FunSpace.next_apply]

/-- **Existence of the flow on a uniform domain.** If `‖X‖ ≤ 1/2` on the tube, the flow from
`B_{ρ/4}(K)` exists, is smooth and stays in the tube for `|σ| < 3ρ/4`. -/
theorem exists_flow_of_small_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s₀ ρ : ℝ} {K : Set V} (hρ : 0 < ρ) (hK : IsCompact K)
    {X : ℝ × V → V} {W : Set (ℝ × V)} (hW : IsOpen W)
    (hTW : Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K ⊆ W) (hX : ContDiffOn ℝ ∞ X W)
    (hXb : ∀ q ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K, ‖X q‖ ≤ 1 / 2) :
    ∃ θ : ℝ × V → V,
      ContDiffOn ℝ ∞ θ (Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ×ˢ thickening (ρ / 4) K) ∧
      (∀ z, θ (0, z) = z) ∧
      ∀ q ∈ Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ×ˢ thickening (ρ / 4) K,
        (s₀ + q.1, θ q) ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K ∧
        HasDerivAt (fun σ => θ (σ, q.2)) (X (s₀ + q.1, θ q)) q.1 := by
  classical
  have hTc : IsCompact (Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K) :=
    isCompact_Icc.prod hK.cthickening
  have hLL : LocallyLipschitzOn (Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K) X := by
    intro q hq
    have h1 : ContDiffAt ℝ 1 X q :=
      ((hX q (hTW hq)).contDiffAt (hW.mem_nhds (hTW hq))).of_le
        (by exact_mod_cast natCast_le_infty 1)
    obtain ⟨C, t, ht, hCt⟩ := h1.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hCt⟩
  obtain ⟨Lc, hLc⟩ := hLL.exists_lipschitzOnWith_of_compact hTc
  have hball : ∀ z ∈ thickening (ρ / 4) K, closedBall z (ρ / 2) ⊆ thickening ρ K := by
    intro z hz x hx
    obtain ⟨k, hk, hzk⟩ := mem_thickening_iff.1 hz
    refine mem_thickening_iff.2 ⟨k, hk, ?_⟩
    have h1 := dist_triangle x z k
    have h2 := mem_closedBall.1 hx
    linarith
  have hTmem : ∀ t ∈ Icc (-(3 * ρ / 4)) (3 * ρ / 4), ∀ x ∈ thickening ρ K,
      ((s₀ + t, x) : ℝ × V) ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K :=
    fun t ht x hx => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      thickening_subset_cthickening ρ K hx⟩
  have hPL : ∀ z ∈ thickening (ρ / 4) K,
      IsPicardLindelof (fun t x => X (s₀ + t, x)) (tmin := -(3 * ρ / 4)) (tmax := 3 * ρ / 4)
        ⟨0, by constructor <;> linarith⟩ z ⟨ρ / 2, by positivity⟩ 0 ⟨1 / 2, by norm_num⟩ Lc := by
    intro z hz
    refine ⟨fun t ht => ?_, fun x hx => ?_, fun t ht x hx => ?_, ?_⟩
    · have hmaps : MapsTo (fun x : V => ((s₀ + t, x) : ℝ × V)) (closedBall z (ρ / 2))
          (Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K) :=
        fun x hx => hTmem t ht x (hball z hz hx)
      have := hLc.comp (LipschitzWith.prodMk_left (s₀ + t)).lipschitzOnWith hmaps
      rw [mul_one] at this
      exact this
    · have hc : ContinuousOn X (Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K) :=
        hX.continuousOn.mono hTW
      exact hc.comp (by fun_prop) fun t ht => hTmem t ht x (hball z hz hx)
    · exact hXb _ (hTmem t ht x (hball z hz hx))
    · change (1 / 2 : ℝ) * max (3 * ρ / 4 - 0) (0 - -(3 * ρ / 4)) ≤ ρ / 2 - 0
      simp only [sub_zero, zero_sub, neg_neg, max_self]
      linarith
  have hex : ∀ z ∈ thickening (ρ / 4) K, ∃ α : ℝ → V, α 0 = z ∧
      (∀ t ∈ Icc (-(3 * ρ / 4)) (3 * ρ / 4),
        HasDerivWithinAt α (X (s₀ + t, α t)) (Icc (-(3 * ρ / 4)) (3 * ρ / 4)) t) ∧
      ∀ t, α t ∈ closedBall z (ρ / 2) := by
    intro z hz
    obtain ⟨α, h0, hd, hb⟩ := exists_picard_confined (hPL z hz) (x := z) (by simp)
    exact ⟨α, h0, hd, hb⟩
  choose! α hα0 hαd hαb using hex
  obtain ⟨γ, hγD, hγ0⟩ : ∃ γ : V → ℝ → V, (∀ z ∈ thickening (ρ / 4) K, γ z = α z) ∧
      ∀ z, γ z 0 = z :=
    ⟨fun z t => if z ∈ thickening (ρ / 4) K then α z t else z,
      fun z hz => funext fun t => by simp [hz],
      fun z => by by_cases hz : z ∈ thickening (ρ / 4) K <;> simp [hz, hα0]⟩
  have hDo : IsOpen (thickening (ρ / 4) K) := isOpen_thickening
  have hVo : IsOpen (thickening ρ K) := isOpen_thickening
  have hJo : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have hJT : ∀ t ∈ Ioo (-ρ) ρ, ∀ x ∈ thickening ρ K, ((s₀ + t, x) : ℝ × V) ∈ W :=
    fun t ht x hx =>
      hTW ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, thickening_subset_cthickening ρ K hx⟩
  have hJT' : ∀ t ∈ Ioo (-ρ) ρ, ∀ x ∈ thickening ρ K, ((s₀ + -t, x) : ℝ × V) ∈ W :=
    fun t ht x hx =>
      hTW ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, thickening_subset_cthickening ρ K hx⟩
  have hvF : ContDiffOn ℝ ∞ (Function.uncurry fun t (x : V) => X (s₀ + t, x))
      (Ioo (-ρ) ρ ×ˢ thickening ρ K) :=
    hX.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × V => ((s₀ + q.1, q.2) : ℝ × V)).contDiffOn
      fun q hq => hJT q.1 hq.1 q.2 hq.2
  have hvB : ContDiffOn ℝ ∞ (Function.uncurry fun t (x : V) => -X (s₀ + -t, x))
      (Ioo (-ρ) ρ ×ˢ thickening ρ K) :=
    (hX.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × V => ((s₀ + -q.1, q.2) : ℝ × V)).contDiffOn
      fun q hq => hJT' q.1 hq.1 q.2 hq.2).neg
  have hβ : ContDiffOn ℝ ∞ (Function.uncurry fun z τ => γ z (-τ))
      (thickening (ρ / 4) K ×ˢ Icc 0 (3 * ρ / 4)) := by
    refine DifferentialGeometry.Analysis.ODE.Flow.contDiffOn_solutionFamily_of_stays hJo hVo hvB
      hDo (a := 0) (b := 3 * ρ / 4) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (a₀ := id) contDiffOn_id (γ := fun z τ => γ z (-τ)) (fun z hz => ⟨?_, ?_⟩)
      (fun z hz τ hτ => ?_)
    · simp [hγ0]
    · intro τ hτ
      change HasDerivWithinAt (fun τ => γ z (-τ)) (-X (s₀ + -τ, γ z (-τ))) (Icc 0 (3 * ρ / 4)) τ
      rw [hγD z hz]
      have hd := hαd z hz (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hmaps : MapsTo Neg.neg (Icc 0 (3 * ρ / 4)) (Icc (-(3 * ρ / 4)) (3 * ρ / 4)) :=
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h2 := hd.scomp τ (hasDerivAt_neg τ).hasDerivWithinAt hmaps
      simp only [neg_smul, one_smul] at h2
      exact h2
    · change γ z (-τ) ∈ thickening ρ K
      rw [hγD z hz]
      exact hball z hz (hαb z hz _)
  have ha₀ : ContDiffOn ℝ ∞ (fun z => γ z (-(3 * ρ / 4))) (thickening (ρ / 4) K) :=
    hβ.comp (contDiffOn_id.prodMk (contDiffOn_const (c := 3 * ρ / 4))) fun z hz =>
      ⟨hz, ⟨by positivity, le_rfl⟩⟩
  have hγs : ContDiffOn ℝ ∞ (Function.uncurry γ)
      (thickening (ρ / 4) K ×ˢ Icc (-(3 * ρ / 4)) (3 * ρ / 4)) := by
    refine DifferentialGeometry.Analysis.ODE.Flow.contDiffOn_solutionFamily_of_stays hJo hVo hvF
      hDo (a := -(3 * ρ / 4)) (b := 3 * ρ / 4)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ha₀ (γ := γ)
      (fun z hz => ⟨rfl, ?_⟩) (fun z hz τ hτ => ?_)
    · rw [hγD z hz]
      exact hαd z hz
    · rw [hγD z hz]
      exact hball z hz (hαb z hz _)
  refine ⟨fun q => γ q.2 q.1, ?_, fun z => hγ0 z, fun q hq => ?_⟩
  · exact hγs.comp (contDiffOn_snd.prodMk contDiffOn_fst) fun q hq =>
      ⟨hq.2, Ioo_subset_Icc_self hq.1⟩
  · have hq1 : q.1 ∈ Icc (-(3 * ρ / 4)) (3 * ρ / 4) := Ioo_subset_Icc_self hq.1
    refine ⟨?_, ?_⟩
    · change ((s₀ + q.1, γ q.2 q.1) : ℝ × V) ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K
      rw [hγD q.2 hq.2]
      exact hTmem q.1 hq1 _ (hball q.2 hq.2 (hαb q.2 hq.2 _))
    · change HasDerivAt (fun σ => γ q.2 σ) (X (s₀ + q.1, γ q.2 q.1)) q.1
      rw [hγD q.2 hq.2]
      exact (hαd q.2 hq.2 q.1 hq1).hasDerivAt (Icc_mem_nhds hq.1.1 hq.1.2)


/-- **Uniform jet bounds.** For a flow `θ` as produced by `exists_flow_of_small_field`, if
`‖D^r X‖ ≤ ε` on the tube for `r ≤ p` with `2^p (ρ+1) p! 3^p ε ≤ 1/2`, then all jets of orders
`1, …, p` of `Θ(σ, z) = (s₀ + σ, θ(σ, z))` are bounded by `3` on `(-5ρ/8, 5ρ/8) × B_{ρ/4}(K)`. -/
theorem flow_jet_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s₀ ρ : ℝ} {K : Set V} (hρ : 0 < ρ)
    {X : ℝ × V → V} {W : Set (ℝ × V)} (hW : IsOpen W)
    (hTW : Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K ⊆ W) (hX : ContDiffOn ℝ ∞ X W)
    {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hεc : 2 ^ p * (ρ + 1) * (p.factorial : ℝ) * 3 ^ p * ε ≤ 1 / 2)
    (hXd : ∀ q ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K, ∀ r : ℕ, r ≤ p →
      ‖iteratedFDeriv ℝ r X q‖ ≤ ε)
    {θ : ℝ × V → V}
    (hθs : ContDiffOn ℝ ∞ θ (Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ×ˢ thickening (ρ / 4) K))
    (hθ0 : ∀ z, θ (0, z) = z)
    (hθ : ∀ q ∈ Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ×ˢ thickening (ρ / 4) K,
      (s₀ + q.1, θ q) ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K ∧
      HasDerivAt (fun σ => θ (σ, q.2)) (X (s₀ + q.1, θ q)) q.1)
    {w : ℝ × V} (hw : w ∈ Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K) :
    ∀ i, 1 ≤ i → i ≤ p →
      ‖iteratedFDeriv ℝ i (fun q : ℝ × V => ((s₀ + q.1, θ q) : ℝ × V)) w‖ ≤ 3 := by
  have hU : IsOpen (Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K) :=
    isOpen_Ioo.prod isOpen_thickening
  have hJ : IsOpen (Ioo (-(6 / 5 : ℝ)) (6 / 5)) := isOpen_Ioo
  have hJ01 : Icc (0 : ℝ) 1 ⊆ Ioo (-(6 / 5 : ℝ)) (6 / 5) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : ∀ τ ∈ Ioo (-(6 / 5 : ℝ)) (6 / 5),
      ∀ y ∈ Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K,
      ((τ * y.1, y.2) : ℝ × V) ∈ Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ×ˢ thickening (ρ / 4) K := by
    intro τ hτ y hy
    refine ⟨?_, hy.2⟩
    have h1 : |τ| ≤ 6 / 5 := abs_le.2 ⟨hτ.1.le, hτ.2.le⟩
    have h2 : |y.1| < 5 * ρ / 8 := abs_lt.2 ⟨hy.1.1, hy.1.2⟩
    have h3 : |τ * y.1| < 3 * ρ / 4 := by
      rw [abs_mul]
      calc |τ| * |y.1| ≤ 6 / 5 * |y.1| := by gcongr
        _ < 6 / 5 * (5 * ρ / 8) := by gcongr
        _ = 3 * ρ / 4 := by ring
    exact abs_lt.1 h3
  have hΘs : ContDiffOn ℝ ∞ (fun q : ℝ × V => ((s₀ + q.1, θ q) : ℝ × V))
      (Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ×ˢ thickening (ρ / 4) K) :=
    (contDiffOn_const.add contDiffOn_fst).prodMk hθs
  have hgs : ContDiffOn ℝ ∞
      (Function.uncurry fun τ (y : ℝ × V) => ((s₀ + τ * y.1, θ (τ * y.1, y.2)) : ℝ × V))
      (Ioo (-(6 / 5 : ℝ)) (6 / 5) ×ˢ (Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K)) :=
    hΘs.comp (by fun_prop : ContDiff ℝ ∞
      fun q : ℝ × (ℝ × V) => ((q.1 * q.2.1, q.2.2) : ℝ × V)).contDiffOn
      fun q hq => hmap q.1 hq.1 q.2 hq.2
  have hgd : ∀ τ ∈ Ioo (-(6 / 5 : ℝ)) (6 / 5),
      ∀ y ∈ Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K,
      HasDerivAt (fun r => ((s₀ + r * y.1, θ (r * y.1, y.2)) : ℝ × V))
        ((y.1, y.1 • X (s₀ + τ * y.1, θ (τ * y.1, y.2))) : ℝ × V) τ := by
    intro τ hτ y hy
    have hq := hmap τ hτ y hy
    have hθd := (hθ _ hq).2
    have h2 := hθd.scomp τ (hasDerivAt_mul_const y.1)
    exact ((hasDerivAt_mul_const y.1).const_add s₀).prodMk h2
  have key := norm_iteratedFDeriv_le_three_of_bootstrap
    (g := fun τ (y : ℝ × V) => ((s₀ + τ * y.1, θ (τ * y.1, y.2)) : ℝ × V))
    (h := fun τ (y : ℝ × V) => ((y.1, y.1 • X (s₀ + τ * y.1, θ (τ * y.1, y.2))) : ℝ × V))
    hJ hU hJ01 hgs hgd hw p ?h0 ?hstep
  · intro i hi1 hip
    have hg1 : (fun y : ℝ × V => ((s₀ + 1 * y.1, θ (1 * y.1, y.2)) : ℝ × V)) =
        fun q : ℝ × V => ((s₀ + q.1, θ q) : ℝ × V) := by
      funext y
      simp
    calc ‖iteratedFDeriv ℝ i (fun q : ℝ × V => ((s₀ + q.1, θ q) : ℝ × V)) w‖
        = ‖iteratedFDeriv ℝ i
            (fun y : ℝ × V => ((s₀ + 1 * y.1, θ (1 * y.1, y.2)) : ℝ × V)) w‖ := by rw [hg1]
      _ ≤ 3 := key i hi1 hip
  · intro i hi1 hip
    have hg0 : (fun y : ℝ × V => ((s₀ + 0 * y.1, θ (0 * y.1, y.2)) : ℝ × V)) =
        fun y : ℝ × V => ((s₀, y.2) : ℝ × V) := by
      funext y
      simp [hθ0]
    change ‖iteratedFDeriv ℝ i
      (fun y : ℝ × V => ((s₀ + 0 * y.1, θ (0 * y.1, y.2)) : ℝ × V)) w‖ ≤ 1
    rw [hg0]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hpm := iteratedFDeriv_prodMk (𝕜 := ℝ) (x := w) (f := fun _ : ℝ × V => s₀)
      (g := fun y : ℝ × V => y.2) (n := ((m + 1 : ℕ) : WithTop ℕ∞)) contDiffAt_const
      contDiffAt_snd (i := m + 1) le_rfl
    rw [hpm, ContinuousMultilinearMap.opNorm_prod, iteratedFDeriv_const_of_ne (by omega)]
    exact max_le (by simp) (norm_iteratedFDeriv_snd_le m w)
  · intro τ hτ hbd i hi1 hip
    have hτJ : τ ∈ Ioo (-(6 / 5 : ℝ)) (6 / 5) := hJ01 (Ico_subset_Icc_self hτ)
    have hgτ : ContDiffOn ℝ ∞ (fun y : ℝ × V => ((s₀ + τ * y.1, θ (τ * y.1, y.2)) : ℝ × V))
        (Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K) :=
      hgs.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hτJ, hy⟩
    have hgτT : ∀ y ∈ Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K,
        ((s₀ + τ * y.1, θ (τ * y.1, y.2)) : ℝ × V) ∈
          Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K :=
      fun y hy => (hθ _ (hmap τ hτJ y hy)).1
    have hXg : ContDiffOn ℝ ∞ (fun y : ℝ × V => X (s₀ + τ * y.1, θ (τ * y.1, y.2)))
        (Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K) :=
      hX.comp hgτ fun y hy => hTW (hgτT y hy)
    change ‖iteratedFDeriv ℝ i (fun y : ℝ × V =>
      ((y.1, y.1 • X (s₀ + τ * y.1, θ (τ * y.1, y.2))) : ℝ × V)) w‖ ≤ 3 / 2
    have hpm := iteratedFDeriv_prodMk (𝕜 := ℝ) (x := w) (f := fun y : ℝ × V => y.1)
      (g := fun y : ℝ × V => y.1 • X (s₀ + τ * y.1, θ (τ * y.1, y.2))) (n := ∞)
      contDiffAt_fst (contDiffAt_fst.smul (hXg.contDiffAt (hU.mem_nhds hw)))
      (i := i) (natCast_le_infty i)
    rw [hpm, ContinuousMultilinearMap.opNorm_prod]
    refine max_le ?_ ?_
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      exact (norm_iteratedFDeriv_fst_le m w).trans (by norm_num)
    have hA : ∀ j, ‖iteratedFDerivWithin ℝ j (fun y : ℝ × V => y.1)
        (Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K) w‖ ≤ ρ + 1 := by
      intro j
      rw [iteratedFDerivWithin_of_isOpen j hU hw]
      rcases j with _ | m
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have := abs_lt.2 ⟨hw.1.1, hw.1.2⟩
        linarith
      · exact (norm_iteratedFDeriv_fst_le m w).trans (by linarith)
    have hB : ∀ k, k ≤ p → ‖iteratedFDerivWithin ℝ k
        (fun y : ℝ × V => X (s₀ + τ * y.1, θ (τ * y.1, y.2)))
        (Ioo (-(5 * ρ / 8)) (5 * ρ / 8) ×ˢ thickening (ρ / 4) K) w‖ ≤
          p.factorial * ε * 3 ^ p := by
      intro k hk
      have hcomp := norm_iteratedFDerivWithin_comp_le (g := X)
        (f := fun y : ℝ × V => ((s₀ + τ * y.1, θ (τ * y.1, y.2)) : ℝ × V)) (n := k)
        (x := w) hX hgτ (natCast_le_infty k) hW.uniqueDiffOn hU.uniqueDiffOn
        (fun y hy => hTW (hgτT y hy)) hw (C := ε) (D := 3) ?hC ?hD
      · have hf : (k.factorial : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_le hk
        have hp3 : (3 : ℝ) ^ k ≤ 3 ^ p := pow_le_pow_right₀ (by norm_num) hk
        refine hcomp.trans ?_
        gcongr
      · intro i' hi'
        rw [iteratedFDerivWithin_of_isOpen i' hW (hTW (hgτT w hw))]
        exact hXd _ (hgτT w hw) i' (hi'.trans hk)
      · intro i' h1 h2
        rw [iteratedFDerivWithin_of_isOpen i' hU hw]
        exact (hbd i' h1 (h2.trans hk)).trans (le_self_pow₀ (by norm_num) (by omega))
    rw [← iteratedFDerivWithin_of_isOpen i hU hw]
    refine (norm_iteratedFDerivWithin_smul_le contDiffOn_fst hXg hU.uniqueDiffOn hw
      (natCast_le_infty i)).trans ?_
    refine (Finset.sum_le_sum (g := fun j =>
      (i.choose j : ℝ) * ((ρ + 1) * (p.factorial * ε * 3 ^ p))) fun j _ => ?_).trans ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hA j) (hB _ (by omega)) (norm_nonneg _)
        (by positivity)) (by positivity)
    · rw [← Finset.sum_mul, show (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = 2 ^ i by
        exact_mod_cast Nat.sum_range_choose i]
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hip
      have hM : 0 ≤ (ρ + 1) * (p.factorial * ε * 3 ^ p) := by positivity
      calc (2 : ℝ) ^ i * ((ρ + 1) * (p.factorial * ε * 3 ^ p))
          ≤ 2 ^ p * ((ρ + 1) * (p.factorial * ε * 3 ^ p)) := by gcongr
        _ = 2 ^ p * (ρ + 1) * p.factorial * 3 ^ p * ε := by ring
        _ ≤ 3 / 2 := by linarith


universe uV

/-- **`UniformFlowCPBoundStatement` holds**, with `η = ρ / 2`, `η' = 3ρ / 4`,
`V' = B_{ρ/4}(K)`, `ε = 1 / (2 · 2^p (ρ + 1) p! 3^p)` and `B = 3`. -/
theorem uniformFlowCPBound : UniformFlowCPBoundStatement.{uV} := by
  intro V _ _ _ s₀ ρ K hρ hK
  refine ⟨ρ / 2, by positivity, fun p => ?_⟩
  have hc1 : (1 : ℝ) ≤ 2 ^ p * (ρ + 1) * (p.factorial : ℝ) * 3 ^ p := by
    have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ p.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 p.factorial_ne_zero
    have h3 : (1 : ℝ) ≤ 3 ^ p := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ ρ + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 ^ p * (ρ + 1) * (p.factorial : ℝ) * 3 ^ p := by gcongr
  set c : ℝ := 2 ^ p * (ρ + 1) * (p.factorial : ℝ) * 3 ^ p with hc
  have hcpos : 0 < c := by linarith
  have hεpos : 0 < 1 / (2 * c) := by positivity
  have hεc : c * (1 / (2 * c)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hεhalf : 1 / (2 * c) ≤ 1 / 2 := by
    have : 1 / (2 * c) ≤ c * (1 / (2 * c)) := le_mul_of_one_le_left hεpos.le hc1
    linarith
  refine ⟨1 / (2 * c), hεpos, 3, fun X W hW hTW hX hXd => ?_⟩
  obtain ⟨θ, hθs, hθ0, hθ⟩ := exists_flow_of_small_field hρ hK hW hTW hX fun q hq => by
    have := hXd q hq 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    linarith
  refine ⟨3 * ρ / 4, by linarith, thickening (ρ / 4) K, isOpen_thickening,
    self_subset_thickening (by positivity) K, fun q => (s₀ + q.1, θ q),
    (contDiffOn_const.add contDiffOn_fst).prodMk hθs, ?_, ?_, ?_⟩
  · intro q hq
    exact (hθ q ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      self_subset_thickening (by positivity) K hq.2⟩).1
  · intro q hq
    refine ⟨hTW (hθ q hq).1, rfl, ?_, (hθ q hq).2⟩
    simp [hθ0]
  · intro q hq r hr1 hrp
    exact flow_jet_bound hρ hW hTW hX hεpos.le hεc hXd hθs hθ0 hθ
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        self_subset_thickening (by positivity) K hq.2⟩ r hr1 hrp

end RicciFlow.Analysis.ODE
