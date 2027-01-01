/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchGradientProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof
import RicciFlow.Analysis.Calculus.IsometryDerivBoundsForms
import RicciFlow.Analysis.Manifold.ParamDensityTransfer
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant

/-! # Theorem 15.60, the pinch of the row slices: (P3b), the Jacobian gradient bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, TeX lines 5470–5479.

`thm1560RowTransplantPinchGradientJacobian : Thm1560RowTransplantPinchGradientJacobianStatement E`,
proved.

*Proof.* Fix an atlas chart `c'` of `c₀` and a compact `Kz ⊆ c'.target` over `supp v`, and an
orthonormal basis `e` of the model. Near `z ∈ Kz` the Jacobian of `Ψ = Ψ^β_{k,s₀}` is
`J(c'⁻¹ z) = Θ(G_k(z), H(z))`, `Θ(P, Q) = √(det P / det Q)`, `G_k(z)ᵢⱼ` the coordinate expression
of `Ψ^* g_k(T_k + s₀)` and `H(z)ᵢⱼ` that of `g_{s₀}` at `(z, eᵢ, eⱼ)`
(`thm1560PGJ_jacobian_coord`, through `riemannianTransplant_gramDet_ratio`). By `slice_metric`
at order `1`, `G_k → H` in `C¹` on `Kz`; `Θ` is `C¹` on `{det P > 0, det Q > 0}`, which contains
a closed thickening of the compact `{(H(z), H(z))}`, so `‖D(J ∘ c'⁻¹)(z)‖ ≤ C` for large `k`
(`thm1560PGJ_core`). With the uniform coercivity `m |u|² ≤ H(z)(u, u)` on `Kz`,
`|∇J|²_{g_{s₀}} ≤ C² / m` (`thm1560PGJ_gradient_le_of_chart`). Finitely many chart balls cover
`supp v` (`thm1560PGJ_cover`).

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
`hflat` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic lemmas -/

section Generic

/-- A `C¹` function on an open set has a bounded derivative on a closed thickening of a compact
subset. -/
theorem thm1560PGJ_exists_fderiv_bound_near {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] {Θ : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hΘ : ContDiffOn ℝ 1 Θ U) {S : Set V} (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.cthickening ρ S,
      DifferentiableAt ℝ Θ y ∧ ‖fderiv ℝ Θ y‖ ≤ C := by
  obtain ⟨ρ, hρ, hρU⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨C, hC⟩ := hS.cthickening.exists_bound_of_continuousOn
    ((hΘ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hρU)
  refine ⟨ρ, hρ, max C 0, le_max_right _ _, fun y hy => ⟨?_, (hC y hy).trans (le_max_left _ _)⟩⟩
  exact (hΘ.differentiableOn one_ne_zero y (hρU hy)).differentiableAt (hU.mem_nhds (hρU hy))

open scoped Matrix.Norms.Elementwise in
/-- `(P, Q) ↦ √(det P / det Q)` is `C¹` where both determinants are positive. -/
theorem thm1560PGJ_contDiffOn_sqrtDetRatio (n : ℕ) :
    ContDiffOn ℝ 1 (fun x : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Real.sqrt ((Matrix.of x.1).det / (Matrix.of x.2).det))
      {x | 0 < (Matrix.of x.1).det ∧ 0 < (Matrix.of x.2).det} := by
  have hdet : ContDiff ℝ 1 (fun P : Fin n → Fin n → ℝ => (Matrix.of P).det) :=
    (Matrix.contDiff_det (𝕜 := ℝ) (R := ℝ) (n := 1)).comp
      (contDiff_pi.2 fun a => contDiff_pi.2 fun b => contDiff_apply_apply ℝ ℝ a b)
  intro x hx
  exact (((hdet.comp contDiff_fst).contDiffAt.div (hdet.comp contDiff_snd).contDiffAt
    hx.2.ne').sqrt (div_pos hx.1 hx.2).ne').contDiffWithinAt

/-- **The analytic core.** If `F k → H` in `C¹` on `Kz × B₁ × B₁` and the Gram matrices of `H` in
a family `e` of vectors of norm `≤ 1` are positive definite on `Kz`, then the derivatives of
`z ↦ √(det (F k (z, eᵢ, eⱼ)) / det (H (z, eᵢ, eⱼ)))` are eventually bounded on `Kz`. -/
theorem thm1560PGJ_core {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {n : ℕ} (e : Fin n → X) (he : ∀ i, ‖e i‖ ≤ 1) {O Kz : Set X} (hO : IsOpen O)
    (hKz : IsCompact Kz) (hKO : Kz ⊆ O) {F : ℕ → X × X × X → ℝ} {H : X × X × X → ℝ}
    (hH : ContDiffOn ℝ ∞ H (O ×ˢ univ)) (hF : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) (O ×ˢ univ))
    (hconv : MapCPConvergenceOn (Kz ×ˢ (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall 0 1)) 1
      F H)
    (hpos : ∀ z ∈ Kz, 0 < (Matrix.of fun i j => H (z, e i, e j)).det) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ z ∈ Kz,
      ‖fderiv ℝ (fun z' => Real.sqrt ((Matrix.of fun i j => F k (z', e i, e j)).det /
        (Matrix.of fun i j => H (z', e i, e j)).det)) z‖ ≤ C := by
  classical
  set U : Set ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    {x | 0 < (Matrix.of x.1).det ∧ 0 < (Matrix.of x.2).det} with hUdef
  have hdc : Continuous fun P : Fin n → Fin n → ℝ => (Matrix.of P).det :=
    Continuous.matrix_det (by exact continuous_id)
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (hdc.comp continuous_fst)).inter
      (isOpen_lt continuous_const (hdc.comp continuous_snd))
  have hHc : ContinuousOn (fun z : X => fun i j : Fin n => H (z, e i, e j)) Kz := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact hH.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun z hz => ⟨hKO hz, mem_univ _⟩
  set S := (fun z : X => ((fun i j : Fin n => H (z, e i, e j)),
    (fun i j : Fin n => H (z, e i, e j)))) '' Kz with hSdef
  have hS : IsCompact S := hKz.image_of_continuousOn (hHc.prodMk hHc)
  have hSU : S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hpos z hz, hpos z hz⟩
  obtain ⟨ρ, hρ, CΘ, hCΘ0, hCΘ⟩ :=
    thm1560PGJ_exists_fderiv_bound_near hUo (thm1560PGJ_contDiffOn_sqrtDetRatio n) hS hSU
  set K3 := Kz ×ˢ (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : X) 1) with hK3def
  have hK3 : IsCompact K3 :=
    hKz.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hOU : IsOpen (O ×ˢ (univ : Set (X × X))) := hO.prod isOpen_univ
  have hK3O : K3 ⊆ O ×ˢ univ := fun p hp => ⟨hKO hp.1, mem_univ _⟩
  obtain ⟨CH, hCH⟩ := hK3.exists_bound_of_continuousOn
    ((hH.continuousOn_fderiv_of_isOpen hOU (by simp)).mono hK3O)
  obtain ⟨k0, hk0⟩ := hconv (min ρ 1) (by positivity)
  set B := 1 + max CH 0 with hBdef
  have hB0 : 0 ≤ B := by positivity
  refine ⟨CΘ * B, mul_nonneg hCΘ0 hB0, ?_⟩
  filter_upwards [hF, eventually_ge_atTop k0] with k hFk hk z hz
  have hmem : ∀ i j, (z, e i, e j) ∈ K3 := fun i j =>
    ⟨hz, mem_closedBall_zero_iff.2 (he i), mem_closedBall_zero_iff.2 (he j)⟩
  have hnh : ∀ i j, O ×ˢ (univ : Set (X × X)) ∈ 𝓝 (z, e i, e j) := fun i j =>
    hOU.mem_nhds ⟨hKO hz, mem_univ _⟩
  have hFd : ∀ i j, DifferentiableAt ℝ (F k) (z, e i, e j) := fun i j =>
    (hFk.differentiableOn (by simp) _ ⟨hKO hz, mem_univ _⟩).differentiableAt (hnh i j)
  have hHd : ∀ i j, DifferentiableAt ℝ H (z, e i, e j) := fun i j =>
    (hH.differentiableOn (by simp) _ ⟨hKO hz, mem_univ _⟩).differentiableAt (hnh i j)
  have hHb : ∀ i j, ‖fderiv ℝ H (z, e i, e j)‖ ≤ B := fun i j =>
    ((hCH _ (hmem i j)).trans (le_max_left _ _)).trans (by linarith)
  have hFb : ∀ i j, ‖fderiv ℝ (F k) (z, e i, e j)‖ ≤ B := by
    intro i j
    have h1 := hk0 k hk 1 le_rfl _ (hmem i j)
    rw [mapDerivNorm, norm_iteratedFDeriv_one, fderiv_fun_sub (hFd i j) (hHd i j)] at h1
    calc ‖fderiv ℝ (F k) (z, e i, e j)‖ =
          ‖(fderiv ℝ (F k) (z, e i, e j) - fderiv ℝ H (z, e i, e j)) +
            fderiv ℝ H (z, e i, e j)‖ := by rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ (F k) (z, e i, e j) - fderiv ℝ H (z, e i, e j)‖ +
            ‖fderiv ℝ H (z, e i, e j)‖ := norm_add_le _ _
      _ ≤ 1 + max CH 0 := add_le_add (h1.trans (min_le_right _ _))
            ((hCH _ (hmem i j)).trans (le_max_left _ _))
  have hcomp : ∀ (T : X × X × X →L[ℝ] ℝ), ‖T‖ ≤ B →
      ‖T.comp (ContinuousLinearMap.inl ℝ X (X × X))‖ ≤ B := fun T hT =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hT (ContinuousLinearMap.norm_inl_le_one ℝ X (X × X)) (norm_nonneg _) hB0).trans
        (by rw [mul_one]))
  set L := (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (fderiv ℝ (F k) (z, e i, e j)).comp (ContinuousLinearMap.inl ℝ X (X × X))).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (fderiv ℝ H (z, e i, e j)).comp (ContinuousLinearMap.inl ℝ X (X × X))) with hLdef
  have hG : HasFDerivAt (fun z' => ((fun i j : Fin n => F k (z', e i, e j)),
      (fun i j : Fin n => H (z', e i, e j)))) L z :=
    (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j =>
      (hFd i j).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (e i, e j))).prodMk
    (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j =>
      (hHd i j).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z (e i, e j)))
  have hLb : ‖L‖ ≤ B := by
    rw [hLdef, ContinuousLinearMap.opNorm_prod, norm_prod_le_iff]
    exact ⟨ContinuousLinearMap.norm_pi_le_of_le (fun i =>
        ContinuousLinearMap.norm_pi_le_of_le (fun j => hcomp _ (hFb i j)) hB0) hB0,
      ContinuousLinearMap.norm_pi_le_of_le (fun i =>
        ContinuousLinearMap.norm_pi_le_of_le (fun j => hcomp _ (hHb i j)) hB0) hB0⟩
  have hclose : ((fun i j : Fin n => F k (z, e i, e j)), (fun i j : Fin n => H (z, e i, e j))) ∈
      Metric.cthickening ρ S := by
    refine Metric.mem_cthickening_of_dist_le _ _ ρ S ⟨z, hz, rfl⟩ ?_
    rw [Prod.dist_eq, max_le_iff, dist_self]
    refine ⟨?_, hρ.le⟩
    rw [dist_pi_le_iff hρ.le]
    intro i
    rw [dist_pi_le_iff hρ.le]
    intro j
    have h0 := hk0 k hk 0 zero_le_one _ (hmem i j)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    rw [Real.dist_eq]
    exact h0.trans (min_le_left _ _)
  obtain ⟨hΘd, hΘb⟩ := hCΘ _ hclose
  have hfin := hΘd.hasFDerivAt.comp z hG
  have hfd : fderiv ℝ (fun z' => Real.sqrt ((Matrix.of fun i j => F k (z', e i, e j)).det /
      (Matrix.of fun i j => H (z', e i, e j)).det)) z = _ := hfin.fderiv
  rw [hfd]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hΘb hLb (norm_nonneg _) hCΘ0)

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- **The gradient from a chart derivative.** If `m |u|² ≤ g(dc'⁻¹ u, dc'⁻¹ u)` at `z` and
`‖D(f ∘ c'⁻¹)(z)‖ ≤ D`, then `|∇f|²_g ≤ D² / m` at `c'⁻¹ z`. -/
theorem thm1560PGJ_gradient_le_of_chart (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ)
    {c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c'.target) {m D : ℝ} (hm : 0 < m)
    (hmz : ∀ u, m * ‖u‖ ^ 2 ≤ sliceMetricCoord g c' (z, u, u))
    (hD : ‖fderiv ℝ (f ∘ c'.symm) z‖ ≤ D) :
    g.inner (c'.symm z) (gradientFun g f (c'.symm z)) (gradientFun g f (c'.symm z)) ≤
      D ^ 2 / m := by
  by_cases hf : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) f (c'.symm z)
  · have hmd : c'.MDifferentiable (𝓡 d) (𝓡 d) := mdifferentiable_of_mem_atlas hc'
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c'.symm_source])
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin d),
        mfderiv (𝓡 d) (𝓡 d) c'.symm z u = gradientFun g f (c'.symm z) :=
      hbij.2 (gradientFun g f (c'.symm z))
    have hsd : MDifferentiableAt (𝓡 d) (𝓡 d) c'.symm z := mdifferentiableAt_atlas_symm hc' hz
    have h1 : g.inner (c'.symm z) (gradientFun g f (c'.symm z))
        (gradientFun g f (c'.symm z)) = fderiv ℝ (f ∘ c'.symm) z u := by
      rw [inner_gradientFun]
      conv_lhs => rw [← hu]
      rw [← hf.mvfderiv_comp_apply hsd u, mvfderiv_eq_fderiv]
      rfl
    have h2 : sliceMetricCoord g c' (z, u, u) = g.inner (c'.symm z)
        (gradientFun g f (c'.symm z)) (gradientFun g f (c'.symm z)) := by
      rw [← hu]
      rfl
    have h3 : fderiv ℝ (f ∘ c'.symm) z u ≤ D * ‖u‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (f ∘ c'.symm) z).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg u))
    have h4 := hmz u
    rw [h2, h1] at h4
    rw [h1]
    set a := fderiv ℝ (f ∘ c'.symm) z u with ha
    have ha0 : 0 ≤ a := by
      have := metric_inner_self_nonneg g (c'.symm z) (gradientFun g f (c'.symm z))
      rwa [h1] at this
    have hu0 := norm_nonneg u
    have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
    rw [le_div_iff₀ hm]
    have h5 : a * a ≤ D ^ 2 * ‖u‖ ^ 2 := by nlinarith
    have h6 : m * (a * a) ≤ D ^ 2 * a := by
      linarith [mul_le_mul_of_nonneg_left h5 hm.le, mul_le_mul_of_nonneg_left h4 (sq_nonneg D)]
    rcases ha0.eq_or_lt with h | h
    · rw [← h, zero_mul]
      positivity
    · nlinarith
  · rw [gradientFun_eq_zero_of_mfderiv_eq_zero g f (mfderiv_zero_of_not_mdifferentiableAt hf)]
    simp only [map_zero]
    positivity

/-- **Uniform coercivity of a metric in a chart** on a compact subset of the chart target. -/
theorem thm1560PGJ_coercive (g : SmoothRiemannianMetric (𝓡 d) N)
    {c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {Kz : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact Kz) (hKt : Kz ⊆ c'.target) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Kz, ∀ u, m * ‖u‖ ^ 2 ≤ sliceMetricCoord g c' (z, u, u) := by
  have hmax := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc'
  have hP := g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp) c'.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas hmax)
  obtain ⟨m, hm, hmK⟩ := RicciFlow.Analysis.exists_coercive_of_pos hK (hP.continuousOn.mono hKt)
    fun z hz u hu => sliceMetricCoord_pos g hc' (hKt hz) hu
  exact ⟨m, hm, fun z hz u => hmK z hz u⟩

/-- The Gram determinant of a metric in a chart, in a basis of the model, is positive. -/
theorem thm1560PGJ_gram_pos (g : SmoothRiemannianMetric (𝓡 d) N)
    {c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c'.target) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d))) :
    0 < (Matrix.of fun i j => sliceMetricCoord g c' (z, e i, e j)).det := by
  have hmd : c'.MDifferentiable (𝓡 d) (𝓡 d) := mdifferentiable_of_mem_atlas hc'
  have hinj := (hmd.symm.mfderiv_bijective (x := z) (by rwa [c'.symm_source])).1
  have hli : LinearIndependent ℝ (fun i => mfderiv (𝓡 d) (𝓡 d) c'.symm z (e i)) := by
    change LinearIndependent ℝ ((mfderiv (𝓡 d) (𝓡 d) c'.symm z).toLinearMap ∘ e)
    exact e.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  exact (RicciFlow.Analysis.Manifold.ParamDensityTransfer.gram_posDef (g.inner (c'.symm z))
    (g.symm (c'.symm z)) (g.pos (c'.symm z)) hli).det_pos

omit [IsManifold (𝓡 d) ∞ N] in
/-- **Finitely many chart balls.** A family of bounds proved on compacta of atlas charts over a
compact `L` holds on `L`, with the sum of the constants. -/
theorem thm1560PGJ_cover [T2Space N] {L : Set N} (hL : IsCompact L) (Q : ℕ → N → ℝ)
    (hloc : ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ Kz : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact Kz → Kz ⊆ c'.target → (∀ z ∈ Kz, c'.symm z ∈ L) →
      ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, ∀ z ∈ Kz, Q k (c'.symm z) ≤ Λ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, ∀ q ∈ L, Q k q ≤ Λ := by
  classical
  have hr : ∀ q₀ : N, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) q₀ q₀) r ⊆
        (chartAt (EuclideanSpace ℝ (Fin d)) q₀).target := fun q₀ =>
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((chartAt (EuclideanSpace ℝ (Fin d)) q₀).open_target.mem_nhds (mem_chart_target _ q₀))
  choose r hr0 hrt using hr
  have hball : ∀ q₀ : N, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, ∀ q ∈ L,
      q ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q₀).source →
      chartAt (EuclideanSpace ℝ (Fin d)) q₀ q ∈
        Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) q₀ q₀) (r q₀) → Q k q ≤ Λ := by
    intro q₀
    set c' := chartAt (EuclideanSpace ℝ (Fin d)) q₀ with hc'def
    have hcb : IsCompact (c'.symm '' Metric.closedBall (c' q₀) (r q₀)) :=
      (isCompact_closedBall _ _).image_of_continuousOn (c'.continuousOn_symm.mono (hrt q₀))
    have hsrc : L ∩ c'.symm '' Metric.closedBall (c' q₀) (r q₀) ⊆ c'.source := by
      rintro _ ⟨_, z, hz, rfl⟩
      exact c'.map_target (hrt q₀ hz)
    obtain ⟨Λ, hΛ0, hΛ⟩ := hloc c' (chart_mem_atlas _ q₀)
      (c' '' (L ∩ c'.symm '' Metric.closedBall (c' q₀) (r q₀)))
      ((hL.inter_right hcb.isClosed).image_of_continuousOn (c'.continuousOn.mono hsrc))
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact c'.map_source (hsrc hy))
      (by
        rintro _ ⟨y, hy, rfl⟩
        rw [c'.left_inv (hsrc hy)]
        exact hy.1)
    refine ⟨Λ, hΛ0, ?_⟩
    filter_upwards [hΛ] with k hk q hq hqs hqb
    have := hk (c' q) ⟨q, ⟨hq, c' q, hqb, c'.left_inv hqs⟩, rfl⟩
    rwa [c'.left_inv hqs] at this
  choose Λ hΛ0 hΛ using hball
  have hU : ∀ q₀ ∈ L, (chartAt (EuclideanSpace ℝ (Fin d)) q₀).source ∩
      (chartAt (EuclideanSpace ℝ (Fin d)) q₀) ⁻¹'
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin d)) q₀ q₀) (r q₀) ∈ 𝓝 q₀ :=
    fun q₀ _ => ((chartAt (EuclideanSpace ℝ (Fin d)) q₀).isOpen_inter_preimage
      Metric.isOpen_ball).mem_nhds ⟨mem_chart_source _ q₀, Metric.mem_ball_self (hr0 q₀)⟩
  obtain ⟨T, -, hcov⟩ := hL.elim_nhds_subcover _ hU
  refine ⟨∑ q₀ ∈ T, Λ q₀, Finset.sum_nonneg fun q₀ _ => hΛ0 q₀, ?_⟩
  filter_upwards [(eventually_all_finset T).2 fun q₀ _ => hΛ q₀] with k hk q hq
  obtain ⟨q₀, hq₀, hqU⟩ := mem_iUnion₂.1 (hcov hq)
  exact (hk q₀ hq₀ q hq hqU.1 (Metric.ball_subset_closedBall hqU.2)).trans
    (Finset.single_le_sum (fun q₁ _ => hΛ0 q₁) hq₀)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

/-- **The Jacobian in a chart.** At `c'⁻¹ z`, in any basis `e` of the model,
`J = √(det ψ^* g_P(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ) / det g(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ))`. -/
theorem thm1560PGJ_jacobian_coord (g : SmoothRiemannianMetric (𝓡 d) N)
    (gP : SmoothRiemannianMetric 𝓘(ℝ, E) P) (ψ : N → P)
    {c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c'.target) (hψ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm z))
    (e : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ
      (EuclideanSpace ℝ (Fin d))) :
    riemannianTransplantJacobian g gP ψ (c'.symm z) =
      Real.sqrt ((Matrix.of fun i j => rowSliceMetricCoord gP ψ c' (z, e i, e j)).det /
        (Matrix.of fun i j => sliceMetricCoord g c' (z, e i, e j)).det) := by
  classical
  have hmd : c'.MDifferentiable (𝓡 d) (𝓡 d) := mdifferentiable_of_mem_atlas hc'
  have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c'.symm_source])
  have hsd : MDifferentiableAt (𝓡 d) (𝓡 d) c'.symm z := mdifferentiableAt_atlas_symm hc' hz
  set A' : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (mfderiv (𝓡 d) (𝓡 d) c'.symm z).toLinearMap with hA'
  set bc := e.map (LinearEquiv.ofBijective A' hbij) with hbc
  set b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin d)) with hb
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)), ∀ v w,
      B v w = gP.inner (ψ (c'.symm z)) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm z) v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm z) w) :=
    ⟨((gP.inner (ψ (c'.symm z))).bilinearComp (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm z))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm z))).toBilinForm, fun v w => rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)), ∀ v w,
      Cf v w = g.inner (c'.symm z) v w :=
    ⟨(g.inner (c'.symm z)).toBilinForm, fun v w => rfl⟩
  have hJ : riemannianTransplantJacobian g gP ψ (c'.symm z) =
      Real.sqrt ((Matrix.of fun i j => B (b i) (b j)).det /
        (Matrix.of fun i j => Cf (b i) (b j)).det) := by
    simp only [hB, hCf]
    rfl
  have hcomp : mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c'.symm) z =
      (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ (c'.symm z)).comp (mfderiv (𝓡 d) (𝓡 d) c'.symm z) :=
    mfderiv_comp z hψ hsd
  have hG : (Matrix.of fun i j => B (bc i) (bc j)) =
      Matrix.of fun i j => rowSliceMetricCoord gP ψ c' (z, e i, e j) := by
    ext i j
    simp only [Matrix.of_apply, rowSliceMetricCoord, hB, hcomp]
    rfl
  have hC : (Matrix.of fun i j => Cf (bc i) (bc j)) =
      Matrix.of fun i j => sliceMetricCoord g c' (z, e i, e j) := by
    ext i j
    simp only [Matrix.of_apply, hCf]
    rfl
  rw [hJ, ← riemannianTransplant_gramDet_ratio B Cf b bc, hG, hC]

end Generic

/-! ## The estimate in one atlas chart -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **The Jacobian gradient bound on a compact set of an atlas chart**, from `slice_metric` at
order `1`. -/
theorem thm1560PGJ_chart (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ)
    (β : A.ι) (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Kz : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact Kz) (hKt : Kz ⊆ c'.target)
    (hdom : ∀ z ∈ Kz, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom β) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, ∀ z ∈ Kz,
      (c.metric s).inner (c'.symm z)
        (gradientFun (c.metric s) (riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
          (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩)))) (c'.symm z))
        (gradientFun (c.metric s) (riemannianTransplantJacobian (c.metric s)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
          (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩)))) (c'.symm z)) ≤ Λ := by
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))) ℝ
      (EuclideanSpace ℝ (Fin c.dim)),
      e = (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin c.dim))).toBasis := ⟨_, rfl⟩
  have he1 : ∀ i, ‖e i‖ ≤ 1 := fun i => by
    rw [he, OrthonormalBasis.coe_toBasis,
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin c.dim))).orthonormal.1 i]
  have hSo : IsOpen {y : c.Carrier | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom β} :=
    (A.dom_open β).preimage
      (c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const))
  have hO := c'.isOpen_inter_preimage_symm hSo
  have hKO : Kz ⊆ c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom β} :=
    fun z hz => ⟨hKt hz, hdom z hz⟩
  have hmax := IsManifold.subset_maximalAtlas (I := 𝓡 c.dim) (n := ∞) hc'
  obtain ⟨m, hm, hmK⟩ := thm1560PGJ_coercive (c.metric s) hc' hK hKt
  have hF : ∀ᶠ k in atTop, ContDiffOn ℝ ∞
      (rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      ((c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom β}) ×ˢ univ) := by
    filter_upwards [A.eventually_slice_smooth β] with k hsm
    exact rowSliceMetricCoord_contDiffOn _ _ c' hO ((hsm c s hs).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hmax).mono inter_subset_left) fun z hz => hz.2)
  obtain ⟨Cc, -, hCc⟩ := thm1560PGJ_core e he1 hO hK hKO
    ((sliceMetricCoord_contDiffOn (c.metric s) hc').mono
      (prod_mono inter_subset_left subset_rfl)) hF
    (A.slice_metric β c s hs c' hc' Kz hKt hK hdom 1)
    fun z hz => thm1560PGJ_gram_pos (c.metric s) hc' (hKt hz) e
  refine ⟨Cc ^ 2 / m, by positivity, ?_⟩
  filter_upwards [hCc, A.eventually_slice_smooth β] with k hk hsm z hz
  have heq : (riemannianTransplantJacobian (c.metric s)
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
      (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm) =ᶠ[𝓝 z]
      fun z' => Real.sqrt ((Matrix.of fun i j => rowSliceMetricCoord
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩))) c' (z', e i, e j)).det /
        (Matrix.of fun i j => sliceMetricCoord (c.metric s) c' (z', e i, e j)).det) := by
    filter_upwards [hO.mem_nhds (hKO hz)] with z' hz'
    exact thm1560PGJ_jacobian_coord (c.metric s) _ _ hc' hz'.1
      (((hsm c s hs).contMDiffAt (hSo.mem_nhds hz'.2)).mdifferentiableAt (by simp)) e
  refine thm1560PGJ_gradient_le_of_chart (c.metric s) _ hc' (hKt hz) hm (hmK z hz) ?_
  rw [heq.fderiv_eq]
  exact hk z hz

/-! ## (P3b) -/

omit [NeZero (Module.finrank ℝ E)] in
/-- **(P3b), proved: the Jacobians of the `s₀`-slices have a `k`-uniform gradient bound on
`supp v`.** -/
theorem thm1560RowTransplantPinchGradientJacobian :
    Thm1560RowTransplantPinchGradientJacobianStatement.{u} E := by
  intro _ Y Z _ _ φ R C hZ a M _ _ hI hIn hcompat κ _ A _ _ β c₁ c₀ s₁ s₀ _ v _ hvc L δ _ hδ
    htimes _ hWβ
  have hs₀I : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hs₀ : s₀ ∈ c₀.times := interior_subset (htimes s₀ hs₀I).1
  have hΨ : ∀ k, thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀ =
      fun y => A.map β k (c₀.toSpaceTime (y, ⟨s₀, hs₀⟩)) := fun k =>
    funext (thm1560RowSliceMap_of_mem (Z (φ (κ k))) (A.map β k) c₀ hs₀)
  simp only [hΨ]
  exact thm1560PGJ_cover hvc.isCompact _ fun c' hc' Kz hK hKt hKL =>
    thm1560PGJ_chart A β c₀ hs₀ c' hc' hK hKt fun z hz => hWβ s₀ hs₀I hs₀ _ (hKL z hz)

end RicciFlow.Bamler.Structure
