/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.LinearCovectorGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CovectorPullback
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarUnitBounds

/-! # Uniform intrinsic bound for the gradient of a transported angular rotation -/

noncomputable section
open Manifold Filter Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow BryantBlueprint BryantLaw

namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; Cart, (TangentSpace I₄ : M → Type _)⟯

/-- The gradient of the given lifted linear rotation stays bounded along the
whole end. The norm is the intrinsic Hilbert--Schmidt norm of its metric-dual
covariant derivative. -/
theorem rotation_lift_field_gradient_bounded (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : Cart →L[ℝ] Cart)
    (ha : ∀ z, ⟪z, A z⟫_ℝ = 0) (U : Vec)
    (hU : ∀ y : Cart, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y) :
    ∃ B ≥ 0, ∀ᶠ x in comap (norm : Cart → ℝ) atTop,
      √(normSq0S g (C.chart x) 2 (metricNabla0S g (metricDualOneForm g U) (C.chart x))) ≤ B := by
  obtain ⟨J, hJ, D, hD, hjet⟩ := polarGramModel_unit_bounds C hs he
  let S := sphere (0 : Cart) 1
  have hS : IsCompact S := isCompact_sphere ..
  obtain ⟨G, hmet⟩ : ∃ G : ℝ, ∀ᶠ R : ℝ in atTop, ∀ y ∈ S,
      ‖polarGramModel C R 0 y‖ ≤ G := by
    apply compact_bound_of_product_bounds hS
    intro y hy
    let L := (atTop : Filter ℝ) ×ˢ 𝓝 y
    have hy₁ : ‖y‖ = 1 := by simpa [S] using hy
    apply MovingJetBound.zero_iff.mp
    exact polarGramModel_spatial_jets C hs he.curvature he.uniform_round he.angular_jets
      he.scalar_leading (tendsto_fst : Tendsto Prod.fst L atTop)
      (tendsto_const_nhds (x := (0:ℝ))) (tendsto_snd : Tendsto Prod.snd L (𝓝 y))
      (by norm_num) (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero)) 0
  let G' := max 0 G
  let K := 4 * (D * √J * ‖A‖ * √J + G' * (‖A‖ * √J) * √J +
    G' * ‖A‖ * (J * (3/2 * D * √J * √J)))
  have hG' : 0 ≤ G' := le_max_left ..
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [tendsto_comap.eventually (hjet.and hmet), tendsto_comap.eventually_gt_atTop
    (C.start + 2)] with x h hx
  let R := ‖x‖
  let y := radialDirection x
  have hr : 0 < R := by linarith only [hx,C.start_pos]
  have hy : ‖y‖ = 1 := norm_radialDirection hr
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hheight : movingHeight R 0 (Real.log ‖y‖) = R := by simp [movingHeight,hy]
  let Φ := normalMovingChart C R 0 hr
  have hmap : Φ y = C.chart x := by
    rw [normalMovingChart_apply,logPolarMap_eq,hheight]
    rw [BryantBlueprint.radialDirection,hy,inv_one,one_smul,norm_smul_radialDirection hr]
  have htail : C.start + 2 < movingHeight R 0 (Real.log ‖y‖) := by
    rw [hheight]
    exact hx
  have hstart : C.start < movingHeight R 0 (Real.log ‖y‖) := by linarith only [htail]
  let Z : Tensor0SField (I := I₄) (M := M) ∞ 2 := 0
  let P := (nonempty_pullbackGerm Φ (scaleMetric R⁻¹ (inv_pos.mpr hr) g) Z
    (isCompact_singleton (x := y)) (singleton_subset_iff.mpr (mem_normalMovingChart C hr hy₀
      hstart))).some
  have hp : y ∈ P.region := P.covers (mem_singleton _)
  have heq := rotation_covector_scaled_norm C A ha U hU hr P hp hy₀ htail
  change normSq0S P.metric y 2 (metricNabla0S P.metric
    (metricDualOneForm P.metric (linearRotationSection A)) y) =
    normSq0S g (Φ y) 2 (metricNabla0S g (metricDualOneForm g U) (Φ y)) at heq
  rw [hmap] at heq
  rw [← heq]
  have hg := P.euclideanGram_agrees C hr hp
  obtain ⟨hell, hd⟩ := h.1 y hy
  apply norm_linear_dual_gradient_le P.metric A (linearRotationSection A) (fun _ => rfl)
    y hy hJ
  · rw [hg.self_of_nhds]
    exact (h.2 y (by simpa [S] using hy)).trans (le_max_right ..)
  · rwa [hg.fderiv_eq]
  · intro v
    rw [hg.self_of_nhds]
    exact hell v

end BryantBlueprint.NormalEndChart
