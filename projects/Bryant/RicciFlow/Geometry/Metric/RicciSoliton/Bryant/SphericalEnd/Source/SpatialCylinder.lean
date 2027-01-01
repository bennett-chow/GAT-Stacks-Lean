/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.LocalPullbackNorm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialRatios
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.ScalarLaplacianRicciTerms
import DifferentialGeometry.Geometry.Operator.Scaling

/-! # Transfer of cylindrical curvature ratios to the actual rescaled manifolds

Smooth convergence on a single chart at the marked point suffices for the
scalar curvature, scalar Laplacian ratio, and Ricci ratio there. The chart
domain of the round product may have a different manifold model. Each sequence
member carries its own positive factor of metric rescaling.
-/

noncomputable section
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M]

theorem scalar_laplacian_scaleMetric (g : SmoothRiemannianMetric I₄ M) (p : M)
    {c : ℝ} (hc : 0 < c) :
    let G := scaleMetric c hc g
    ΔG G ⟨metricScalarAt G, metricScalar_smooth G⟩ p =
      c⁻¹ * c⁻¹ * ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ p := by
  dsimp only
  rw [← laplacian_levi_eq _ (metricScalar_smooth _) p,
    ← laplacian_levi_eq _ (metricScalar_smooth _) p]
  have hR : metricScalarAt (scaleMetric c hc g) = c⁻¹ • metricScalarAt g :=
    funext (metricScalarAt_scaleMetric c hc g)
  rw [hR,show LeviCivita (scaleMetric c hc g) = LeviCivita g from lcConn_scaleMetric c hc g]
  exact laplacian_scaleMetric_const_smul c hc _ g
    ((metricScalar_smooth g).mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g (metricScalar_smooth g).contMDiffAt).mdifferentiableAt (by simp))

/-- Both dimensionless curvature ratios are unchanged by constant scaling, even
at scalar zeros under Lean's real-division convention. -/
theorem curvature_ratios_scaleMetric (g : SmoothRiemannianMetric I₄ M) (p : M)
    {c : ℝ} (hc : 0 < c) :
    let G := scaleMetric c hc g
    ΔG G ⟨metricScalarAt G, metricScalar_smooth G⟩ p / metricScalarAt G p ^ 2 =
      ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ p / metricScalarAt g p ^ 2 ∧
      normSq0S G p 2 (metricRicciAt G p) / metricScalarAt G p ^ 2 =
        normSq0S g p 2 (metricRicciAt g p) / metricScalarAt g p ^ 2 := by
  dsimp only
  rw [scalar_laplacian_scaleMetric,metricRicciAt_scaleMetric,normSq0S_two_scale,
    metricScalarAt_scaleMetric]
  constructor <;> rw [mul_pow,← sq, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hc.ne'))]

/-- The physical curvature ratios at smoothly converging cylinder centers
are independent of the positive scale factors. -/
theorem tendsto_curvature_ratios_of_cylindrical_charts (g : SmoothRiemannianMetric I₄ M)
    {ι : Type*} {L : Filter ι} (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (F : ι → Cart → M) (hF : ∀ i, IsLocalDiffeomorph I₄ I₄ ∞ (F i))
    (u : Cart → RoundLink × ℝ) (hu : IsLocalDiffeomorph I₄ P ∞ u)
    {a : ℝ} (ha : 0 < a) {p : ι → Cart} {x : Cart}
    (hj : JetsConverge L p x
      (fun i => euclideanGram (localPullMetric (scaleMetric (c i) (hc i) g) (F i) (hF i)))
      (euclideanGram (localPullMetric (cylinderMetric (scaleMetric a ha roundLinkMetric)) u hu))) :
    Tendsto (fun i => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (F i (p i)) /
      metricScalarAt g (F i (p i)) ^ 2) L (𝓝 0) ∧
    Tendsto (fun i => normSq0S g (F i (p i)) 2 (metricRicciAt g (F i (p i))) /
      metricScalarAt g (F i (p i)) ^ 2) L (𝓝 (1/3 : ℝ)) := by
  let G := cylinderMetric (scaleMetric a ha roundLinkMetric)
  let H := localPullMetric G u hu
  let Gs i := scaleMetric (c i) (hc i) g
  let Hs i := localPullMetric (Gs i) (F i) (hF i)
  have hRH (y : Cart) : metricScalarAt H y = 6 / a :=
    (metricScalarAt_localPull G u hu y).trans (scalar_shrinking_cylinder ha (u y))
  have hRicH : normSq0S H x 2 (metricRicciAt H x) = normSq0S G (u x) 2 (metricRicciAt G (u x)) :=
    Geometry.Tensor.normSq0S_localPullMetric_cross G u hu x _ _ (fun v =>
      Geometry.Tensor.metricRicciAt_localPullMetric G u hu x v)
  have hHR : (⟨metricScalarAt H,metricScalar_smooth H⟩ : C^∞⟮I₄, Cart; ℝ⟯) =
      ContMDiffMap.const (6/a) := ContMDiffMap.ext hRH
  have hz : metricScalarAt H x ≠ 0 := (hRH x) ▸ (div_ne_zero (by norm_num) ha.ne')
  obtain ⟨hl,hr⟩ := tendsto_spatial_curvature_ratios hj hz
  change Tendsto (fun i => ΔG (Hs i) _ (p i) / metricScalarAt (Hs i) (p i) ^ 2) L
    (𝓝 (ΔG H _ x / metricScalarAt H x ^ 2)) at hl
  change Tendsto (fun i => normSq0S (Hs i) (p i) 2 (metricRicciAt (Hs i) (p i)) /
    metricScalarAt (Hs i) (p i) ^ 2) L (𝓝 (normSq0S H x 2 (metricRicciAt H x) /
      metricScalarAt H x ^ 2)) at hr
  rw [hHR,Δ_g_const,zero_div] at hl
  rw [hRicH,metricScalarAt_localPull,
    (curvature_ratios_shrinking_cylinder ha (u x).1 (u x).2).2] at hr
  constructor
  · apply hl.congr
    intro i
    have h := laplacian_scalar_eq_of_local_isometry (Hs i) (Gs i) (F i) (hF i)
      (localPullMetric_inner (Gs i) (F i) (hF i)) (p i)
    rw [laplacian_levi_eq _ (metricScalar_smooth _),
      laplacian_levi_eq _ (metricScalar_smooth _)] at h
    rw [h,metricScalarAt_localPull]
    exact (curvature_ratios_scaleMetric g _ (hc i)).1
  · apply hr.congr
    intro i
    have h := Geometry.Tensor.normSq0S_localPullMetric_cross (Gs i) (F i) (hF i) (p i)
      (metricRicciAt (Hs i) (p i)) _ (fun v =>
        Geometry.Tensor.metricRicciAt_localPullMetric (Gs i) (F i) (hF i) (p i) v)
    rw [h,metricScalarAt_localPull]
    exact (curvature_ratios_scaleMetric g _ (hc i)).2

/-- A sequence of genuine local pullback metrics converging smoothly to a round
cylinder chart gives the two physical ratios and the physical scalar limit when
the scaling factors tend to zero. -/
theorem tendsto_curvature_of_cylindrical_charts (g : SmoothRiemannianMetric I₄ M)
    {ι : Type*} {L : Filter ι} (c : ι → ℝ) (hc : ∀ i, 0 < c i) (hzero : Tendsto c L (𝓝 0))
    (F : ι → Cart → M) (hF : ∀ i, IsLocalDiffeomorph I₄ I₄ ∞ (F i))
    (u : Cart → RoundLink × ℝ) (hu : IsLocalDiffeomorph I₄ P ∞ u)
    {a : ℝ} (ha : 0 < a) {p : ι → Cart} {x : Cart}
    (hj : JetsConverge L p x
      (fun i => euclideanGram (localPullMetric (scaleMetric (c i) (hc i) g) (F i) (hF i)))
      (euclideanGram (localPullMetric (cylinderMetric (scaleMetric a ha roundLinkMetric)) u hu))) :
    Tendsto (fun i => metricScalarAt g (F i (p i))) L (𝓝 0) ∧
    Tendsto (fun i => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (F i (p i)) /
      metricScalarAt g (F i (p i)) ^ 2) L (𝓝 0) ∧
    Tendsto (fun i => normSq0S g (F i (p i)) 2 (metricRicciAt g (F i (p i))) /
      metricScalarAt g (F i (p i)) ^ 2) L (𝓝 (1/3 : ℝ)) := by
  refine ⟨?_, tendsto_curvature_ratios_of_cylindrical_charts g c hc F hF u hu ha hj⟩
  have h := hzero.mul (scalar_jetsConverge hj).value
  rw [zero_mul] at h
  apply h.congr
  intro i
  rw [metricScalarAt_localPull,metricScalarAt_scaleMetric]
  field_simp [(hc i).ne']

end BryantLaw
