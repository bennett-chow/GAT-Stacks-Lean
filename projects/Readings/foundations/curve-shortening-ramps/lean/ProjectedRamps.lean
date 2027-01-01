import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.RampAngleWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProjectedAreaVariation

/-!
# Projecting thin ramps on a fixed interval

Run `lake lean ProjectedRamps.lean` in DifferentialGeometry at
bafefb7ce5ce7e40417641d67e6e95727b7bba1f (Lean 4.35.0-rc3).
The circle coordinate has period one and metric λ² dy².
-/

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.PDE.RicciFlow
open Extinction Extinction.CurveShortening Extinction.Families
open DifferentialGeometry.Geometry.Curvature

namespace RicciFlowStacks.ProjectedRamps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

#check productCurve_integral_angle_of_smoothOn
#check rfs_ramp_small_angle
#check ProductCurve.projection_velocity_sub_curvature

-- BEGIN READER vertical_angle_on_slice
theorem vertical_angle_on_slice (g : SmoothRiemannianMetric I M) (c : ProductCurve M)
    {lambda t ell K : ℝ} (hlambda : 0 < lambda) (hell : 0 < ell) (hK : 0 < K)
    (hdeg : c.degree = 1) (hsmooth : c.SmoothOn (I := I) {t})
    (hramp : c.IsRampOn (fun _ => g) lambda {t})
    (hlen : ell ≤ c.length (fun _ => g) lambda t)
    (hcurv : ∀ x, c.curvature (fun _ => g) lambda x t ≤ K) :
    c.integral (fun _ => g) lambda (c.angle (fun _ => g) lambda) t = lambda ∧
      ∀ x, c.angle (fun _ => g) lambda x t ≤ 2 * lambda / ell + 2 * Real.sqrt (K * lambda) := by
  constructor
  · simpa [hdeg] using productCurve_integral_angle_of_smoothOn c (fun _ => g) lambda
      hlambda hsmooth (Set.mem_singleton t)
  · exact rfs_ramp_small_angle g c lambda t ell K hlambda hell hK hdeg hsmooth hramp hlen hcurv
-- END READER vertical_angle_on_slice

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [I.Boundaryless] {D : RealTimeInterval} {a b : ℝ}

-- BEGIN READER thin_projections
theorem thin_projections
    (B : RicciBackground (I := I) (M := M) D a b) (hab : a < b)
    {K ell eta : ℝ} (hK : 0 < K) (hell : 0 < ell)
    (heta : 0 < eta) (hhalf : eta ≤ 1 / 2) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ lambda, 0 < lambda → lambda ≤ cutoff →
      ∀ c : ProductCurve M,
        c.IsSolutionOn B.family.metric lambda (Icc a b) →
        c.IsRampOn B.family.metric lambda (Icc a b) → c.degree = 1 →
        (∀ t ∈ Icc a b, ell ≤ c.length B.family.metric lambda t) →
        (∀ t ∈ Icc a b, ∀ x, c.curvature B.family.metric lambda x t ≤ K) →
        c.projection.ImmersedOn (I := I) (Icc a b) ∧ ∀ x t, t ∈ Icc a b →
          c.speed B.family.metric lambda x t / 2 ≤ c.projection.speed B.family.metric x t ∧
          Real.sqrt (c.projection.normSq B.family.metric
            (c.projection.normalVelocityError B.family.metric (Icc a b)) x t) ≤ 2 * K * eta ^ 2 := by
  obtain ⟨cutoff, hpos, _, hsmall⟩ :=
    exists_lambda_ramp_angle_window B K ell eta hK hell heta
  refine ⟨cutoff, hpos, ?_⟩
  intro lambda hlam hcut c hsol hramp hdeg hlen hcurv
  have hang := hsmall lambda hlam hcut c hsol hramp hdeg hlen hcurv
  have hsq (x t : ℝ) (ht : t ∈ Icc a b) : c.angle B.family.metric lambda x t ^ 2 ≤ eta ^ 2 :=
    pow_le_pow_left₀ (hramp.2 x t ht).le (hang t ht x) 2
  have hetaSq : eta ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ heta.le hhalf 2
  have hi := c.projection_immersedOn_of_angle_sq_lt_one B.family.metric hlam hramp.1
    (fun x t ht => lt_of_le_of_lt ((hsq x t ht).trans hetaSq) (by norm_num))
  refine ⟨hi, ?_⟩
  intro x t ht
  have hfrac := c.horizontalSpeedFraction_sq B.family.metric lambda x t
  have hfracPos := c.horizontalSpeedFraction_pos B.family.metric lambda hlam hi x t ht
  have hhalfSq : (1 / 2 : ℝ) ≤ c.horizontalSpeedFraction B.family.metric lambda x t ^ 2 := by
    linarith [hsq x t ht, hetaSq]
  have hhalfFrac : (1 / 2 : ℝ) ≤ c.horizontalSpeedFraction B.family.metric lambda x t := by
    nlinarith
  constructor
  · rw [c.projection_speed_eq B.family.metric lambda hlam hi x t ht, div_eq_inv_mul]
    simpa only [one_div] using
      mul_le_mul_of_nonneg_right hhalfFrac (c.speed_nonneg B.family.metric lambda x t)
  · have hproj := c.horizontalSpeedFraction_sq_mul_projection_curvature_le B.family.metric
        lambda hlam hsol hi x t ht
    have hnn : 0 ≤ c.projection.curvature B.family.metric x t := Real.sqrt_nonneg _
    have hbound : c.projection.curvature B.family.metric x t ≤ 2 * K := by
      nlinarith [mul_le_mul_of_nonneg_right hhalfSq hnn, hcurv t ht x]
    rw [projected_normalVelocityError_norm B lambda hlam hab subset_rfl c hsol hi x t ht]
    calc
      _ ≤ eta ^ 2 * (2 * K) := mul_le_mul (hsq x t ht) hbound hnn (sq_nonneg _)
      _ = _ := mul_comm _ _
-- END READER thin_projections

end RicciFlowStacks.ProjectedRamps
