import Continuation.SignatureFirstCoefficient.FirstSmooth
import Continuation.SignatureFirstCoefficient.IntegralNaturality
import Continuation.SignatureCurvatureTrace.All

/-! # The actual first heat-coefficient trace as a scalar radial integral -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

private def star_evalCLM
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (u v : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun α => metricHodgeStarTwoFormEndomorphism g o p α ![u, v]
     map_add' := by intro α β; simp only [_root_.map_add, ContinuousAlternatingMap.add_apply]
     map_smul' := by
       intro r α
       simp only [_root_.map_smul, ContinuousAlternatingMap.smul_apply]
       rfl } :
     (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem star_radial_eval
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (α : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (u v : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    metricHodgeStarTwoFormEndomorphism g o y (radialTransportAlternatingSection g p α y)
      ![radialTransportSection g p u y, radialTransportSection g p v y] =
      star_evalCLM g o p u v α := by
  have hs := metricHodgeStarTwoFormEndomorphism_radialTransport g o p y hy α
  have hh : metricHodgeStarTwoFormEndomorphism g o y (radialTransportAlternatingSection g p α y) =
      radialTransportAlternatingSection g p (metricHodgeStarTwoFormEndomorphism g o p α) y := by
    simpa only [radialTransportAlternatingSection, dite_eq_left hy] using hs
  rw [hh]
  change radialTransportAlternatingSection g p (metricHodgeStarTwoFormEndomorphism g o p α) y
    ![radialTransportSection g p u y, radialTransportSection g p v y] =
    metricHodgeStarTwoFormEndomorphism g o p α ![u, v]
  have he := radialTransportAlternatingSection_apply_radial g p y
    (metricHodgeStarTwoFormEndomorphism g o p α) hy ![u, v]
  convert he using 1
  congr 1
  funext j
  fin_cases j <;> rfl

private def leadingSourceCoordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (p : M)
    (a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ) (v : Euclidean4) :
    TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ :=
  Real.sqrt (normalJacobian g p v) •
    (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatLeadingSection g p a) (expMap g p v) -
      metricTwoFormCurvaturePotential g (expMap g p v)
        (radialHeatLeadingSection g p a (expMap g p v))).compContinuousLinearMap
          (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap

private theorem first_eval_at_exp
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (u w : TangentSpace 𝓘(ℝ, Euclidean4) p) (v : Euclidean4)
    (hv : ‖v‖ < expMapC2Radius g p)
    (hy : expMap g p v ∈ radialTransportSectionDomain g p) :
    metricHodgeStarTwoFormEndomorphism g o (expMap g p v)
      (radialHeatFirstSection g p a (expMap g p v))
      ![radialTransportSection g p u (expMap g p v),
        radialTransportSection g p w (expMap g p v)] =
      (Real.sqrt (normalJacobian g p v))⁻¹ *
        star_evalCLM g o p u w (radialIntegral 0 (leadingSourceCoordinates g p a) v) := by
  have hcoord : normalChartAt g p (expMap g p v) = v := by
    have h := normalChartAt_expMap_smul g p v 1
      (ball_subset_normalChartAt_target g p (by simpa only [one_smul] using hv))
    simpa only [one_smul] using h
  have hfirst : radialHeatFirstSection g p a (expMap g p v) =
      (Real.sqrt (normalJacobian g p v))⁻¹ •
        radialTransportAlternatingSection g p
          (radialIntegral 0 (leadingSourceCoordinates g p a) v) (expMap g p v) := by
    change (Real.sqrt (normalJacobian g p (normalChartAt g p (expMap g p v))))⁻¹ •
      radialTransportAlternatingSection g p
        (radialIntegral 0 (leadingSourceCoordinates g p a) (normalChartAt g p (expMap g p v)))
          (expMap g p v) = _
    rw [hcoord]
  rw [hfirst, _root_.map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    star_radial_eval g o p (expMap g p v) hy]

private theorem first_trace_source_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    (fun v : Euclidean4 => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o (expMap g p v)
        (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) (expMap g p v))
        ![radialTransportSection g p (b (pairLeft i)) (expMap g p v),
          radialTransportSection g p (b (pairRight i)) (expMap g p v)]) =ᶠ[𝓝 0]
      (fun v : Euclidean4 => (Real.sqrt (normalJacobian g p v))⁻¹ *
        radialIntegral 0 (fun w : Euclidean4 => ∑ i : Fin 6,
          star_evalCLM g o p (b (pairLeft i)) (b (pairRight i))
            (leadingSourceCoordinates g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) w)) v) := by
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let F (i : Fin 6) := leadingSourceCoordinates g p (a i)
  let L (i : Fin 6) := star_evalCLM g o p (b (pairLeft i)) (b (pairRight i))
  obtain ⟨r, hr, hle, hF⟩ := radialHeatLeadingSection_weighted_source_contDiffOn g p
  have hcF (i : Fin 6) : ContinuousOn (F i) (Metric.ball (0 : Euclidean4) r) := by
    convert (hF (a i)).continuousOn using 1
    rfl
  have hstar := (convex_ball (0 : Euclidean4) r).starConvex (Metric.mem_ball_self hr)
  have he0 := expMap_contMDiffAt_infty_of_norm_lt_radius g p
    (show ‖(0 : Euclidean4)‖ < expMapC2Radius g p by simpa using expMapC2Radius_pos g p)
  have heD : ∀ᶠ v : Euclidean4 in 𝓝 0, expMap g p v ∈ radialTransportSectionDomain g p :=
    he0.continuousAt.preimage_mem_nhds ((radialTransportSectionDomain_isOpen g p).mem_nhds (by
      change expMap g p (0 : TangentSpace 𝓘(ℝ, Euclidean4) p) ∈ radialTransportSectionDomain g p
      rw [expMap_zero]
      exact mem_radialTransportSectionDomain_self g p))
  filter_upwards [heD, Metric.ball_mem_nhds (0 : Euclidean4) hr] with v hvD hv
  have hv' : ‖v‖ < expMapC2Radius g p :=
    lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hv) hle
  simp_rw [first_eval_at_exp g o p _ _ _ v hv' hvD]
  rw [← Finset.mul_sum]
  congr 1
  change (∑ i : Fin 6, L i (radialIntegral 0 (F i) v)) =
    radialIntegral 0 (fun w => ∑ i : Fin 6, L i (F i w)) v
  rw [radialIntegral_sum 0 (f := fun i w => L i (F i w)) hstar
    (fun i => (L i).continuous.comp_continuousOn (hcF i)) hv]
  exact Finset.sum_congr rfl (fun i _ => map_radialIntegral (L i) 0 hstar (hcF i) hv)

/-- The first actual radial heat coefficient has zero inserted trace at
its center, in every positive orthonormal tangent frame. -/
theorem radialHeatFirstSection_hodgeStar_trace_center
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatFirstSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)] = 0 := by
  have hc (w : TangentSpace 𝓘(ℝ, Euclidean4) p) : radialTransportSection g p w p = w :=
    radialTransportSection_center g p w
  have hS := metricHodgeStar_radialTwoForm_trace_eq_zero g o p p
    (mem_radialTransportSectionDomain_self g p) b hON hpos
  have hK := metricHodgeStar_radialTwoForm_curvaturePotential_trace_eq_zero g o p p
    (mem_radialTransportSectionDomain_self g p) b
  simp only [radialTransportAlternatingSection_center, hc] at hS hK
  simp only [radialHeatFirstSection_center, _root_.map_sub, _root_.map_smul,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hS, hK, mul_zero, sub_zero]

/-- The star-inserted first radial coefficient is exactly the scalar radial
integral of the inserted connection Laplacian trace, with its Jacobian factor.
The equality holds as a germ for the actual exponential coordinates. -/
theorem radialHeatFirstSection_hodgeStar_trace_radialIntegral
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (fun v : Euclidean4 => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o (expMap g p v)
        (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) (expMap g p v))
        ![radialTransportSection g p (b (pairLeft i)) (expMap g p v),
          radialTransportSection g p (b (pairRight i)) (expMap g p v)]) =ᶠ[𝓝 0]
      (fun v : Euclidean4 => (Real.sqrt (normalJacobian g p v))⁻¹ *
        radialIntegral 0 (fun w : Euclidean4 => ∑ i : Fin 6,
          metricHodgeStarTwoFormEndomorphism g o (expMap g p w)
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialTransportAlternatingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) (expMap g p w))
            ![radialTransportSection g p (b (pairLeft i)) (expMap g p w),
              radialTransportSection g p (b (pairRight i)) (expMap g p w)]) v) := by
  have hfirst := first_trace_source_integral g o p b
  have hsource := radialIntegral_eventuallyEq 0
    (radialHeatLeadingSection_weighted_source_hodgeStar_trace g o p b hON hpos)
  filter_upwards [hfirst, hsource] with v hv hs
  exact hv.trans (congrArg (fun q : ℝ => (Real.sqrt (normalJacobian g p v))⁻¹ * q) hs)

end IndexTheory
