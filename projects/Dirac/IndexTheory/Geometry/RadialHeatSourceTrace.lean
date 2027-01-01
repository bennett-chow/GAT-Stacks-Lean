import IndexTheory.Geometry.RadialHeatSourceCoordinates
import IndexTheory.Geometry.RadialHeatLeadingTrace
import IndexTheory.Geometry.RadialTwoFormPotentialTrace

/-! # The inserted trace of the actual first radial transport source -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite
private theorem star_radial_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → TangentSpace 𝓘(ℝ, Euclidean4) p) :
    metricHodgeStarTwoFormEndomorphism g o y a
        (fun i => radialTransportSection g p (v i) y) =
      metricHodgeStarTwoFormEndomorphism g o p
        (a.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) v := by
  let T := (radialTransportLinearMapAt g p y).toContinuousLinearMap
  let A := a.compContinuousLinearMap T
  have hInv (u : TangentSpace 𝓘(ℝ, Euclidean4) y) : T (radialTransportInverseAt g p y hy u) = u := by
    obtain ⟨w, rfl⟩ := radialTransportLinearMapAt_surjective g p y hy u
    change radialTransportLinearMapAt g p y
      (radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y w)) = _
    rw [radialTransportInverseAt_left_inverse]
  have hA : A.compContinuousLinearMap (radialTransportInverseAt g p y hy) = a := by
    ext w
    change a (fun i => T (radialTransportInverseAt g p y hy (w i))) = a w
    simp only [hInv]
  have h := metricHodgeStarTwoFormEndomorphism_radialTransport g o p y hy A
  rw [hA] at h
  have hv (i : Fin 2) : radialTransportInverseAt g p y hy
      (radialTransportSection g p (v i) y) = v i :=
    radialTransportInverseAt_left_inverse g p y hy (v i)
  have he := congrArg (fun α : TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ =>
    α (fun i => radialTransportSection g p (v i) y)) h
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hv] using he


/-- The Hodge-star trace of the actual weighted first transport source reduces
to the radial connection Laplacian trace as a germ at the center. Scalar
normal-Jacobian and curvature-potential terms cancel before differentiation. -/
theorem radialHeatLeadingSection_weighted_source_hodgeStar_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (fun v : Euclidean4 => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o p
        (Real.sqrt (normalJacobian g p v) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatLeadingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) (expMap g p v) -
            metricTwoFormCurvaturePotential g (expMap g p v)
              (radialHeatLeadingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) (expMap g p v))).compContinuousLinearMap
                  (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap)
        ![b (pairLeft i), b (pairRight i)]) =ᶠ[𝓝 0]
      (fun v : Euclidean4 => ∑ i : Fin 6,
        metricHodgeStarTwoFormEndomorphism g o (expMap g p v)
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialTransportAlternatingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) (expMap g p v))
          ![radialTransportSection g p (b (pairLeft i)) (expMap g p v),
            radialTransportSection g p (b (pairRight i)) (expMap g p v)]) := by
  obtain ⟨U, hU, hpU, hUD, hlead⟩ := radialHeatLeadingSection_hodgeStar_laplacian_trace g o p b hON hpos
  have he0 := expMap_contMDiffAt_infty_of_norm_lt_radius g p
    (show ‖(0 : Euclidean4)‖ < expMapC2Radius g p by simpa using expMapC2Radius_pos g p)
  have heU : ∀ᶠ v : Euclidean4 in 𝓝 0, expMap g p v ∈ U :=
    he0.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
      change expMap g p (0 : TangentSpace 𝓘(ℝ, Euclidean4) p) ∈ U
      rw [expMap_zero]
      exact hpU))
  have hball : Metric.ball (0 : Euclidean4) (expMapC2Radius g p) ∈ 𝓝 0 :=
    Metric.ball_mem_nhds _ (expMapC2Radius_pos g p)
  filter_upwards [heU, hball] with v hvU hv
  have hv' : ‖v‖ < expMapC2Radius g p := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  let y := expMap g p v
  have hyD : y ∈ radialTransportSectionDomain g p := hUD hvU
  have hcoord : normalChartAt g p y = v := by
    have h := normalChartAt_expMap_smul g p v 1
      (ball_subset_normalChartAt_target g p (by simpa only [one_smul] using hv'))
    simpa only [one_smul] using h
  let S := metricHodgeStarTwoFormEndomorphism g o
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let z (i : Fin 6) := ![radialTransportSection g p (b (pairLeft i)) y,
    radialTransportSection g p (b (pairRight i)) y]
  let J := Real.sqrt (normalJacobian g p v)
  have hJ : J ≠ 0 := (Real.sqrt_pos.2
    (normalJacobian_pos g p (mem_expMapDiffeo_source_of_norm_lt_radius g p hv'))).ne'
  have hpull (i : Fin 6) (A : TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) :
      S p (A.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap)
        ![b (pairLeft i), b (pairRight i)] = S y A (z i) := by
    have h := star_radial_pullback g o p y hyD A ![b (pairLeft i), b (pairRight i)]
    convert h.symm using 1
    congr 1
    funext j
    fin_cases j <;> rfl
  have hK : ∑ i : Fin 6, S y (metricTwoFormCurvaturePotential g y
      (radialHeatLeadingSection g p (a i) y)) (z i) = 0 := by
    have hk := metricHodgeStar_radialTwoForm_curvaturePotential_trace_eq_zero g o p y hyD b
    change (∑ i : Fin 6, S y (metricTwoFormCurvaturePotential g y
      ((Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
        radialTransportAlternatingSection g p (a i) y)) (z i)) = 0
    simp only [_root_.map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ *
      (∑ i : Fin 6, S y (metricTwoFormCurvaturePotential g y
        (radialTransportAlternatingSection g p (a i) y)) (z i)) = 0
    rw [hk, mul_zero]
  change (∑ i : Fin 6, S p (J •
    (rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p (a i)) y -
      metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p (a i) y)).compContinuousLinearMap
        (radialTransportLinearMapAt g p y).toContinuousLinearMap) ![b (pairLeft i), b (pairRight i)]) = _
  simp only [_root_.map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp_rw [hpull]
  simp only [_root_.map_sub, ContinuousAlternatingMap.sub_apply, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hK, sub_zero]
  rw [hlead y hvU, hcoord]
  change J * (J⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

end IndexTheory
