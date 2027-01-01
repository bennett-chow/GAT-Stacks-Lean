import Continuation.SignatureSecondCoefficient.SecondTrace
import Continuation.SignatureCurvatureTrace.PotentialTrace

/-! # The actual radial signature coefficient in terms of the Weyl blocks -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators Matrix.Norms.Frobenius
namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

private theorem trace_conj_square {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (S A : Module.End ℝ V) :
    LinearMap.trace ℝ V (S.comp (A.comp A)) =
      LinearMap.trace ℝ W ((e.conj S).comp ((e.conj A).comp (e.conj A))) := by
  rw [← LinearMap.trace_conj' _ e, LinearEquiv.conj_comp, LinearEquiv.conj_comp]

private theorem conj_neg {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (A : Module.End ℝ V) :
    e.conj (-A) = -e.conj A := by
  simp only [LinearEquiv.conj_apply, LinearMap.neg_comp, LinearMap.comp_neg]

private theorem star_trace_conj_square
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (A : Module.End ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).toLinearMap.comp (A.comp A)) =
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
      (S.comp ((m.symm.conj A).comp (m.symm.conj A))) := by
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
  let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
    o.dimension_eq.symm).toLinearMap
  have hS : (metricHodgeStarTwoFormEndomorphism g o x).toLinearMap = m.conj S := by
    apply LinearMap.ext
    intro a
    exact metricHodgeStarTwoFormEndomorphism_apply g o x a
  have hs : m.symm.conj (metricHodgeStarTwoFormEndomorphism g o x).toLinearMap = S :=
    (congrArg (fun T => m.symm.conj T) hS).trans (LinearEquiv.conj_symm_conj m S)
  change LinearMap.trace ℝ _ ((metricHodgeStarTwoFormEndomorphism g o x).toLinearMap.comp
    (A.comp A)) = _
  exact (trace_conj_square m.symm (metricHodgeStarTwoFormEndomorphism g o x).toLinearMap A).trans
    (congrArg (fun C => LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
      (C.comp ((m.symm.conj A).comp (m.symm.conj A)))) hs)

/-- The actual second radial transport coefficient has inserted trace `4/3`
times the difference of the Hilbert--Schmidt squared Weyl-block norms. This is
the coefficient identity, before any heat-kernel remainder argument. -/
theorem radialHeatSecondSection_hodgeStar_trace_eq_weyl_norm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) =
      (4 / 3 : ℝ) * (‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2) := by
  rw [radialHeatSecondSection_hodgeStar_trace_center g o p b hON hpos]
  have hΩ := sum_trace_hodgeStar_riemannOp_alternating_sq_eq_weyl_norm g o p b hON hpos
  have hK := trace_hodgeStar_negative_twoFormCurvaturePotential_sq g o p b hON hpos
  have hΩ' : (∑ r : Fin 4, ∑ s : Fin 4,
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
          ((riemannOp ((LeviCivita g).alternating 2) p (b r) (b s)).toLinearMap.comp
            (riemannOp ((LeviCivita g).alternating 2) p (b r) (b s)).toLinearMap))) =
      -8 * (‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2) := by
    simp_rw [star_trace_conj_square g o p]
    exact hΩ
  have hK' : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
        ((metricTwoFormCurvaturePotential g p).toLinearMap.comp
          (metricTwoFormCurvaturePotential g p).toLinearMap)) =
      4 * (‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2) := by
    rw [star_trace_conj_square g o p]
    simpa only [conj_neg, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using hK
  rw [hΩ', hK']
  ring

/-- The four-dimensional Gaussian normalization of the actual second transport
coefficient is the signature curvature density. No heat-kernel limit or
remainder is asserted by this coefficient identity. -/
theorem radialHeatSecondSection_hodgeStar_trace_gaussian_normalization
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) *
      (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (radialHeatSecondSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
        ![b (pairLeft i), b (pairRight i)]) =
      (1 / (12 * Real.pi ^ 2)) *
        (‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
          ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2) := by
  rw [radialHeatSecondSection_hodgeStar_trace_eq_weyl_norm g o p b hON hpos]
  field_simp [Real.pi_ne_zero]
  ring


end IndexTheory
