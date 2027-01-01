import Continuation.SignatureSecondCoefficient.All
import Continuation.DiracCurvatureSmooth.BundleTrace
import Continuation.DiracCurvatureSmooth.BundleComposition

/-! # The intrinsic signature curvature density in dimension four

The definition uses the actual two-form curvature potential and Hodge star.
Its local formula is the signed difference of the squared Weyl-block norms.
Neither a signature identity nor a heat-kernel asymptotic is assumed.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators Matrix.Norms.Frobenius
namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite
private local instance starHomTopology :
    TopologicalSpace (TotalSpace ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
private local instance starHomFiber :
    FiberBundle ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)

/-- The intrinsic four-dimensional signature curvature density, with the
Hilbert--Schmidt Weyl convention normalized by `1/(12π²)`. -/
def metricSignatureDensity4 (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
    ((metricHodgeStarTwoFormEndomorphism g o x).toLinearMap.comp
      ((metricTwoFormCurvaturePotential g x).toLinearMap.comp
        (metricTwoFormCurvaturePotential g x).toLinearMap)) / (48 * Real.pi ^ 2)

/-- Smoothness follows from smooth composition and the intrinsic fiber trace;
no choice of an orthonormal frame enters the definition. -/
theorem metricSignatureDensity4_contMDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (metricSignatureDensity4 g o) := by
  have hK := (metricTwoFormCurvaturePotential g).contMDiff
  have hS := (metricHodgeStarTwoFormEndomorphism g o).contMDiff
  intro x
  exact ((hS x).clm_bundle_comp ((hK x).clm_bundle_comp (hK x))).trace_bundle.div_const
    (48 * Real.pi ^ 2)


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

/-- In every positive orthonormal tangent basis, the intrinsic density has
the classical Weyl-block formula with Hilbert--Schmidt norms. -/
theorem metricSignatureDensity4_eq_weyl_norm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    metricSignatureDensity4 g o p = (1 / (12 * Real.pi ^ 2)) *
      (‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2) := by
  have hK := trace_hodgeStar_negative_twoFormCurvaturePotential_sq g o p b hON hpos
  have hK' : LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
        ((metricTwoFormCurvaturePotential g p).toLinearMap.comp
          (metricTwoFormCurvaturePotential g p).toLinearMap)) =
      4 * (‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2) := by
    rw [star_trace_conj_square g o p]
    simpa only [conj_neg, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using hK
  unfold metricSignatureDensity4
  rw [hK']
  ring

/-- Reversing the actual orientation reverses the intrinsic signature curvature density. -/
theorem metricSignatureDensity4_opposite
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    metricSignatureDensity4 g o.opposite x = -metricSignatureDensity4 g o x := by
  unfold metricSignatureDensity4
  rw [metricHodgeStarTwoFormEndomorphism_opposite]
  change LinearMap.trace ℝ _
    ((-(metricHodgeStarTwoFormEndomorphism g o x).toLinearMap).comp
      ((metricTwoFormCurvaturePotential g x).toLinearMap.comp
        (metricTwoFormCurvaturePotential g x).toLinearMap)) / (48 * Real.pi ^ 2) = _
  have ht := (LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)).map_neg
    ((metricHodgeStarTwoFormEndomorphism g o x).toLinearMap.comp
      ((metricTwoFormCurvaturePotential g x).toLinearMap.comp
        (metricTwoFormCurvaturePotential g x).toLinearMap))
  exact (congrArg (fun z : ℝ => z / (48 * Real.pi ^ 2)) ht).trans (neg_div _ _)


end IndexTheory
