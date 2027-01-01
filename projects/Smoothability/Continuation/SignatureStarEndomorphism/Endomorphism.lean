import Continuation.SignatureStarEndomorphism.Parallel

/-! The original smooth Hodge-star endomorphism and its actual covariant derivative. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.HomConnectionGen
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private def starLinearAt (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ]
      TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact (exteriorPower.musicalEquiv 2).toLinearEquiv.conj
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap

omit [T2Space M] in
private theorem starLinearAt_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) (x : M) :
    starLinearAt g o x (α x) = metricHodgeStarTwoForm g o α x := by
  exact (metricHodgeStarTwoForm_apply g o α x).symm

/-- The canonical metric star, bundled as a smooth section of the endomorphism
bundle of two-forms. -/
def metricHodgeStarTwoFormEndomorphism (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    ContMDiffSection I ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := by
  refine ⟨fun x => (starLinearAt g o x).toContinuousLinearMap, ?_⟩
  apply Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
  intro α
  change ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (starLinearAt g o x (α x)))
  simp_rw [starLinearAt_apply]
  exact (metricHodgeStarTwoForm g o α).contMDiff

/-- Fiberwise evaluation is the canonical metric/musical Hodge star, for every
alternating covector in the fiber. -/
theorem metricHodgeStarTwoFormEndomorphism_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (x : M) (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : NormedAddCommGroup (TangentSpace I x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    metricHodgeStarTwoFormEndomorphism g o x a = exteriorPower.musicalEquiv 2
      (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
        (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv 2).symm a)) := rfl

/-- Applying the smooth endomorphism agrees with the canonical star on smooth forms. -/
@[simp] theorem metricHodgeStarTwoFormEndomorphism_apply_section
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    metricHodgeStarTwoFormEndomorphism g o x (α x) = metricHodgeStarTwoForm g o α x :=
  starLinearAt_apply g o α x

/-- The smooth endomorphism itself is parallel for the induced Levi–Civita connection. -/
theorem metricHodgeStarTwoFormEndomorphism_covariantDerivative
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    let D := (LeviCivita g).alternating 2
    homBundleCovariantDerivativeGen I M (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      D D (metricHodgeStarTwoFormEndomorphism g o) = 0 := by
  let D := (LeviCivita g).alternating 2
  funext x
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨α, hα⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x a
  rw [← hα, homBundleCovariantDerivativeGen_apply]
  simp only [metricHodgeStarTwoFormEndomorphism_apply_section]
  have h := metricHodgeStarTwoForm_covariantDerivative g o α x X
  change D (fun y => metricHodgeStarTwoForm g o α y) x X -
    starLinearAt g o x (D α x X) = 0
  exact sub_eq_zero.mpr h

end IndexTheory
