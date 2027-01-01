import Continuation.SignatureCurvatureTrace.PotentialTrace
import Continuation.SignatureLeadingTrace.All

/-! # Inserted curvature-potential traces in the actual radial frame -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
open CurvatureCoordinates4
private theorem trace_twoForm_eq_sum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V)
    (A : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    LinearMap.trace ℝ _ A = ∑ i : Fin 6,
      A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
        ![b (pairLeft i), b (pairRight i)] := by
  let : FiniteDimensional ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) :=
    (elementaryCovectorBasis (k := 2) b).finiteDimensional_of_finite
  let ev (i : Fin 6) : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => a ![b (pairLeft i), b (pairRight i)]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heq : A = ∑ i : Fin 6, (ev i).smulRight
      (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) := by
    apply LinearMap.ext
    intro a
    have h := congrArg A (twoFormOfCoordinates_coordinates b a)
    simpa only [twoFormOfCoordinates, _root_.map_sum, _root_.map_smul,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk, ev,
      twoFormCoordinates] using h.symm
  have ht := congrArg (LinearMap.trace ℝ (V [⋀^Fin 2]→L[ℝ] ℝ)) heq
  simp only [_root_.map_sum, LinearMap.trace_smulRight] at ht
  exact ht


variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

private theorem trace_inserted_potential_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (-(metricTwoFormCurvaturePotential g x))).toLinearMap = 0 := by
  let S := metricHodgeStarTwoFormEndomorphism g o
  let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
  let s := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
    o.dimension_eq.symm).toLinearMap
  have hS : (S x).toLinearMap = m.conj s := by
    apply LinearMap.ext
    intro a
    exact metricHodgeStarTwoFormEndomorphism_apply g o x a
  have hS' : m.symm.conj (S x).toLinearMap = s :=
    (congrArg (fun T => m.symm.conj T) hS).trans (LinearEquiv.conj_symm_conj m s)
  change LinearMap.trace ℝ _ ((S x).toLinearMap.comp A) = 0
  rw [← LinearMap.trace_conj' _ m.symm, LinearEquiv.conj_comp, hS']
  exact MetricCurvature4.trace_hodgeStar_negative_twoFormCurvaturePotential g o x


/-- The actual positive geometric potential has zero intrinsic Hodge-inserted trace. -/
theorem trace_metricHodgeStar_twoFormCurvaturePotential
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (y : M) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o y).toLinearMap.comp
        (metricTwoFormCurvaturePotential g y).toLinearMap) = 0 := by
  have h := trace_inserted_potential_zero g o y
  change LinearMap.trace ℝ _ ((metricHodgeStarTwoFormEndomorphism g o y).toLinearMap.comp
    (-(metricTwoFormCurvaturePotential g y).toLinearMap)) = 0 at h
  let A := (metricHodgeStarTwoFormEndomorphism g o y).toLinearMap.comp
    (metricTwoFormCurvaturePotential g y).toLinearMap
  have hn : (metricHodgeStarTwoFormEndomorphism g o y).toLinearMap.comp
      (-(metricTwoFormCurvaturePotential g y).toLinearMap) = -A := by
    apply LinearMap.ext
    intro a
    exact (metricHodgeStarTwoFormEndomorphism g o y).map_neg _
  rw [hn] at h
  have ht : LinearMap.trace ℝ _ (-A) = -(LinearMap.trace ℝ _ A) :=
    (LinearMap.trace ℝ _).map_neg A
  rw [ht] at h
  exact neg_eq_zero.mp h

/-- The actual curvature potential has zero Hodge-star trace in every radial
wedge frame, throughout the domain of canonical radial parallel transport. -/
theorem metricHodgeStar_radialTwoForm_curvaturePotential_trace_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
      (metricTwoFormCurvaturePotential g y
        (radialTransportAlternatingSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y))
      ![radialTransportSection g p (b (pairLeft i)) y,
        radialTransportSection g p (b (pairRight i)) y] = 0 := by
  let T : TangentSpace 𝓘(ℝ, Euclidean4) p ≃L[ℝ] TangentSpace 𝓘(ℝ, Euclidean4) y :=
    (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
      ⟨radialTransportSection_injective g p y hy,
        radialTransportLinearMapAt_surjective g p y hy⟩).toContinuousLinearEquiv
  let Q := T.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := ℝ)
  let A := (metricHodgeStarTwoFormEndomorphism g o y).toLinearMap.comp
    (metricTwoFormCurvaturePotential g y).toLinearMap
  have ht := trace_twoForm_eq_sum b (Q.toLinearEquiv.symm.conj A)
  have hq (a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ) :
      Q a = radialTransportAlternatingSection g p a y := by
    simp only [radialTransportAlternatingSection, dite_eq_left hy]
    rfl
  have hv (a : TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
      (v : Fin 2 → TangentSpace 𝓘(ℝ, Euclidean4) p) :
      Q.symm a v = a (fun j => radialTransportSection g p (v j) y) := by
    rfl
  rw [LinearMap.trace_conj'] at ht
  rw [trace_metricHodgeStar_twoFormCurvaturePotential g o y] at ht
  convert ht.symm using 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = Q.symm (A (Q (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])))
    ![b (pairLeft i), b (pairRight i)]
  rw [hv, hq]
  congr 1
  funext j
  fin_cases j <;> rfl

end IndexTheory
