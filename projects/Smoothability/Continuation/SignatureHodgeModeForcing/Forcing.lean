import Continuation.SignatureHodgeModeForcing.Fiber
import Continuation.SignatureHodgeRoughDomain.Domain
import Continuation.SignatureL2Observation.Value

/-! The rough forcing for completed Hodge modes, evaluated on the original chart probes. -/
noncomputable section

open Bundle MeasureTheory Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- Apply the actual smooth two-form curvature field to the normalized alternating part
of an ordered test tensor and view the result in the same ordered tensor bundle. -/
def curvaturePotentialTest (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) : Tensor0SField ∞ 2 (I := I) (M := M) :=
  AlternatingSection.toMultilinearSection
    (smoothTwoFormCurvaturePotential g (MultilinearSection.alternatization B))

variable [CompactSpace M]

/-- On the genuine alternating L² subspace, applying curvature to the input of a chart
observation is exactly applying the smooth geometric curvature to its fixed test field. -/
theorem tensorL2ChartObservation_curvaturePotential (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (v : (tensorL2AlternatingProjection g 2).range) :
    tensorL2ChartObservation g B a hK ha Ω hΩ (tensorL2TwoFormCurvaturePotential g v) =
      tensorL2ChartObservation g (curvaturePotentialTest g B) a hK ha Ω hΩ v := by
  let V := fun C : Tensor0SField ∞ 2 (I := I) (M := M) =>
    tensorL2ChartObservation g C a hK ha Ω hΩ
  let χ := extChartAt I a
  let μ := (Module.finBasis ℝ E).addHaar.restrict Ω
  have hsmooth (C : Tensor0SField ∞ 2 (I := I) (M := M)) (β : DifferentialForm I M 2) :
      V C (smoothFormToTensor g β : TensorL2 0 2 g) =ᵐ[μ] fun y =>
        inner0S g (χ.symm y) 2 (β (χ.symm y)).toContinuousMultilinearMap (C (χ.symm y)) := by
    have he : MixedSection.toMultilinearSection ∞ (smoothFormToTensor g β).toSection =
        AlternatingSection.toMultilinearSection β :=
      MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
    filter_upwards [tensorL2ChartObservation_coe g C a hK ha Ω hΩ (smoothFormToTensor g β)]
      with y hy
    apply hy.trans
    change inner0S g (χ.symm y) 2
      (MixedSection.toMultilinearSection ∞ (smoothFormToTensor g β).toSection (χ.symm y)) _ = _
    rw [he]
    rfl
  refine (smoothFormToAlternatingL2_denseRange g 2).induction_on
    (p := fun z => V B (tensorL2TwoFormCurvaturePotential g z) = V (curvaturePotentialTest g B) z)
    v ?_ ?_
  · exact isClosed_eq ((V B).continuous.comp
      ((tensorL2TwoFormCurvaturePotential g).continuous.comp continuous_subtype_val))
      ((V (curvaturePotentialTest g B)).continuous.comp continuous_subtype_val)
  · intro α
    rw [smoothFormToAlternatingL2_coe, tensorL2TwoFormCurvaturePotential_smoothFormToTensor]
    apply Lp.ext
    filter_upwards [hsmooth B (smoothTwoFormCurvaturePotential g α),
      hsmooth (curvaturePotentialTest g B) α] with y hy hz
    refine hy.trans (Eq.trans ?_ hz.symm)
    let x := χ.symm y
    let W := metricTwoFormCurvaturePotential g x
    let b := ContinuousMultilinearMap.normalizedAlternatizationCLM (B x)
    change inner0S g x 2 (W (α x)).toContinuousMultilinearMap (B x) =
      inner0S g x 2 (α x).toContinuousMultilinearMap (W b).toContinuousMultilinearMap
    exact (inner0S_alternating_normalizedAlternatization g x (W (α x)) (B x)).symm.trans
      (metricTwoFormCurvaturePotential_isSymmetric g x (α x) b)

/-- A Hodge mode of any eigenvalue, including zero, is the rough resolvent applied to
(λ+1)u−Wu on the native tensor L² completion. -/
theorem hodgeMode_eq_tensorResolventL2 (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (rate : ℝ)
    (hu : hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range)) :
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    tensorResolventL2 g 0 2 ((rate + 1) • v - tensorL2TwoFormCurvaturePotential g v) = v := by
  let v : (tensorL2AlternatingProjection g 2).range := u
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖
  let f := rate • v + (c + 1) • v
  have hR : twoFormCurvatureShiftedResolvent g f = v := by
    simpa only [hu] using twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g u
  have h := (congrArg (TensorH1ComplToTensorL2 g 0 2)
    (twoFormCurvatureShiftedSolution_eq_tensorResolvent g f)).symm
  change tensorResolventL2 g 0 2 ((f : TensorL2 0 2 g) -
    tensorL2TwoFormCurvaturePotential g (twoFormCurvatureShiftedResolvent g f) -
    c • (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g)) =
      twoFormCurvatureShiftedResolvent g f at h
  rw [hR] at h
  have hsource : (f : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v -
      c • (v : TensorL2 0 2 g) =
        (rate + 1) • (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v := by
    change rate • (v : TensorL2 0 2 g) + (c + 1) • (v : TensorL2 0 2 g) - _ - _ = _
    simp only [add_smul, one_smul]
    abel
  rwa [hsource] at h

/-- Each smooth ordered probe of the actual modal rough forcing is the difference of two
observations of the same, possibly nonsmooth, mode. The tests are fixed independently of u. -/
theorem hodgeMode_roughForcing_observation (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (rate : ℝ)
    (hu : hodgeLaplacianTwoFormL2 g u = rate • (u : (tensorL2AlternatingProjection g 2).range)) :
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    let f := (rate + 1) • v - tensorL2TwoFormCurvaturePotential g v
    let V := fun C : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g C a hK ha Ω hΩ
    tensorResolventL2 g 0 2 f = v ∧
      V B f = (rate + 1) • V B v - V (curvaturePotentialTest g B) v := by
  refine ⟨hodgeMode_eq_tensorResolventL2 g u rate hu, ?_⟩
  dsimp only
  rw [map_sub, map_smul, tensorL2ChartObservation_curvaturePotential g B a hK ha Ω hΩ
    (u : (tensorL2AlternatingProjection g 2).range)]

end IndexTheory.Analysis
