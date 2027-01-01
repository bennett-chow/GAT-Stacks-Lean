import Continuation.SignatureHodgeModeForcing.All

/-! The complete harmonic kernel satisfies the unshifted rough forcing identity. -/
noncomputable section

open Bundle MeasureTheory Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

open IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
example (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (hu : hodgeLaplacianTwoFormL2 g u = 0) :
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    let f := v - tensorL2TwoFormCurvaturePotential g v
    let V := fun C : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g C a hK ha Ω hΩ
    tensorResolventL2 g 0 2 f = v ∧
      V B f = V B v - V (curvaturePotentialTest g B) v := by
  simpa only [zero_add, one_smul] using hodgeMode_roughForcing_observation g B a hK ha Ω hΩ u 0
    (by simpa only [zero_smul] using hu)
