import Continuation.SignatureHodgeModeForcing.Forcing

/-! A single smooth ordered probe of the original completed Hodge mode for its rough forcing. -/
noncomputable section
open Bundle Filter MeasureTheory Set TopologicalSpace DifferentialGeometry TauCeti
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A linear combination in the probe variable agrees with the same combination of genuine
chart observations as L² classes, for arbitrary completed input. -/
theorem tensorL2ChartObservation_smul_sub_test (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B C : Tensor0SField ∞ k (I := I) (M := M)) (c : ℝ) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (u : TensorL2 0 k g) :
    let T := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    T (c • B - C) u = c • T B u - T C u := by
  let T := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
  change T (c • B - C) u = c • T B u - T C u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (T _).continuous (((T B).continuous.const_smul c).sub (T C).continuous)
  | ih S =>
    let v : TensorL2 0 k g := S
    apply Lp.ext
    filter_upwards [tensorL2ChartObservation_coe g (c • B - C) a hK ha Ω hΩ S,
      tensorL2ChartObservation_coe g B a hK ha Ω hΩ S,
      tensorL2ChartObservation_coe g C a hK ha Ω hΩ S,
      Lp.coeFn_sub (c • T B v) (T C v), Lp.coeFn_smul c (T B v)] with y hA hB hC hs hm
    change T (c • B - C) v y = (c • T B v - T C v) y
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hA, hB, hC]
    let x := (extChartAt I a).symm y
    let L := (tensor0SMetricData g x k).flat (MixedSection.toMultilinearSection ∞ S.toSection x)
    change L (c • B x - C x) = c • L (B x) - L (C x)
    rw [map_sub, map_smul]

/-- The ambient rough forcing (c u−Wu) of an alternating input has the same observed value
as the input tested by the smooth ordered field c B−W(Alt B). -/
theorem tensorL2ChartObservation_smul_sub_curvature (g : SmoothRiemannianMetric I M)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (c : ℝ) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (u : (tensorL2AlternatingProjection g 2).range) :
    tensorL2ChartObservation g B a hK ha Ω hΩ
      (c • (u : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u) =
      tensorL2ChartObservation g (c • B - curvaturePotentialTest g B) a hK ha Ω hΩ u := by
  rw [map_sub, map_smul, tensorL2ChartObservation_curvaturePotential]
  exact (tensorL2ChartObservation_smul_sub_test g B (curvaturePotentialTest g B) c
    a hK ha Ω hΩ u).symm

end IndexTheory.Analysis
