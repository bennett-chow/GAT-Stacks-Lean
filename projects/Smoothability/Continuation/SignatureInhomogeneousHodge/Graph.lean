import Continuation.SignatureHodgeLocalRegularity.Probe

/-! The full native Hodge graph as an inhomogeneous rough resolvent equation. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- The rough resolvent applied to u − W u + Δ_H u equals u on the entire Hodge domain. -/
theorem hodgeDomain_eq_tensorResolventL2 (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) :
    let v : (tensorL2AlternatingProjection g 2).range := u
    let s := hodgeLaplacianTwoFormL2 g u
    tensorResolventL2 g 0 2 ((v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v + s) =
      (v : TensorL2 0 2 g) := by
  let v : (tensorL2AlternatingProjection g 2).range := u
  let s := hodgeLaplacianTwoFormL2 g u
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖
  let q := s + (c + 1) • v
  have hR : twoFormCurvatureShiftedResolvent g q = v :=
    twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g u
  have h := (congrArg (TensorH1ComplToTensorL2 g 0 2)
    (twoFormCurvatureShiftedSolution_eq_tensorResolvent g q)).symm
  change tensorResolventL2 g 0 2 ((q : TensorL2 0 2 g) -
    tensorL2TwoFormCurvaturePotential g (twoFormCurvatureShiftedResolvent g q) -
    c • (twoFormCurvatureShiftedResolvent g q : TensorL2 0 2 g)) =
      twoFormCurvatureShiftedResolvent g q at h
  rw [hR] at h
  have hs : (q : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v -
      c • (v : TensorL2 0 2 g) =
      (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v + s := by
    change (s : TensorL2 0 2 g) + (c + 1) • (v : TensorL2 0 2 g) - _ - _ = _
    simp only [add_smul, one_smul]
    abel
  rwa [hs] at h

/-- Each native rough forcing observation on the full Hodge graph splits into the
observation of u by the corrected probe B − W(Alt B), plus that of Δ_H u by B. -/
theorem hodgeDomain_roughForcing_observation (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (B : Tensor0SField ∞ 2 (I := I) (M := M))
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) :
    let v : (tensorL2AlternatingProjection g 2).range := u
    let s := hodgeLaplacianTwoFormL2 g u
    let f := (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v + s
    let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    T B f = T (B - curvaturePotentialTest g B) v + T B s := by
  dsimp only
  rw [map_add]
  have h := tensorL2ChartObservation_smul_sub_curvature g B 1 a hK ha Ω hΩ
    (u : (tensorL2AlternatingProjection g 2).range)
  apply congrArg (· + tensorL2ChartObservation g B a hK ha Ω hΩ (hodgeLaplacianTwoFormL2 g u))
  simpa only [one_smul] using h

end IndexTheory.Analysis
