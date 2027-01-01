/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialYano
import RicciFlow.VolumeDichotomy.ScalarTailExhaustion
import DifferentialGeometry.Geometry.Operator.Divergence

/-! # Gaussian weak testing of the local Yano flux -/
noncomputable section
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth divergence H of a smooth axial field. -/
def axialDivergence (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => divergence (metricCov g) (fun z => n z) y,
    leviCivita_divergence_contMDiff g n⟩

/-- The orientation-independent vector field q−Hn underlying signed-ray. -/
def axialYanoFlux (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) : SmoothTangentField (I := I) (M := M) :=
  projectedEvolutionFieldDerivative g n n -
    smoothSmul (axialDivergence g n : M → ℝ) (axialDivergence g n).contMDiff n

omit [SigmaCompactSpace M] in
/-- Exact Gaussian weighted divergence of the axial Yano flux. -/
theorem axialYanoFlux_gaussianWeightedDivergence [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (T : ℝ) (x : M) :
    gaussianWeightedDivergence g f T (axialYanoFlux g n) x =
      ricciTensor g x (n x) (n x) +
      LinearMap.trace ℝ (TangentSpace I x)
        ((metricCov g (fun y => n y) x).toLinearMap *
          (metricCov g (fun y => n y) x).toLinearMap) -
      (axialDivergence g n x)^2 - T⁻¹ *
        (g.inner x (gradFun g f x) (projectedEvolutionFieldDerivative g n n x) -
          axialDivergence g n x * g.inner x (gradFun g f x) (n x)) := by
  let H := axialDivergence g n
  let q := projectedEvolutionFieldDerivative g n n
  let Z := smoothSmul (H : M → ℝ) H.contMDiff n
  have hd := divergence_sub (metricCov g) (x := x) q.mdifferentiableAt Z.mdifferentiableAt
  have hm := divergence_smul (metricCov g) inferInstance (x := x)
    (H.contMDiff.mdifferentiableAt (by simp)) n.mdifferentiableAt
  have hy := axial_yano_identity g n x
  change _ = divergence (metricCov g) (fun y => q y) x -
    mvfderiv I H x (n x) - _ at hy
  unfold gaussianWeightedDivergence
  change divergence (metricCov g) ((fun y => q y) - (fun y => Z y)) x -
    T⁻¹ * g.inner x (gradFun g f x) (q x - H x • n x) = _
  rw [hd]
  change divergence (metricCov g) (fun y => q y) x -
    divergence (metricCov g) ((H : M → ℝ) • (fun y => n y)) x - _ = _
  rw [hm]
  simp only [map_sub, map_smul, smul_eq_mul]
  change divergence (metricCov g) (fun y => q y) x -
      (H x * H x + mvfderiv I H x (n x)) -
      T⁻¹ * (g.inner x (gradFun g f x) (q x) -
        H x * g.inner x (gradFun g f x) (n x)) =
    ricciTensor g x (n x) (n x) +
      LinearMap.trace ℝ (TangentSpace I x)
        ((metricCov g (fun y => n y) x).toLinearMap *
          (metricCov g (fun y => n y) x).toLinearMap) -
      (H x)^2 - T⁻¹ * (g.inner x (gradFun g f x) (q x) -
        H x * g.inner x (gradFun g f x) (n x))
  nlinarith only [hy]

end RicciFlow.VolumeDichotomy
