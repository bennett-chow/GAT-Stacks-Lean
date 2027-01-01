/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationResidual

/-! # Quantitative physical D0 and axial terms in the mixed signed-ray residual -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The actual quotient-defect pairing is controlled by its true metric norm. -/
theorem axial_mixed_defect_pairing_abs_le (g : SmoothRiemannianMetric I M)
    (w b : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x) :
    |g.inner x (axialMixedDefectGradient g w b x) V| ≤
      Real.sqrt (g.inner x (axialMixedDefectGradient g w b x)
        (axialMixedDefectGradient g w b x))*Real.sqrt (g.inner x V V) :=
  SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x _ V

/-- The two physical D0 terms combine before estimating, so the same
acceleration and axial divergence control them without differentiating b twice. -/
theorem axial_mixed_defect_axial_abs_le (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (k : ℝ) (x : M) (hu : g.inner x (n x) (n x) = 1) :
    let D := axialMixedDefectGradient g w b x
    let q := projectedEvolutionFieldDerivative g n n x
    |-(k/w x)*g.inner x D q+(k/w x)*g.inner x D (n x)*axialDivergence g n x| ≤
      |k/w x| *Real.sqrt (g.inner x D D)*
        (Real.sqrt (g.inner x q q)+|axialDivergence g n x|) := by
  intro D q
  have hq := axial_mixed_defect_pairing_abs_le g w b x q
  have hn := axial_mixed_defect_pairing_abs_le g w b x (n x)
  rw [hu,Real.sqrt_one,mul_one] at hn
  calc
    _ ≤ |k/w x| *|g.inner x D q|+
        |k/w x| *|g.inner x D (n x)| *|axialDivergence g n x| := by
      simpa only [abs_mul,abs_neg] using abs_add_le
        (-(k/w x)*g.inner x D q) ((k/w x)*g.inner x D (n x)*axialDivergence g n x)
    _ ≤ |k/w x| *(Real.sqrt (g.inner x D D)*Real.sqrt (g.inner x q q))+
        |k/w x| *Real.sqrt (g.inner x D D)*|axialDivergence g n x| :=
      add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) (abs_nonneg _))
    _ = _ := by ring

end RicciFlow.VolumeDichotomy
