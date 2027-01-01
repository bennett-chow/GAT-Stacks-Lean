/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationRemainder

/-! # An actual-operand norm envelope for the physical signed-ray residual -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Removing the derivative of C0 leaves only the true horizontal residual,
ambient divergence/normal acceleration error, radial and axial scalar
products, and D0/acceleration/divergence costs. This is the physical envelope
before numerical parameter and Young choices. -/
theorem axial_mixed_physical_residual_abs_le
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b ζ : C^∞⟮I, M; ℝ⟯)
    (k : ℝ) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) (γ : ℝ) (hγ : 0 < γ)
    (hden : γ ≤ w x - b x / 2) :
    let Z := bianchiHorizontalTestField g ν n w ζ x
    let q := projectedEvolutionFieldDerivative g n n x
    let D := axialMixedDefectGradient g w b x
    |axialMixedRayResidual g ν n w b ζ k x +
      covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z]| ≤
      (2/γ)*|b x| *Real.sqrt (normGradSqFun g w x)*Real.sqrt (normGradSqFun g b x) +
      |covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
        (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z| +
      4*|mvfderiv I w x (ν x)| *|mvfderiv I b x (ν x)| +
      4*|mvfderiv I w x (n x)| *|mvfderiv I b x (n x)| +
      8*|w x| *|mvfderiv I w x (ν x)| *|g.inner x (ν x) q| +
      |k/w x| *Real.sqrt (g.inner x D D)*
        (Real.sqrt (g.inner x q q)+|axialDivergence g n x|) +
      8*|w x| *|mvfderiv I w x (n x)| *|axialDivergence g n x| := by
  intro Z q D
  let a := (-2*b x/(w x - b x / 2))*g.inner x (gradFun g b x)
    (bianchiProjectedTopGradient g ν n w x)
  let e := covDiv0SField g (signedPlaneTensor g ν) x ![Z] +
    (b x/2)*g.inner x (projectedEvolutionFieldDerivative g ν ν x) Z
  let r := 4*mvfderiv I w x (ν x)*mvfderiv I b x (ν x)
  let s := 4*mvfderiv I w x (n x)*mvfderiv I b x (n x)
  let t := 8*w x*mvfderiv I w x (ν x)*g.inner x (ν x) q
  let d := -(k/w x)*g.inner x D q+(k/w x)*g.inner x D (n x)*axialDivergence g n x
  let h := -(8*w x*mvfderiv I w x (n x)*axialDivergence g n x)
  have heq : axialMixedRayResidual g ν n w b ζ k x +
      covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![Z] =
      a+e+r+s+t+d+h := by
    unfold axialMixedRayResidual
    dsimp only [a, e, r, s, t, d, h, Z, q, D]
    ring
  rw [heq]
  have htri := Finset.abs_sum_le_sum_abs
    (fun i : Fin 7 => ![a, e, r, s, t, d, h] i) Finset.univ
  have hsimp : (∑ i : Fin 7, ![a, e, r, s, t, d, h] i) = a+e+r+s+t+d+h := by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    ring
  have hsimpabs : (∑ i : Fin 7, |![a, e, r, s, t, d, h] i|) = |a|+|e|+|r|+|s|+|t|+|d|+|h| := by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    ring
  rw [hsimp, hsimpabs] at htri
  have ha := axial_horizontal_mixed_residual_abs_le g ν n w b x hν hn hνn γ hγ hden
  have hd := axial_mixed_defect_axial_abs_le g n w b k x hn
  dsimp only at hd
  have hnum : |r| = 4*|mvfderiv I w x (ν x)| *|mvfderiv I b x (ν x)| ∧
      |s| = 4*|mvfderiv I w x (n x)| *|mvfderiv I b x (n x)| ∧
      |t| = 8*|w x| *|mvfderiv I w x (ν x)| *|g.inner x (ν x) q| ∧
      |h| = 8*|w x| *|mvfderiv I w x (n x)| *|axialDivergence g n x| := by
    simp only [r, s, t, h, abs_mul, abs_neg]
    norm_num
  rw [hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2] at htri
  exact htri.trans (by dsimp only [a, e, d, D, q] at *; linarith only [ha, hd])

end RicciFlow.VolumeDichotomy
