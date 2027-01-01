/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLineDivergence
import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness

/-! # An axial flux defined without choosing the orientation of the top line -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Raising a genuine smooth one-form gives a genuine smooth vector field. -/
def axialSharpOneForm (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 1) : SmoothTangentField (I := I) (M := M) :=
  ⟨fun x => cotangentSharp g x (A x), cotangentSharp_gen_contMDiff_total g
    (fun a j => cotangentSection_chartComponent_contMDiffOn A a j)⟩

/-- The invariant axial flux (Id−2P)divP, where P is the metric-lowered
orthogonal top-line projector. Its construction makes no choice of n. -/
def axialInvariantLineFlux (g : SmoothRiemannianMetric I M)
    (P : Tensor0SField (I := I) (M := M) ∞ 2) : SmoothTangentField (I := I) (M := M) :=
  let D := axialSharpOneForm g (covDiv0SField g P)
  D - (2 : ℝ) • axialSharpOneForm g (partialEval0SField P D)

/-- The raised divergence of n♭⊗n♭ is exactly q+Hn. -/
theorem axialSharp_lineTensor_divergence
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    axialSharpOneForm g (covDiv0SField g (bianchiLineTensor g n)) x =
      projectedEvolutionFieldDerivative g n n x + axialDivergence g n x • n x := by
  apply metricFlatLinear_injective g x
  ext V
  change g.inner x (cotangentSharp g x (covDiv0SField g (bianchiLineTensor g n) x)) V =
    g.inner x (projectedEvolutionFieldDerivative g n n x + axialDivergence g n x • n x) V
  rw [cotangentSharp_inner_eval]
  have hv : (fun _ : Fin 1 => V) = ![V] := by funext i; fin_cases i; rfl
  rw [hv, axial_line_tensor_divergence g n x b hON V]
  simp only [map_add, map_smul]
  rfl

/-- On a locally unit eigenline the globally defined invariant flux is the
actual q−Hn used in signed-ray. No orientability hypothesis is required. -/
theorem axialInvariantLineFlux_eq_local_axial_flux
    (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) (x : M) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hu : (fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1) :
    axialInvariantLineFlux g (bianchiLineTensor g n) x = axialYanoFlux g n x := by
  let D := axialSharpOneForm g (covDiv0SField g (bianchiLineTensor g n))
  have hD := axialSharp_lineTensor_divergence g n x b hON
  have hq := orthogonal_unit_derivative g n hu (n x)
  have hproj : axialSharpOneForm g (partialEval0SField (bianchiLineTensor g n) D) x =
      axialDivergence g n x • n x := by
    apply metricFlatLinear_injective g x
    ext V
    change g.inner x (cotangentSharp g x
      (partialEval0SField (bianchiLineTensor g n) D x)) V =
        g.inner x (axialDivergence g n x • n x) V
    rw [cotangentSharp_inner_eval, partialEval0SField_apply, tensor0S_curry_apply_cons]
    have hv : Fin.cons (D x) (fun _ : Fin 1 => V) = ![D x,V] := by
      funext i; fin_cases i <;> rfl
    rw [hv, bianchiLineTensor_apply]
    change g.inner x (n x) (D x) * g.inner x (n x) V = _
    rw [hD]
    have hq' : g.inner x (n x) (projectedEvolutionFieldDerivative g n n x) = 0 := by
      rw [g.symm]
      exact hq
    simp only [map_add, map_smul, smul_eq_mul, hu.self_of_nhds, hq', zero_add, mul_one]
    rfl
  change D x - (2 : ℝ) • axialSharpOneForm g
    (partialEval0SField (bianchiLineTensor g n) D) x = _
  rw [hproj, hD]
  change _ = projectedEvolutionFieldDerivative g n n x - axialDivergence g n x • n x
  module

end RicciFlow.VolumeDichotomy
