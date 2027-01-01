/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Affine
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization

/-! # Canonical Hessians of affine potentials minus coordinate squares

The spatial tensor identity behind Bamler III, arXiv:2009.03243v2,
`Prop_construction_almost_radial`, `eq_def_almost_radial` and
`eq_nab2_q_computation`. This algebraic identity uses the actual canonical
Hessian and differential tensor product. It imposes no flow, compactness,
positivity or quantitative almost-radial assumptions.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Connection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

private theorem hessTensorAt_square (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    hessTensorAt g (fun z => u z ^ 2) x = (2 : ℝ) •
      (u x • hessTensorAt g u x +
        (differential1FormFun (I := I) u x).product (differential1FormFun (I := I) u x)) := by
  have hcoeff : ContMDiff I 𝓘(ℝ) ∞ (fun z => 2 * u z) := contMDiff_const.mul hu
  have hgrad : (fun z => gradFun g (fun w => u w ^ 2) z) =
      (fun z => (2 * u z) • gradFun g u z) := by
    funext z
    simpa only [pow_two, gradient_eq_gradFun] using
      gradientFun_mul_self g (hu.mdifferentiableAt (by norm_num) (x := z))
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.leibniz
    (gradientFun_mdiffAt g hu x) (hcoeff.mdifferentiableAt (by norm_num))
  have hgg : gradientFun g u = (fun z => gradFun g u z) := by
    funext z
    exact gradient_eq_gradFun g u z
  rw [hgg] at hc
  change (LeviCivita g) (fun z => (2 * u z) • gradFun g u z) x =
    (2 * u x) • (LeviCivita g) (fun z => gradFun g u z) x +
      (mvfderiv (I := I) (fun z => 2 * u z) x).smulRight (gradFun g u x) at hc
  have hsquare (v w : TangentSpace I x) : hessFun g (fun z => u z ^ 2) x v w =
      2 * (u x * hessFun g u x v w + mvfderiv (I := I) u x v *
        mvfderiv (I := I) u x w) := by
    rw [hessFun_eq_cov_grad g (hu.pow 2), hessFun_eq_cov_grad g hu, hgrad, hc]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul]
    rw [mvfderiv_const_mul_apply 2 v (hu.mdifferentiableAt (by norm_num)),
      ← gradient_eq_gradFun, inner_gradientFun]
    ring
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    ext j
    fin_cases j <;> simp [vec2]
  rw [← hV]
  simp only [smul_apply, add_apply, hessTensorAt_apply, smul_eq_mul]
  rw [hsquare, Tensor0SSpace.product_apply]
  have hleft : vec2 (V 0) (V 1) ∘ Fin.castAdd 1 = (fun _ : Fin 1 => V 0) := by
    funext j
    fin_cases j
    rfl
  have hright : vec2 (V 0) (V 1) ∘ Fin.natAdd 1 = (fun _ : Fin 1 => V 1) := by
    funext j
    fin_cases j
    rfl
  rw [hleft, hright, differential1FormFun_apply_eq_mvfderiv,
    differential1FormFun_apply_eq_mvfderiv]

/-- The exact Hessian tensor of an affine potential minus a finite sum of squares. -/
theorem hessTensorAt_affine_sub_sum_sq (g : SmoothRiemannianMetric I M)
    {k : ℕ} {f : M → ℝ} {y : Fin k → M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    (c W : ℝ) (x : M) :
    hessTensorAt g (fun z => c * (f z - W) - ∑ i : Fin k, y i z ^ 2) x =
      c • hessTensorAt g f x - (2 : ℝ) •
        ∑ i : Fin k, (y i x • hessTensorAt g (y i) x +
          (differential1FormFun (I := I) (y i) x).product
            (differential1FormFun (I := I) (y i) x)) := by
  classical
  have hsum (s : Finset (Fin k)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun z => ∑ i ∈ s, y i z ^ 2) ∧
      hessTensorAt g (fun z => ∑ i ∈ s, y i z ^ 2) x =
        ∑ i ∈ s, hessTensorAt g (fun z => y i z ^ 2) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contMDiff_const, ?_⟩
      simpa only [zero_mul, zero_smul] using hessTensorAt_const_mul g 0 (fun _ : M => 0) x
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨((hy i).pow 2).add ih.1, ?_⟩
      rw [hessTensorAt_add g ((hy i).pow 2) ih.1, ih.2]
  have hsumall := hsum Finset.univ
  have hshift : ContMDiff I 𝓘(ℝ) ∞ (fun z => f z - W) := hf.sub contMDiff_const
  have hscaled : ContMDiff I 𝓘(ℝ) ∞ (fun z => c * (f z - W)) := contMDiff_const.mul hshift
  rw [hessTensorAt_sub g hscaled hsumall.1,
    hessTensorAt_const_mul]
  have hshiftH : hessTensorAt g (fun z => f z - W) x = hessTensorAt g f x := by
    simpa only [sub_eq_add_neg] using hessTensorAt_add_const g hf (-W) x
  rw [hshiftH, hsumall.2]
  simp_rw [hessTensorAt_square g (hy _) x]
  rw [Finset.smul_sum]

end DifferentialGeometry.Geometry.Connection
