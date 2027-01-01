/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCoefficient
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTest

/-! # The genuine projected-gradient vector test in the horizontal Bianchi term -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual globally smooth gradient field of the smooth top-value representative. -/
def bianchiTopGradient (g : SmoothRiemannianMetric I M) (w : C^∞⟮I, M; ℝ⟯) :
    SmoothTangentField (I := I) (M := M) :=
  ⟨gradFun g w,gradFun_contMDiff_total g w.contMDiff⟩

/-- The physical lower-plane projection of grad w. -/
def bianchiProjectedTopGradient (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) :
    SmoothTangentField (I := I) (M := M) :=
  bianchiTopGradient g w - smoothSmul
    (fun y => g.inner y (ν y) (bianchiTopGradient g w y))
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g ν (bianchiTopGradient g w)) ν -
    smoothSmul (fun y => g.inner y (n y) (bianchiTopGradient g w y))
      (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g n (bianchiTopGradient g w)) n

/-- With the genuine scalar coefficient germ, this is exactly
Z=(8w/(w-b/2))P0 grad w on the simple-top neighborhood. -/
def bianchiHorizontalTestField (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w α : C^∞⟮I, M; ℝ⟯) :
    SmoothTangentField (I := I) (M := M) :=
  smoothSmul (α : M → ℝ) α.contMDiff (bianchiProjectedTopGradient g ν n w)

@[simp] theorem bianchiProjectedTopGradient_apply (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M) :
    bianchiProjectedTopGradient g ν n w x = gradFun g w x -
      g.inner x (ν x) (gradFun g w x) • ν x - g.inner x (n x) (gradFun g w x) • n x := rfl

@[simp] theorem bianchiHorizontalTestField_apply (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w α : C^∞⟮I, M; ℝ⟯) (x : M) :
    bianchiHorizontalTestField g ν n w α x =
      α x • bianchiProjectedTopGradient g ν n w x := rfl

/-- Lowering the projected gradient gives precisely P0(grad w,·). -/
theorem bianchiProjectedTopGradient_lowered
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) :
    partialEval0SField (metricTensorField g) (bianchiProjectedTopGradient g ν n w) =
      partialEval0SField (bianchiLowerPlaneTensor g ν n) (bianchiTopGradient g w) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 1 x
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  simp only [partialEval0SField_apply, tensor0S_curry_apply_cons]
  change metricTensorField g x ![bianchiProjectedTopGradient g ν n w x,v 0] =
    bianchiLowerPlaneTensor g ν n x ![gradFun g w x,v 0]
  rw [metricTensorField_apply, bianchiLowerPlaneTensor_apply,
    bianchiProjectedTopGradient_apply]
  change g.inner x (gradFun g w x - g.inner x (ν x) (gradFun g w x) • ν x -
    g.inner x (n x) (gradFun g w x) • n x) (v 0) = _
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]

omit [I.Boundaryless] in
/-- In an adapted physical frame P0 selects exactly the two lower output slots. -/
theorem bianchiLowerPlaneTensor_adapted_last
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x) (U : TangentSpace I x) (j : Fin 4) :
    bianchiLowerPlaneTensor g ν n x ![U,basis j] =
      if j = 1 ∨ j = 2 then g.inner x U (basis j) else 0 := by
  rw [bianchiLowerPlaneTensor_apply, ← hν, ← hn]
  simp_rw [ho]
  have h0 := g.symm x U (basis 0)
  have h3 := g.symm x U (basis 3)
  fin_cases j <;> norm_num <;> linarith only [h0, h3]

/-- The lowered test is precisely its scalar coefficient times P0(grad w,·).
This connects the explicit vector field to covariant-tensor differentiation. -/
theorem bianchiHorizontalTestField_lowered
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w α : C^∞⟮I, M; ℝ⟯) :
    partialEval0SField (metricTensorField g) (bianchiHorizontalTestField g ν n w α) =
      tensor0SFieldSmulByFun ∞ (α : M → ℝ) α.contMDiff
        (partialEval0SField (bianchiLowerPlaneTensor g ν n) (bianchiTopGradient g w)) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 1 x
  intro v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  simp only [partialEval0SField_apply, tensor0SField_smulByFun_apply,
    Tensor0SSpace.smul_apply, tensor0S_curry_apply_cons]
  change metricTensorField g x ![bianchiHorizontalTestField g ν n w α x,v 0] =
    α x * bianchiLowerPlaneTensor g ν n x ![gradFun g w x,v 0]
  rw [metricTensorField_apply, bianchiLowerPlaneTensor_apply,
    bianchiHorizontalTestField_apply, bianchiProjectedTopGradient_apply]
  change g.inner x (α x • (gradFun g w x - g.inner x (ν x) (gradFun g w x) • ν x -
    g.inner x (n x) (gradFun g w x) • n x)) (v 0) = _
  simp only [map_smul, smul_apply, smul_eq_mul, map_sub, sub_apply]

/-- Projection onto the actual orthonormal lower plane is a contraction. -/
theorem bianchiProjectedTopGradient_norm_le
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) :
    let Y := bianchiProjectedTopGradient g ν n w x
    Real.sqrt (g.inner x Y Y) ≤ Real.sqrt (normGradSqFun g w x) := by
  let U := gradFun g w x
  have hnν : g.inner x (n x) (ν x) = 0 := (g.symm x _ _).trans hνn
  have heq : g.inner x (bianchiProjectedTopGradient g ν n w x)
      (bianchiProjectedTopGradient g ν n w x) =
      g.inner x U U - (g.inner x (ν x) U) ^ 2 - (g.inner x (n x) U) ^ 2 := by
    rw [bianchiProjectedTopGradient_apply]
    change g.inner x (U - g.inner x (ν x) U • ν x - g.inner x (n x) U • n x)
      (U - g.inner x (ν x) U • ν x - g.inner x (n x) U • n x) = _
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hν, hn, hνn, hnν]
    rw [g.symm x U (ν x), g.symm x U (n x)]
    ring
  dsimp only
  apply Real.sqrt_le_sqrt
  rw [heq]
  change g.inner x U U - _ - _ ≤ g.inner x U U
  nlinarith only [sq_nonneg (g.inner x (ν x) U), sq_nonneg (g.inner x (n x) U)]

/-- Zeroth-order test estimate, with the exact actual scalar coefficient germ. -/
theorem bianchiHorizontalTestField_norm_le
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) (δ W : ℝ) (hδ : 0 < δ) (hW : 0 ≤ W)
    (hden : δ ≤ w x - b x / 2) (hw : |w x| ≤ W)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    let Z := bianchiHorizontalTestField g ν n w α x
    Real.sqrt (g.inner x Z Z) ≤ (8 * W / δ) * Real.sqrt (normGradSqFun g w x) := by
  dsimp only
  rw [bianchiHorizontalTestField_apply, g.metric_inner_smul_self,
    Real.sqrt_mul (sq_nonneg (α x)), Real.sqrt_sq_eq_abs]
  exact mul_le_mul (bianchi_horizontal_coefficient_abs_le w b α x δ W hδ hW hden hw hα)
    (bianchiProjectedTopGradient_norm_le g ν n w x hν hn hνn) (Real.sqrt_nonneg _)
    (by positivity)

/-- The projected-gradient test does not depend on a sign of the local top line. -/
theorem bianchiProjectedTopGradient_neg
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) :
    bianchiProjectedTopGradient g ν (-n) w = bianchiProjectedTopGradient g ν n w := by
  apply DFunLike.ext
  intro x
  rw [bianchiProjectedTopGradient_apply, bianchiProjectedTopGradient_apply]
  change gradFun g w x - g.inner x (ν x) (gradFun g w x) • ν x -
    g.inner x (-(n x)) (gradFun g w x) • (-(n x)) = _
  simp only [map_neg, _root_.neg_apply, neg_smul, smul_neg, neg_neg]

/-- The full actual div C0 test field also descends through n↦−n. -/
theorem bianchiHorizontalTestField_neg
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w α : C^∞⟮I, M; ℝ⟯) :
    bianchiHorizontalTestField g ν (-n) w α = bianchiHorizontalTestField g ν n w α := by
  unfold bianchiHorizontalTestField
  rw [bianchiProjectedTopGradient_neg]

end RicciFlow.VolumeDichotomy
