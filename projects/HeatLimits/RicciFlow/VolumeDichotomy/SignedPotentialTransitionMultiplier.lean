/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionActual
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # First derivatives of the actual differentiated multiplier -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Physical gradient product inequality for actual smooth scalar fields. -/
theorem signed_gradient_product_bound (g : SmoothRiemannianMetric I M)
    (u v : C^∞⟮I, M; ℝ⟯) (x : M) :
    Real.sqrt (normGradSqFun g (u * v) x) ≤
      |u x| * Real.sqrt (normGradSqFun g v x) +
        |v x| * Real.sqrt (normGradSqFun g u x) := by
  change Real.sqrt (g.inner x (gradientFun g (fun y => u y * v y) x)
    (gradientFun g (fun y => u y * v y) x)) ≤ _
  rw [gradientFun_mul g (u.contMDiff.mdifferentiableAt (by simp))
    (v.contMDiff.mdifferentiableAt (by simp))]
  apply (Riemannian.sqrt_inner_add_le g x _ _).trans_eq
  rw [Riemannian.sqrt_inner_smul,Riemannian.sqrt_inner_smul]
  rfl

/-- Physical gradient chain rule, including vanishing of the profile slope. -/
theorem signed_gradient_composition_norm (g : SmoothRiemannianMetric I M)
    (u : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (x : M) :
    Real.sqrt (normGradSqFun g (fun y => h (u y)) x) =
      |deriv h (u x)| * Real.sqrt (normGradSqFun g u x) := by
  change Real.sqrt (g.inner x (gradientFun g (fun y => h (u y)) x)
    (gradientFun g (fun y => h (u y)) x)) = _
  rw [gradientFun_comp g (hh.differentiable (by simp) (u x))
    (u.contMDiff.mdifferentiableAt (by simp)),Riemannian.sqrt_inner_smul]
  rfl

/-- The multiplier ξ η h(S) χ(S) has only the two cutoff - gradient terms
and the displayed h′ and χ′ scalar-gradient terms. This holds at every point,
so in particular on the manuscript scalar band. -/
theorem signed_multiplier_gradient_bound (g : SmoothRiemannianMetric I M)
    (ξ η S : C^∞⟮I, M; ℝ⟯) (h χ : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hχ : ContDiff ℝ ∞ χ) (x : M) :
    let a : C^∞⟮I, M; ℝ⟯ := ⟨fun y => h (S y),hh.contMDiff.comp S.contMDiff⟩
    let b : C^∞⟮I, M; ℝ⟯ := ⟨fun y => χ (S y),hχ.contMDiff.comp S.contMDiff⟩
    Real.sqrt (normGradSqFun g ((ξ * η) * (a * b)) x) ≤
      |h (S x) * χ (S x)| *
        (|ξ x| * Real.sqrt (normGradSqFun g η x) +
          |η x| * Real.sqrt (normGradSqFun g ξ x)) +
      |ξ x * η x| * (|h (S x)| * |deriv χ (S x)| + |χ (S x)| * |deriv h (S x)|) *
        Real.sqrt (normGradSqFun g S x) := by
  intro a b
  have hab := signed_gradient_product_bound g a b x
  have ha : Real.sqrt (normGradSqFun g a x) =
      |deriv h (S x)| * Real.sqrt (normGradSqFun g S x) :=
    signed_gradient_composition_norm g S h hh x
  have hb : Real.sqrt (normGradSqFun g b x) =
      |deriv χ (S x)| * Real.sqrt (normGradSqFun g S x) :=
    signed_gradient_composition_norm g S χ hχ x
  rw [ha,hb] at hab
  have hξη := signed_gradient_product_bound g ξ η x
  have hprod := signed_gradient_product_bound g (ξ * η) (a * b) x
  have h1 := mul_le_mul_of_nonneg_left hab (abs_nonneg ((ξ * η) x))
  have h2 := mul_le_mul_of_nonneg_left hξη (abs_nonneg ((a * b) x))
  have hsum := hprod.trans (add_le_add h1 h2)
  change Real.sqrt (normGradSqFun g ((ξ * η) * (a * b)) x) ≤
    |ξ x * η x| * (|h (S x)| * (|deriv χ (S x)| * Real.sqrt (normGradSqFun g S x)) +
      |χ (S x)| * (|deriv h (S x)| * Real.sqrt (normGradSqFun g S x))) +
    |h (S x) * χ (S x)| * (|ξ x| * Real.sqrt (normGradSqFun g η x) +
      |η x| * Real.sqrt (normGradSqFun g ξ x)) at hsum
  exact hsum.trans_eq (by ring)

end RicciFlow.VolumeDichotomy
