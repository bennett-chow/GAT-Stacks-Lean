/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionOuterGradient
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionInnerGradient

/-! # The actual scalar - band multiplier with both potential cutoffs -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The product/chain estimate instantiated with the genuine scalar curvature,
the actual inner cutoff, and the actual smooth exhaustion cutoff. -/
theorem actual_signed_multiplier_gradient_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h χ : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hχ : ContDiff ℝ ∞ χ)
    (F : ℝ) (l : ℕ) (x : M) :
    let ξ := scalarTailExteriorCutoff f l
    let η := signedPotentialCutoff f F
    let S : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
    let a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y => h (S y),hh.contMDiff.comp S.contMDiff⟩
    let b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y => χ (S y),hχ.contMDiff.comp S.contMDiff⟩
    Real.sqrt (normGradSqFun g ((ξ * η) * (a * b)) x) ≤
      |h (S x) * χ (S x)| *
        (|ξ x| * Real.sqrt (normGradSqFun g η x) +
          |η x| * (|deriv gaussianExhaustionCutoff (f x/(l + 1 : ℕ))|/(l + 1 : ℕ)) *
            Real.sqrt (normGradSqFun g f x)) +
      |ξ x * η x| * (|h (S x)| * |deriv χ (S x)| + |χ (S x)| * |deriv h (S x)|) *
        Real.sqrt (normGradSqFun g S x) := by
  intro ξ η S a b
  have hg := signed_multiplier_gradient_bound g ξ η S h χ hh hχ x
  rw [scalarTailExteriorCutoff_gradient_norm] at hg
  simpa only [mul_assoc] using hg

end RicciFlow.VolumeDichotomy
