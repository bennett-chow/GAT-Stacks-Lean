/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffBasic

/-! # Value and support of the genuine exterior scalar test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem exteriorScalarCutoffTest_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ) (x : M) :
    exteriorScalarCutoffTest g f h hh F l x = scalarTailExteriorCutoff f l x *
      h (metricScalarAt g x) * Real.smoothTransition (4 - metricScalarAt g x) *
      Real.smoothTransition (f x - F) := by
  change (_ * Real.smoothTransition (f x - F)) *
    (h (metricScalarAt g x) * Real.smoothTransition (4 - metricScalarAt g x)) = _
  ring

theorem exteriorScalarCutoffTest_nonneg
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ)
    (hhpos : ∀ x, 0 ≤ h (metricScalarAt g x)) (x : M) :
    0 ≤ exteriorScalarCutoffTest g f h hh F l x := by
  rw [exteriorScalarCutoffTest_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg gaussianExhaustionCutoff.nonneg (hhpos x))
    (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)

theorem exteriorScalarCutoffTest_tsupport_subset
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ) :
    tsupport (exteriorScalarCutoffTest g f h hh F l : M → ℝ) ⊆
      {x | F ≤ f x ∧ metricScalarAt g x ≤ 4} := by
  apply closure_minimal _
    ((isClosed_le continuous_const f.contMDiff.continuous).inter
      (isClosed_le (metricScalar_smooth g).continuous continuous_const))
  intro x hx
  rw [Function.mem_support,exteriorScalarCutoffTest_apply] at hx
  constructor
  · by_contra hn
    change ¬ F ≤ f x at hn
    have hz := Real.smoothTransition.zero_of_nonpos (by linarith : f x - F ≤ 0)
    exact hx (by rw [hz,mul_zero])
  · by_contra hn
    change ¬ metricScalarAt g x ≤ 4 at hn
    have hz := Real.smoothTransition.zero_of_nonpos
      (by linarith : 4 - metricScalarAt g x ≤ 0)
    exact hx (by rw [hz,mul_zero,zero_mul])

variable [SigmaCompactSpace M] [ConnectedSpace M]

theorem scalarTailExteriorCutoff_compactSupport
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (l : ℕ) : HasCompactSupport (scalarTailExteriorCutoff f l : M → ℝ) := by
  have hψ := gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff (fun _ hs => gaussianExhaustionCutoff_vanishes hs)
    (1:ℝ) (show (0:ℝ) < (l + 1 : ℕ) by positivity)
  apply HasCompactSupport.of_support_subset_isCompact hψ
  intro x hx
  apply subset_tsupport
  exact mul_ne_zero hx (Real.exp_pos _).ne'

theorem exteriorScalarCutoffTest_compactSupport
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (F : ℝ) (l : ℕ) :
    HasCompactSupport (exteriorScalarCutoffTest g f h hh F l : M → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (scalarTailExteriorCutoff_compactSupport hn hdim l)
  intro x hx
  by_contra hn'
  have hz := image_eq_zero_of_notMem_tsupport hn'
  exact hx (by rw [exteriorScalarCutoffTest_apply,hz,zero_mul,zero_mul,zero_mul])

end RicciFlow.VolumeDichotomy
