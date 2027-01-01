/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Parabolic.SmoothAbsoluteResidual
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # The compact Kato test for a heat-coordinate gap -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Subtracting the value at zero preserves compact support of the gap test. -/
def regularityHeatGapTest {M : Type*} (η : ℝ) (v : ℝ → M → ℝ) (a t : ℝ) (x : M) : ℝ :=
  Real.smoothAbs η (v t x-v a x)-Real.smoothAbs η 0

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Actual Kato heat-residual control for the smooth test of a coordinate
increment. The bound is independent of the smoothing parameter. -/
theorem regularityHeatGapTest_residual_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (v : ℝ → M → ℝ)
    {a t η : ℝ} (hη : 0 < η) (ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t))
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v a)) (x : M)
    (hd : DifferentiableAt ℝ (fun s => v s x) t) :
    deriv (fun s => regularityHeatGapTest η v a s x) t-
      laplacian (LeviCivita g) g (regularityHeatGapTest η v a t) x ≤
      |deriv (fun s => v s x) t-laplacian (LeviCivita g) g (v t) x|+
        |laplacian (LeviCivita g) g (v a) x| := by
  let u := fun s y => v s y-v a y
  have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t) := ht.sub ha
  have hk := RicciFlow.Analysis.Parabolic.heat_residual_smoothAbs_le g u hη x
    (hu.of_le (by simp)) (hd.sub_const (v a x))
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y => Real.smoothAbs η (u t y)) :=
    (Real.smoothAbs.contDiff η).contMDiff.comp hu
  change deriv (fun s => Real.smoothAbs η (u s x)-Real.smoothAbs η 0) t-
      laplacian (LeviCivita g) g
        (fun y => Real.smoothAbs η (u t y)-Real.smoothAbs η 0) x ≤ _
  rw [deriv_sub_const, laplacian_sub_const _ _ _ (hsm.mdifferentiable (by simp))]
  apply hk.trans
  dsimp only [u]
  rw [deriv_sub_const,
    laplacian_sub_at_of_contMDiffAt _ _ ht.contMDiffAt ha.contMDiffAt]
  convert abs_add_le
    (deriv (fun s => v s x) t-laplacian (LeviCivita g) g (v t) x)
    (laplacian (LeviCivita g) g (v a) x) using 1
  congr 1
  ring

omit [TopologicalSpace M] in
/-- One compact set supporting both slices supports the literal smooth
increment test, without imposing a global support condition on the coordinate. -/
theorem regularityHeatGapTest_support_subset
    (v : ℝ → M → ℝ) (η a t : ℝ) {K : Set M}
    (ht : Function.support (v t) ⊆ K) (ha : Function.support (v a) ⊆ K) :
    Function.support (regularityHeatGapTest η v a t) ⊆ K := by
  intro x hx
  by_contra hK
  have htz : v t x = 0 := by by_contra hh; exact hK (ht hh)
  have haz : v a x = 0 := by by_contra hh; exact hK (ha hh)
  exact hx (by simp [regularityHeatGapTest,htz,haz])

end RicciFlow.VolumeDichotomy
