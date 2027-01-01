/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# Centering harmonic splitting maps

Subtracting the values at the center fixes the zero fiber for the formulation
of Lemma 1.21(1). This operation preserves the splitting tolerance.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Arbitrary coordinate constants can be subtracted without changing the
actual local splitting tolerance, ball, Gram errors or Hessian energy. -/
theorem IsComponentSplittingOnBall.sub_const
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε) (b : Fin k → ℝ) :
    IsComponentSplittingOnBall g (fun a x => u a x - b a) o r ε := by
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hgrad (a : Fin k) (x : M) (hx : x ∈ riemannianBallOf g o r) :
      gradFun g (fun y => u a y - b a) x = gradFun g (u a) x := by
    rw [Geometry.Connection.gradFun_sub g
      (((h.smooth a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := b a)), Geometry.Connection.gradFun_const, sub_zero]
  have hess (a : Fin k) (x : M) (hx : x ∈ riemannianBallOf g o r) :
      hessTensorAt g (fun y => u a y - b a) x = hessTensorAt g (u a) x := by
    have heq : (fun y => u a y - b a) = fun y => -b a + u a y := by
      funext y
      exact sub_eq_neg_add ..
    rw [heq]
    ext v
    change hessFun g (fun y => -b a + u a y) x (v 0) (v 1) =
      hessFun g (u a) x (v 0) (v 1)
    rw [Geometry.Connection.hessFun_add_const g (-b a) hU (h.smooth a) hx]
  refine ⟨h.radius_pos, h.tolerance_pos, h.mass_ne_zero, h.mass_ne_top,
    fun a => (h.smooth a).sub contMDiffOn_const, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    rw [lap_eq_hess_on g hU ((h.smooth a).sub contMDiffOn_const) hx, hess a x hx,
      ← lap_eq_hess_on g hU (h.smooth a) hx]
    exact h.harmonic a x hx
  · intro a x hx
    rw [hgrad a x hx]
    exact h.gradient a x hx
  · intro a c
    refine lt_of_eq_of_lt ?_ (h.gram a c)
    apply lintegral_congr_ae
    filter_upwards [ProbabilityTheory.ae_cond_mem hU.measurableSet] with x hx
    rw [hgrad a x hx, hgrad c x hx]
  · intro a
    refine lt_of_eq_of_lt ?_ (h.hessian a)
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ProbabilityTheory.ae_cond_mem hU.measurableSet] with x hx
    rw [hess a x hx]

/-- The zero fiber of the centered coordinates is precisely the fiber through the
center, including when both fibers are restricted to the original ball. -/
theorem IsComponentSplittingOnBall.centered
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε) :
    IsComponentSplittingOnBall g (fun a x => u a x - u a o) o r ε ∧
      {x ∈ riemannianBallOf g o r | ∀ a, u a x - u a o = 0} =
        {x ∈ riemannianBallOf g o r | ∀ a, u a x = u a o} := by
  exact ⟨h.sub_const (fun a => u a o), by simp only [sub_eq_zero]⟩

end DifferentialGeometry
