/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Harnack.HamiltonDifferentialHarnack

/-! # The parameterized Li--Yau quantity for local heat estimates -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.Harnack
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual logarithmic-gradient quantity with time-derivative parameter.
For `α > 1` its evolution retains the gradient term needed for a local estimate. -/
def liYauQuantityWithParameter (g : SmoothRiemannianMetric I M)
    (α : ℝ) (f : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  g.inner x (gradientFun g (f t) x) (gradientFun g (f t) x) -
    α * deriv (fun s => f s x) t

/-- The parameterized quantity is an affine combination of the ordinary
Li--Yau quantity and the actual squared logarithmic gradient. -/
theorem liYauQuantityWithParameter_eq (g : SmoothRiemannianMetric I M)
    (α : ℝ) (f : ℝ → M → ℝ) (t : ℝ) (x : M) :
    liYauQuantityWithParameter g α f t x = α * liYauQuantity g f t x -
      (α - 1) * g.inner x (gradientFun g (f t) x) (gradientFun g (f t) x) := by
  unfold liYauQuantityWithParameter liYauQuantity
  ring

/-- Joint smoothness of the actual parameterized quantity on regular times
for a positive smooth heat test; no equation or curvature bound is needed. -/
theorem liYauQuantityWithParameter_contMDiffOn [I.Boundaryless]
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M) (α : ℝ)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        liYauQuantityWithParameter g α (fun t x => Real.log (u t x)) p.1 p.2)
      (D.regular ×ˢ univ) := by
  have hlog : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Real.log (u p.1 p.2)) (D.regular ×ˢ univ) :=
    fun p hp => ((Real.contDiffAt_log.2
      (hpos p.1 (D.regular_subset hp.1) p.2).ne').comp_contMDiffAt (x := p)
        (hu.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))).contMDiffWithinAt
  have hq := liYauQuantity_contMDiff g u hu hslice hpos
  have hN := normGradSqFun_contMDiffOn (D := D) g
    (fun t x => Real.log (u t x)) hlog
  have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => α * liYauQuantity g (fun t x => Real.log (u t x)) p.1 p.2 -
        (α - 1) * normGradSqFun g (fun x => Real.log (u p.1 x)) p.2)
      (D.regular ×ˢ univ) :=
    (contMDiffOn_const.mul hq).sub (contMDiffOn_const.mul hN)
  apply hlin.congr
  intro p _
  rw [liYauQuantityWithParameter_eq]
  rfl

end RicciFlow.Analysis.Parabolic
