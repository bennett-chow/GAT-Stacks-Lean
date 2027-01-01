/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameStructureEquation
import RicciFlow.Geometry.Connection.LowDimension
import RicciFlow.Analysis.Distribution.ClassicalDirectionalEquation

/-! # The actual parallel coframe is weakly closed when torsion vanishes

The original smooth metric coframe already has zero bracket in dimensions at
most one. No Sobolev exponent, perturbation or limiting iteration is needed.
The general torsion-free statement applies in any finite dimension.
-/

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine torsion-free parallel orthonormal frame has a weakly closed
actual coframe, on every original chart, without compactness assumptions. -/
theorem metricFrameCoordinates_weak_closed_of_torsion_eq_zero
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (hT : D.torsion = 0) (p : M) :
    let omega := oneFormInExtChart
      (fun x => (metricFrameCoordinates g X hframe horth x).toContinuousLinearMap) p
    ∀ u v, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ (extChartAt I p).target →
      (∫ y, (fderiv ℝ f y u) • omega y v - (fderiv ℝ f y v) • omega y u ∂μ) = 0 := by
  intro omega u v f hf hc hs
  have ho : ContDiffOn ℝ 1 omega (extChartAt I p).target :=
    (contDiffOn_metricFrameCoordinates_in_chart g X hframe horth p).of_le (by simp)
  have he := weak_directional_difference_of_contDiffOn (isOpen_extChartAt_target p)
    ((ho.clm_apply contDiffOn_const) : ContDiffOn ℝ 1 (fun y => omega y v) _)
    ((ho.clm_apply contDiffOn_const) : ContDiffOn ℝ 1 (fun y => omega y u) _)
    u v (h := fun _ => 0) (by
      intro x hx
      have hd := ho.differentiableOn_one.differentiableAt
        ((isOpen_extChartAt_target p).mem_nhds hx)
      rw [fderiv_clm_apply hd (differentiableAt_const v),
        fderiv_clm_apply hd (differentiableAt_const u)]
      have hh := metricFrameCoordinates_structure_equation g D X hframe horth hD p hx u v
      dsimp only at hh
      have hz (z : M) (a b : TangentSpace I z) : D.torsion z a b = 0 := by
        rw [hT]
        rfl
      rw [hz, map_zero] at hh
      simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] using hh) f hf hc hs (μ := μ)
  simpa only [smul_zero, integral_zero, neg_zero] using he

/-- Dimension at most one makes the original parallel metric coframe weakly
closed directly. This includes dimension zero and assumes no scalar inequality. -/
theorem metricFrameCoordinates_weak_closed_of_finrank_le_one
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (hdim : Module.finrank ℝ E ≤ 1) (p : M) :
    let omega := oneFormInExtChart
      (fun x => (metricFrameCoordinates g X hframe horth x).toContinuousLinearMap) p
    ∀ u v, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ (extChartAt I p).target →
      (∫ y, (fderiv ℝ f y u) • omega y v - (fderiv ℝ f y v) • omega y u ∂μ) = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact metricFrameCoordinates_weak_closed_of_torsion_eq_zero g D X hframe horth hD
    (D.torsion_eq_zero_of_finrank_le_one hdim) p

end DifferentialGeometry
