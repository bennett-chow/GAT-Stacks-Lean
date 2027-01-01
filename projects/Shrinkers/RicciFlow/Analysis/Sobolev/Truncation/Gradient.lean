/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Truncation.Basic
import RicciFlow.Analysis.Manifold.AbsoluteValueEnergy
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Actual gradients of level truncations -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At simultaneous differentiability points the clipped gradient is the original
gradient in the open layer, and zero on both plateaus and threshold faces. -/
theorem gradientFun_levelTruncation (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {a b : ℝ} (hab : a ≤ b) {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (ht : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => levelTruncation a b (f y)) x) :
    gradientFun g (fun y => levelTruncation a b (f y)) x =
      if a < f x ∧ f x < b then gradientFun g f x else 0 := by
  split_ifs with h
  · have he : (fun y => levelTruncation a b (f y)) =ᶠ[𝓝 x] (fun y => f y - a) := by
      filter_upwards [hf.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)] with y hy
      simp only [levelTruncation, max_eq_left (sub_nonneg.mpr hy.1.le),
        min_eq_left (sub_le_sub_right hy.2.le a)]
    have hg : gradientFun g (fun y => levelTruncation a b (f y)) x =
        gradientFun g (fun y => f y - a) x := by
      unfold gradientFun mvfderiv
      rw [he.mfderiv_eq]
      rfl
    rw [hg, gradientFun_sub g hf mdifferentiableAt_const, gradientFun_const, sub_zero]
  · by_cases hlo : f x ≤ a
    · apply gradientFun_eq_zero_of_isLocalMin g _ ht
      apply Eventually.of_forall
      intro y
      change levelTruncation a b (f x) ≤ levelTruncation a b (f y)
      rw [(levelTruncation_plateaus hab (f x)).1 hlo]
      exact (levelTruncation_bounds hab (f y)).1
    · have hhi : b ≤ f x := by
        by_contra hn
        exact h ⟨lt_of_not_ge hlo, lt_of_not_ge hn⟩
      apply gradientFun_eq_zero_of_isLocalMax g _ ht
      apply Eventually.of_forall
      intro y
      change levelTruncation a b (f y) ≤ levelTruncation a b (f x)
      rw [(levelTruncation_plateaus hab (f x)).2 hhi]
      exact (levelTruncation_bounds hab (f y)).2

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact actual-gradient formula for locally Lipschitz level truncations
holds almost everywhere for the original Riemannian volume. -/
theorem ae_gradientFun_levelTruncation [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      gradientFun g (fun y => levelTruncation a b (f y)) x =
        if a < f x ∧ f x < b then gradientFun g f x else 0 := by
  have ht (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => levelTruncation a b (f y)) ∘ (extChartAt I α).symm) :=
    locallyLipschitzOn_levelTruncation (hf α) a b
  filter_upwards [Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hf,
    Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g ht]
      with x hx ht
  exact gradientFun_levelTruncation g hab hx ht

/-- The truncation energy is precisely the original energy restricted to the
open level layer. Threshold faces contribute zero to the truncation energy. -/
theorem ae_energy_levelTruncation [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    {a b : ℝ} (hab : a ≤ b) :
    (fun x => normGradSqFun g (fun y => levelTruncation a b (f y)) x) =ᵐ[
      riemannianVolumeMeasure I M g]
      {x | a < f x ∧ f x < b}.indicator (normGradSqFun g f) := by
  filter_upwards [ae_gradientFun_levelTruncation g hf hab] with x hx
  change g.inner x (gradientFun g (fun y => levelTruncation a b (f y)) x)
    (gradientFun g (fun y => levelTruncation a b (f y)) x) = _
  rw [hx]
  by_cases h : a < f x ∧ f x < b
  · simp only [Set.indicator, mem_ofPred_eq, h]
    rfl
  · simp [h]

end RicciFlow.Analysis.Sobolev
