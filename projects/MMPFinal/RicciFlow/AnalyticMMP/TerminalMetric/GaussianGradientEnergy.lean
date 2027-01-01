/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.PlaneGradientEnergy
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTransport

/-!
# Uniform full gradient energy for Gaussian profiles

A single constant is chosen from the compact profiles and translation
set before the measuring metric, measure and source coordinates.
It controls the full profile gradient by the two coordinate energies,
which remain explicit geometric input requirements.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- A profile-only constant controls full gradient energy on a fixed translation set. -/
theorem exists_uniform_gaussianProfile_gradient_energy_bound
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric I M) (μ : Measure M) (X Y : C^∞⟮I, M; ℝ⟯),
      Integrable (fun x => g.inner x (gradientFun g X x) (gradientFun g X x)) μ →
      Integrable (fun x => g.inner x (gradientFun g Y x) (gradientFun g Y x)) μ →
      ∀ s ∈ K,
      Integrable (fun x => g.inner x
        (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x)
        (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x)) μ ∧
      (∫ x, g.inner x
        (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x)
        (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x) ∂μ) ≤
      C * ((∫ x, g.inner x (gradientFun g X x) (gradientFun g X x) ∂μ) +
        (∫ x, g.inner x (gradientFun g Y x) (gradientFun g Y x) ∂μ)) := by
  obtain ⟨A, _, hA⟩ := exists_uniform_bound_gaussianPlaneProfile_firstDerivatives
    ha hb hca hcb hK
  refine ⟨2 * A ^ 2, mul_nonneg (by norm_num) (sq_nonneg A), ?_⟩
  intro g μ X Y hXe hYe s hs
  have hF : ContDiff ℝ ∞ (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).comp (contDiff_const.prodMk contDiff_id)
  have ht := integrable_planeProfile_gradient_energy g μ X Y hF
    (fun x => (hA s hs (X x, Y x)).2.1)
    (fun x => (hA s hs (X x, Y x)).2.2.1) hXe hYe
  refine ⟨ht.1, ht.2.trans_eq ?_⟩
  ring
end AnalyticMMP.TerminalMetric
