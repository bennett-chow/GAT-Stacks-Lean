/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTransport
import RicciFlow.Geometry.Operator.PlaneComposition
import RicciFlow.Geometry.Operator.WeightedDivergence
import RicciFlow.Analysis.Integration.CoefficientBudget
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.LinearCombination

/-!
# Actual Gaussian source residuals from three calibration errors

The actual continuity residual is computed from smooth manifold coordinates
and a smooth field. Its space-time integral is controlled by three explicit
coordinate and score errors, with genuine residual and flux integrability.
The profile bounds are supplied by GaussianTransport; the singular-flow
calibration estimates producing small errors remain separate obligations.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual residual equals the three coordinate and score defects. -/
theorem continuityResidual_gaussianPlaneProfile_comp
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ, ℝ) ∞ Y)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (s : ℝ) (x : M) :
    continuityResidual g m v (fun t y => gaussianPlaneProfile a b t (X y, Y y)) s x =
      deriv (fun u => gaussianPlaneProfile a b s (u, Y x)) (X x) *
        (mvfderiv I X x (v x) - 1) +
      deriv (fun u => gaussianPlaneProfile a b s (X x, u)) (Y x) *
        mvfderiv I Y x (v x) +
      gaussianPlaneProfile a b s (X x, Y x) *
        (weightedDivergence g m v x + X x / 2) := by
  have hF : ContDiff ℝ ∞ (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).comp (contDiff_const.prodMk contDiff_id)
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => gaussianPlaneProfile a b s (X y, Y y)) :=
    hF.contMDiff.comp (hX.prodMk_space hY)
  rw [continuityResidual, weightedDivergence_smul g m
    (hw.mdifferentiable (by simp) x) v.mdifferentiableAt,
    mvfderiv_plane_comp_apply (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x) (hF.differentiable (by simp) _) (v x)]
  have ht := time_transport_gaussianPlaneProfile (b := b)
    (ha.differentiable (by simp)) s (X x, Y x)
  linear_combination ht
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Actual source residual and flux are integrable with an explicit L1 error budget. -/
theorem gaussianProfile_residual_budget
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ, ℝ) ∞ Y)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (μ : Measure M) [IsFiniteMeasure μ]
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    {K : Set ℝ} (hτ : ∀ᵐ s ∂τ, s ∈ K) {C : ℝ}
    (hbound : ∀ s ∈ K, ∀ z : ℝ × ℝ,
      |gaussianPlaneProfile a b s z| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (u,z.2)) z.1| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (z.1,u)) z.2| ≤ C ∧
      |deriv (fun t => gaussianPlaneProfile a b t z) s| ≤ C)
    (he₁ : Integrable (fun x => mvfderiv I X x (v x) - 1) μ)
    (he₂ : Integrable (fun x => mvfderiv I Y x (v x)) μ)
    (he₃ : Integrable (fun x => weightedDivergence g m v x + X x / 2) μ) :
    let w := fun s x => gaussianPlaneProfile a b s (X x, Y x)
    Integrable (fun p : ℝ × M => continuityResidual g m v w p.1 p.2) (τ.prod μ) ∧
    (∫ p : ℝ × M, |continuityResidual g m v w p.1 p.2| ∂τ.prod μ) ≤
      τ.real Set.univ * C *
        ((∫ x, |mvfderiv I X x (v x) - 1| ∂μ) +
          (∫ x, |mvfderiv I Y x (v x)| ∂μ) +
          (∫ x, |weightedDivergence g m v x + X x / 2| ∂μ)) ∧
    Integrable (fun p : ℝ × M =>
      weightedDivergence g m (w p.1 • (v : (x : M) → TangentSpace I x)) p.2)
      (τ.prod μ) := by
  dsimp only
  have hmap : Measurable (fun p : ℝ × M => (p.1, (X p.2, Y p.2))) :=
    measurable_fst.prodMk ((hX.continuous.measurable.prodMk hY.continuous.measurable).comp
      measurable_snd)
  have hc₁ := (contDiff_gaussianPlaneProfile_dx ha hb).continuous.measurable.comp hmap
  have hc₂ := (contDiff_gaussianPlaneProfile_dy ha hb).continuous.measurable.comp hmap
  have hc₃ := (contDiff_gaussianPlaneProfile ha hb).continuous.measurable.comp hmap
  have ht : ∀ᵐ p : ℝ × M ∂τ.prod μ, p.1 ∈ K :=
    Measure.quasiMeasurePreserving_fst.ae hτ
  have hi := integrable_three_terms_and_integral_abs_le
    hc₁.aestronglyMeasurable hc₂.aestronglyMeasurable hc₃.aestronglyMeasurable
    (he₁.comp_snd τ) (he₂.comp_snd τ) (he₃.comp_snd τ)
    (ht.mono fun p hp => (hbound p.1 hp (X p.2, Y p.2)).2.1)
    (ht.mono fun p hp => (hbound p.1 hp (X p.2, Y p.2)).2.2.1)
    (ht.mono fun p hp => (hbound p.1 hp (X p.2, Y p.2)).1)
  have hR : Integrable (fun p : ℝ × M =>
      continuityResidual g m v (fun s x => gaussianPlaneProfile a b s (X x,Y x))
        p.1 p.2) (τ.prod μ) := by
    simp_rw [continuityResidual_gaussianPlaneProfile_comp g m v hX hY ha hb]
    exact hi.1
  refine ⟨hR, ?_, ?_⟩
  · have hint : ∀ (f : M → ℝ), Integrable f μ →
        (∫ p : ℝ × M, |f p.2| ∂τ.prod μ) =
          τ.real Set.univ * ∫ x, |f x| ∂μ := by
      intro f hf
      rw [integral_prod _ (by simpa only [Real.norm_eq_abs] using (hf.comp_snd τ).norm)]
      simpa only [smul_eq_mul] using (integral_const (μ := τ) (∫ x, |f x| ∂μ))
    simp_rw [continuityResidual_gaussianPlaneProfile_comp g m v hX hY ha hb]
    have hbnd := hi.2
    rw [hint _ he₁, hint _ he₂, hint _ he₃] at hbnd
    simp only [Function.comp_apply] at hbnd
    convert hbnd using 1
    ring
  · have hdtm : Measurable (fun p : ℝ × M =>
        deriv (fun s => gaussianPlaneProfile a b s (X p.2,Y p.2)) p.1) := by
      simp_rw [deriv_time_gaussianPlaneProfile (ha.differentiable (by simp))]
      exact ((contDiff_gaussianPlaneProfile
        (contDiff_infty_iff_deriv.mp ha).2 hb).continuous.measurable.comp hmap).neg
    have hdti : Integrable (fun p : ℝ × M =>
        deriv (fun s => gaussianPlaneProfile a b s (X p.2,Y p.2)) p.1) (τ.prod μ) := by
      apply (integrable_const C).mono' hdtm.aestronglyMeasurable
      exact ht.mono fun p hp => (hbound p.1 hp (X p.2, Y p.2)).2.2.2
    have hh : Integrable (fun p : ℝ × M =>
        continuityResidual g m v (fun s x => gaussianPlaneProfile a b s (X x,Y x))
          p.1 p.2 - deriv (fun s => gaussianPlaneProfile a b s (X p.2,Y p.2)) p.1)
        (τ.prod μ) := hR.sub hdti
    simpa only [continuityResidual, add_sub_cancel_left] using hh
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Probability-space L2 calibration errors bound the actual spacetime residual. -/
theorem gaussianProfile_residual_budget_L2
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ, ℝ) ∞ Y)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (μ : Measure M) [IsProbabilityMeasure μ]
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    {K : Set ℝ} (hτ : ∀ᵐ s ∂τ, s ∈ K) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s ∈ K, ∀ z : ℝ × ℝ,
      |gaussianPlaneProfile a b s z| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (u,z.2)) z.1| ≤ C ∧
      |deriv (fun u => gaussianPlaneProfile a b s (z.1,u)) z.2| ≤ C ∧
      |deriv (fun t => gaussianPlaneProfile a b t z) s| ≤ C)
    (he₁ : MemLp (fun x => mvfderiv I X x (v x) - 1) 2 μ)
    (he₂ : MemLp (fun x => mvfderiv I Y x (v x)) 2 μ)
    (he₃ : MemLp (fun x => weightedDivergence g m v x + X x / 2) 2 μ) :
    let w := fun s x => gaussianPlaneProfile a b s (X x, Y x)
    Integrable (fun p : ℝ × M => continuityResidual g m v w p.1 p.2) (τ.prod μ) ∧
    (∫ p : ℝ × M, |continuityResidual g m v w p.1 p.2| ∂τ.prod μ) ≤
      τ.real Set.univ * C *
        (Real.sqrt (∫ x, (mvfderiv I X x (v x) - 1) ^ 2 ∂μ) +
          Real.sqrt (∫ x, (mvfderiv I Y x (v x)) ^ 2 ∂μ) +
          Real.sqrt (∫ x, (weightedDivergence g m v x + X x / 2) ^ 2 ∂μ)) ∧
    Integrable (fun p : ℝ × M =>
      weightedDivergence g m (w p.1 • (v : (x : M) → TangentSpace I x)) p.2)
      (τ.prod μ) := by
  obtain ⟨hR, hbnd, hflux⟩ := gaussianProfile_residual_budget g m v hX hY ha hb μ τ hτ hbound
    (he₁.integrable (by norm_num)) (he₂.integrable (by norm_num))
    (he₃.integrable (by norm_num))
  refine ⟨hR, hbnd.trans ?_, hflux⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hC)
  exact add_le_add
    (add_le_add (integral_abs_le_sqrt_integral_sq he₁) (integral_abs_le_sqrt_integral_sq he₂))
    (integral_abs_le_sqrt_integral_sq he₃)
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Metric duality identifies the actual gradient-source residual with the Gram and score errors. -/
theorem continuityResidual_gaussianPlaneProfile_gradient
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff I 𝓘(ℝ, ℝ) ∞ Y)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (s : ℝ) (x : M) (hv : v x = gradientFun g X x) :
    continuityResidual g m v (fun t y => gaussianPlaneProfile a b t (X y, Y y)) s x =
      deriv (fun u => gaussianPlaneProfile a b s (u, Y x)) (X x) *
        (g.inner x (v x) (v x) - 1) +
      deriv (fun u => gaussianPlaneProfile a b s (X x, u)) (Y x) *
        g.inner x (v x) (gradientFun g Y x) +
      gaussianPlaneProfile a b s (X x, Y x) *
        (weightedDivergence g m v x + X x / 2) := by
  rw [continuityResidual_gaussianPlaneProfile_comp g m v hX hY ha hb]
  have hx : mvfderiv I X x (v x) = g.inner x (v x) (v x) := by
    rw [← inner_gradientFun, ← hv]
  have hy : mvfderiv I Y x (v x) = g.inner x (v x) (gradientFun g Y x) := by
    rw [← inner_gradientFun, g.symm]
  rw [hx,hy]
end AnalyticMMP.TerminalMetric

