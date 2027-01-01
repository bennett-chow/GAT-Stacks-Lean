/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transport residuals under fixed-source capacity cutoffs

A given smooth sequence of cutoffs converging to one almost everywhere and
having vanishing Dirichlet energy preserves weighted divergence and the actual
continuity residual in L1. The latter uses an explicit integrable flux and a
bounded profile on the finite time measure. Existence of such cutoffs is not
asserted, and no uniform estimate across a degenerating sequence is assumed.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Vanishing Dirichlet energy removes the directional derivative in L1. -/
theorem tendsto_integral_abs_directionalDerivative_of_energy
    (g : SmoothRiemannianMetric I M) (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (μ : Measure M) [IsProbabilityMeasure μ]
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j =>
      ∫ x, g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ)
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2) :
    Tendsto (fun j => ∫ x, |mvfderiv I (χ j) x (v x)| ∂μ) atTop (𝓝 0) := by
  have hb := fun j =>
    integral_abs_directionalDerivative_le_sqrt_energy g (χ j) v μ (he j) hC hv
  have hl := (Real.continuous_sqrt.continuousAt.tendsto.comp he0).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hl)
  · intro j
    exact integral_nonneg (fun x => abs_nonneg _)
  · intro j
    exact (hb j).2

/-- Fixed-source capacity cutoffs preserve integrable weighted divergence in L1. -/
theorem tendsto_integral_abs_weightedDivergence_cutoff_sub
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (μ : Measure M) [IsProbabilityMeasure μ]
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j =>
      ∫ x, g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ)
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v) μ) :
    (∀ j, Integrable
      (fun x => weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x) μ) ∧
    Tendsto (fun j => ∫ x,
      |weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x| ∂μ) atTop (𝓝 0) := by
  have hd := fun j => (integral_abs_directionalDerivative_le_sqrt_energy
    g (χ j) v μ (he j) hC hv).1
  have hd0 := tendsto_integral_abs_directionalDerivative_of_energy g χ v μ he he0 hC hv
  have ha := tendsto_integral_abs_affine_cutoff_error hdiv
    (aestronglyMeasurable_const (b := (1 : ℝ)))
    (Filter.Eventually.of_forall fun _ => (show |(1 : ℝ)| ≤ 1 by norm_num))
    (fun j => (χ j).contMDiff.continuous.measurable) hχ0 hχ1 hlim hd hd0
  have hid : ∀ j x,
      weightedDivergence g m (multiplySmoothVectorField (χ j) v) x -
        weightedDivergence g m v x =
      (χ j x - 1) * weightedDivergence g m v x +
        1 * mvfderiv I (χ j) x (v x) := by
    intro j x
    rw [weightedDivergence_multiplySmoothVectorField]
    ring
  simp_rw [hid]
  exact ha

/-- Fixed-source capacity cutoffs preserve the actual spacetime residual in L1. -/
theorem tendsto_integral_abs_continuityResidual_cutoff_sub
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (μ : Measure M) [IsProbabilityMeasure μ]
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) μ)
    (he0 : Tendsto (fun j =>
      ∫ x, g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂μ)
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2))
    {W : ℝ} (hρW : ∀ᵐ p ∂τ.prod μ, |ρ p.1 p.2| ≤ W)
    (hflux : Integrable (fun p : ℝ × M =>
      weightedDivergence g m (ρ p.1 • (v : (y : M) → TangentSpace I y)) p.2)
      (τ.prod μ)) :
    (∀ j, Integrable (fun p : ℝ × M =>
      continuityResidual g m (multiplySmoothVectorField (χ j) v) ρ p.1 p.2 -
        continuityResidual g m v ρ p.1 p.2) (τ.prod μ)) ∧
    Tendsto (fun j => ∫ p, |continuityResidual g m
      (multiplySmoothVectorField (χ j) v) ρ p.1 p.2 -
        continuityResidual g m v ρ p.1 p.2| ∂τ.prod μ) atTop (𝓝 0) := by
  have hd := fun j => (integral_abs_directionalDerivative_le_sqrt_energy
    g (χ j) v μ (he j) hC hv).1
  have hd0 := tendsto_integral_abs_directionalDerivative_of_energy g χ v μ he he0 hC hv
  have hdprod : ∀ j, Integrable
      (fun p : ℝ × M => mvfderiv I (χ j) p.2 (v p.2)) (τ.prod μ) :=
    fun j => (hd j).comp_snd τ
  have hdprod0 : Tendsto (fun j => ∫ p : ℝ × M,
      |mvfderiv I (χ j) p.2 (v p.2)| ∂τ.prod μ) atTop (𝓝 0) := by
    have hid : ∀ j, (∫ p : ℝ × M, |mvfderiv I (χ j) p.2 (v p.2)| ∂τ.prod μ) =
        τ.real Set.univ * ∫ x, |mvfderiv I (χ j) x (v x)| ∂μ := by
      intro j
      rw [integral_prod _ (by simpa only [Real.norm_eq_abs] using (hdprod j).norm)]
      simpa only [smul_eq_mul] using
        (integral_const (μ := τ) (∫ x, |mvfderiv I (χ j) x (v x)| ∂μ))
    simp_rw [hid]
    simpa using hd0.const_mul (τ.real Set.univ)
  have hlimp := (Measure.quasiMeasurePreserving_snd (μ := τ)).ae hlim
  have ha := tendsto_integral_abs_affine_cutoff_error hflux
    hρ.continuous.measurable.aestronglyMeasurable hρW
    (fun j => (χ j).contMDiff.continuous.measurable.comp measurable_snd)
    (fun j p => hχ0 j p.2) (fun j p => hχ1 j p.2) hlimp hdprod hdprod0
  have hid : ∀ j (p : ℝ × M),
      continuityResidual g m (multiplySmoothVectorField (χ j) v) ρ p.1 p.2 -
        continuityResidual g m v ρ p.1 p.2 =
      (χ j p.2 - 1) *
        weightedDivergence g m (ρ p.1 • (v : (y : M) → TangentSpace I y)) p.2 +
        ρ p.1 p.2 * mvfderiv I (χ j) p.2 (v p.2) := by
    intro j p
    rw [continuityResidual_multiplySmoothVectorField g m (χ j) v hρ]
    ring
  simp_rw [hid]
  exact ha
end DifferentialGeometry.Geometry.Operator

