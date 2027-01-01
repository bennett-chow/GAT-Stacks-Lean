/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGramWeighted
import RicciFlow.Bamler.Structure.StrongSplittingGaussianMoments
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessian

/-! # Uniform quantitative properties of strong splitting maps

The three clauses of Bamler III `Prop_properties_splitting_map`, for target
tolerances in (0,1), with one dimension/epsilon-only tolerance. Gaussian and
Hessian errors retain their homogeneous radius factors, giving the literal
source inequalities at unit radius. No entropy lower bound is needed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

/-- A single tolerance for all three strong-splitting property families. -/
def strongSplittingPropertiesTolerance (d : ℕ) (ε : ℝ) : ℝ :=
  min (strongSplittingWeightedGramTolerance d ε)
    (min (strongSplittingExponentialHessianThreshold d ε) (strongSplittingGaussianThreshold ε))

theorem strongSplittingPropertiesTolerance_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < strongSplittingPropertiesTolerance d ε :=
  lt_min (strongSplittingWeightedGramTolerance_pos d hε)
    (lt_min (strongSplittingExponentialHessianThreshold_spec d hε).1
      (strongSplittingGaussianThreshold_spec hε).1)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted Gram errors, Gaussian even moments and the full weighted Hessian
sum hold simultaneously, with one tolerance chosen before all geometric data. -/
theorem IsStrongSplittingMap.quantitative_properties
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ strongSplittingPropertiesTolerance (Module.finrank ℝ E) ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) :
    (∀ (i j : Fin k) (t : ℝ), t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
      ∀ p ∈ Icc (1 : ℝ) ε⁻¹,
      (∫ x, |(S.base.metric t).inner x
        (gradientFun (S.base.metric t) (y i t) x)
        (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)| ^ p *
        Real.exp (α * kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤ ε) ∧
    (∀ (i : Fin k) (t : ℝ), t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
      ∀ m : ℕ, (m : ℝ) ≤ ε⁻¹ →
      |(∫ x, y i t x ^ (2 * m) ∂conjugateKernelMeasure S.base.metric K T z t) -
        (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m| ≤
        ε * r ^ (2 * m)) ∧
    (∀ p ∈ Icc (0 : ℝ) ε⁻¹, ∀ q ∈ Icc (0 : ℝ) ε⁻¹,
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
        (∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)) *
          (∑ j : Fin k, Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ p) *
          (∑ l : Fin k, |y l t x| ^ q) *
          Real.exp (α * kernelPotential S.base.metric K t T z x)
          ∂conjugateKernelMeasure S.base.metric K T z t) ≤ ε * r ^ q) := by
  have hGram := hsmall.trans (min_le_left _ _)
  have hHessian := (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hGaussian := (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    (Ioo_subset_Ioo ha le_rfl).trans hflow
  have hcarrierδ : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier := by
    intro t ht
    apply hcarrier
    refine ⟨ha.trans ht.1, ht.2.trans ?_⟩
    exact sub_le_self _ (mul_nonneg hδ.le (sq_nonneg r))
  refine ⟨?_, ?_, ?_⟩
  · intro i j t ht p hp
    exact hy.gram_rpow_exp_integral_small hS hK hg ha hTb hflow hcarrier hδ hε hGram hr
      ht hp ⟨hα.1, by linarith only [hα.2]⟩ i j
  · intro i t ht m hm
    exact hy.gaussian_even_moment_error_small hS hK hg ha hTb hflowδ hcarrierδ hδ hε hr
      hGaussian hm ht i
  · intro p hp q hq
    exact hy.exponential_hessian_sum_energy_small hS hK hg ha hTb hflow hcarrier hδ hε hr
      p q hp hq hHessian hα

end RicciFlow.Bamler.Structure
