/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianSum
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianParameters

/-! # Summed real-power Hessian weights

Uniform smallness for all real coordinate and gradient exponents.
The radius factor is the homogeneous one; at unit radius this is the
exponential-weight clause of Bamler III, Proposition `Prop_properties_splitting_map`,
`eq_nab2_y_y_p_e_alph`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform smallness of the full three-coordinate Hessian sum. The threshold
is positive and depends only on dimension and epsilon. Every p,q in [0,epsilon
inverse] and every positive radius are covered. All alpha in [0,1/8] are covered
without an entropy lower bound. -/
theorem IsStrongSplittingMap.exponential_hessian_sum_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (p q : ℝ)
    (hp : p ∈ Icc (0 : ℝ) ε⁻¹) (hq : q ∈ Icc (0 : ℝ) ε⁻¹)
    (hsmall : δ ≤ strongSplittingExponentialHessianThreshold (Module.finrank ℝ E) ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      (∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)) *
        (∑ j : Fin k, Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ p) *
        (∑ l : Fin k, |y l t x| ^ q) *
        Real.exp (α * RicciFlow.Bamler.Entropy.kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      ε * r ^ q := by
  let d := Module.finrank ℝ E
  let n := Nat.ceil ε⁻¹
  have hspec := strongSplittingExponentialHessianThreshold_spec d hε.1
  have hdim := hsmall.trans hspec.2.1
  have hδone : δ < 1 := hdim.trans_lt (weakSplittingDimensionThreshold_spec d).2
  have hw : IsWeaklySplit S.base.metric K T δ r z (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hδone hr⟩
  have hk : k ≤ d := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hn : ε⁻¹ ≤ (n : ℝ) + 1 := (Nat.le_ceil ε⁻¹).trans (by linarith)
  have hsum := hy.combined_rpow_exp_hessian_sum_energy_le hS hK hg ha hTb hflow hcarrier
    hδ hε hr n p q ⟨hp.1, hp.2.trans hn⟩ ⟨hq.1, hq.2.trans hn⟩
    (hsmall.trans hspec.2.2.1) hα
  have hcube := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_le.mpr hk) 3
  have herr := hspec.2.2.2 δ ⟨hδ, hsmall⟩
  apply hsum.trans
  calc
    _ ≤ (d : ℝ) ^ 3 * r ^ q *
        (Real.sqrt (strongSplittingExponentialHessianBound d ε n) *
        Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
          Real.sqrt ((128 * (n + 1 : ℝ) * (2 * n + 3) / ε) *
            (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcube (Real.rpow_nonneg hr.le _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = strongSplittingExponentialHessianError d ε δ * r ^ q := by
      unfold strongSplittingExponentialHessianError
      dsimp only [n]
      ring
    _ ≤ ε * r ^ q := mul_le_mul_of_nonneg_right herr (Real.rpow_nonneg hr.le _)

end RicciFlow.Bamler.Structure
