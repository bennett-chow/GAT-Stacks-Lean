/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientLp
import RicciFlow.MeasureTheory.Integral.PowerHolder

/-! # Natural moments of the actual strong-coordinate gradient energy

The squared gradient Lp estimate gives the corresponding nonnegative
natural moment bound, used for endpoint and mixed Hessian energies in
Bamler III `Prop_properties_splitting_map`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Natural moments of squared gradient energy on the original epsilon band.
The exponent bound is exactly the admissible range for the gradient L(2m) estimate. -/
theorem IsStrongSplittingMap.gradient_energy_moment_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε ^ 2 / 2) (hr : 0 < r)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hm : 1 ≤ m) (hmp : (2 * m : ℝ) ≤ ε⁻¹) (i : Fin k) :
    (∫ x, normGradSqFun (S.base.metric t) (y i t) x ^ m
      ∂conjugateKernelMeasure S.base.metric K T z t) ≤ (1 + δ) ^ m := by
  have hp : 1 ≤ (2 * m : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hlp := hy.gradient_lp_sq_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
    hδ hε hsmall hr ht ⟨hp, hmp⟩ i
  have hεsq : ε ^ 2 ≤ ε := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    refine ⟨?_, ?_⟩
    · exact (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T).trans ht.1
    · exact ht.2.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have hu : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
    ((hy.smooth i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨htδ, mem_univ x⟩))
  have hQ := (normGradSqFun_contMDiff (S.base.metric t) hu).continuous
  have hid := lpNorm_rpow_eq_integral_of_nonneg hQ.sqrt.aestronglyMeasurable
    (fun x => Real.sqrt_nonneg (normGradSqFun (S.base.metric t) (y i t) x))
    (show 0 < ((2 * m : ℕ) : ℝ) by exact_mod_cast (show 0 < 2 * m by omega))
    (μ := conjugateKernelMeasure S.base.metric K T z t)
  simp only [Real.rpow_natCast] at hid
  simp only [pow_mul, Real.sq_sqrt (normGradSqFun_nonneg (S.base.metric t) (y i t) _),
    Nat.cast_mul, Nat.cast_ofNat] at hid
  rw [← hid]
  exact pow_le_pow_left₀ (sq_nonneg _) hlp m

end RicciFlow.Bamler.Structure
