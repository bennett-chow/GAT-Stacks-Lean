/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGaussianParameters
import RicciFlow.Bamler.Structure.StrongSplittingGaussianMomentStep

/-! # Uniform higher Gaussian moments of strong splitting coordinates

This is the homogeneous all-radius formulation of Bamler III,
`Prop_properties_splitting_map`, `eq_yi_2m_bound`. At unit radius the error
is the literal source error. At general radius it has degree r^(2m).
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

/-- All required even moments are close to their actual Gaussian values,
with one positive epsilon-only threshold chosen before the flow and radius. -/
theorem IsStrongSplittingMap.gaussian_even_moment_error_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {z : M} {k m : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ strongSplittingGaussianThreshold ε)
    (hmp : (m : ℝ) ≤ ε⁻¹)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (i : Fin k) :
    |(∫ x, y i t x ^ (2 * m) ∂conjugateKernelMeasure S.base.metric K T z t) -
      (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m| ≤
      ε * r ^ (2 * m) := by
  let N := Nat.ceil ε⁻¹
  obtain ⟨_, η, hη, hηε, hdegree, hcap, hcoeff⟩ := strongSplittingGaussianThreshold_spec hε.1
  have hsmallη := hsmall.trans hcap
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ η := by
    have hh := hsmallη.trans (min_le_left _ _)
    linarith only [hh, hηsq, hη]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hδη.trans hηε))
      (sq_nonneg r)) T
  have hendT : splittingEnd T η r < T :=
    (splitting_time_order (T := T) hη hη1 hr).2
  have hbound : ∀ j ≤ N, ∀ s ∈ Icc (splittingStart T ε r) (splittingEnd T η r),
      |(∫ x, y i s x ^ (2 * j) ∂conjugateKernelMeasure S.base.metric K T z s) -
        (Nat.factorial (2 * j) : ℝ) / (Nat.factorial j : ℝ) * (T - s) ^ j| ≤
      strongSplittingGaussianErrorCoeff ε j * (η + Real.sqrt η) * r ^ (2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _ s hs
      let : IsProbabilityMeasure (conjugateKernelMeasure S.base.metric K T z s) :=
        hK.isProbabilityMeasure_conjugate (ha.trans (hstart.trans hs.1))
          (hs.2.trans hendT.le) hTb z
      simp [strongSplittingGaussianErrorCoeff]
    | succ j ih =>
      intro hj s hs
      have hjN : j ≤ N := (Nat.le_succ j).trans hj
      have hjR : (j : ℝ) ≤ N := by exact_mod_cast hjN
      have hdegreej : 4 * (j + 1 : ℝ) ≤ η⁻¹ := by
        change 4 * (N + 1 : ℝ) ≤ η⁻¹ at hdegree
        linarith only [hdegree, hjR]
      have hA : 0 ≤ strongSplittingGaussianErrorCoeff ε j * (η + Real.sqrt η) :=
        mul_nonneg (strongSplittingGaussianErrorCoeff_nonneg hε.1 j)
          (add_nonneg hη.le (Real.sqrt_nonneg _))
      have hh := hy.gaussian_even_moment_step_le hS hK hg ha hTb hflow hcarrier hδ hε hη
        hηε hr hsmallη hdegreej hA i (ih hjN) hs
      have hc := mul_le_mul_of_nonneg_left
        (gaussian_error_step_coefficient_le hε.1 hη.le hη1.le j)
        (pow_nonneg hr.le (2 * (j + 1)))
      exact hh.trans (hc.trans_eq (mul_comm _ _))
  have hmN : m ≤ N := by exact_mod_cast hmp.trans (Nat.le_ceil ε⁻¹)
  have htarget : t ∈ Icc (splittingStart T ε r) (splittingEnd T η r) :=
    ⟨ht.1, ht.2.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)⟩
  exact (hbound m hmN t htarget).trans
    (mul_le_mul_of_nonneg_right (hcoeff m hmN) (pow_nonneg hr.le _))

end RicciFlow.Bamler.Structure
