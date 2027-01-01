/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingDiagonalWeightedHessian
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Analysis.Heat.Evolving.WeightedEnergyInterpolation

/-! # Actual exponentially weighted Hessian smallness without entropy inputs

The doubled exponential Hessian bound is uniform in the splitting error.
Original-spacetime Cauchy--Schwarz and the actual unweighted Hessian estimate
therefore give a bound tending to zero. This is the two-coordinate Jacobian
source needed after Bamler III arXiv:2009.03243v2,
`eq_square_omega_Kato_Lp_bound`. The source, potential, kernel and band are
original; no weighted energy estimate is a supplied premise.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual exponentially weighted Hessian energy is integrable and
bounded by an explicit multiple of the square root of the splitting error. -/
theorem IsStrongSplittingMap.exp_hessian_energy_integrable_and_le_sqrt_error
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 4)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) (i : Fin k) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let H := fun t x => normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (y i t) x)
    let w := fun t x => Real.exp (α * kernelPotential S.base.metric K t T p x)
    let C := Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
      (1 + 6 * (Module.finrank ℝ E : ℝ) / (min ε (1 / 4)) ^ 2)
    IntegrableOn (fun t => ∫ x, H t x * w t x ∂ν t)
      (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
        ∫ x, H t x * w t x ∂ν t) ≤ Real.sqrt (2 * δ / ε) * Real.sqrt C := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let C := Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
    (1 + 6 * (Module.finrank ℝ E : ℝ) / (min ε (1 / 4)) ^ 2)
  have hη0 : 0 < min ε (1 / 4) := lt_min hε.1 (by norm_num)
  have hηsq : (min ε (1 / 4)) ^ 2 ≤ ε := by
    have hη1 : min ε (1 / 4) ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hh := mul_nonneg hη0.le (sub_nonneg.mpr hη1)
    nlinarith only [hh, min_le_left ε (1 / 4)]
  have hδε2 : δ ≤ ε / 2 := by linarith only [hsmall, hηsq]
  have hδε : δ ≤ ε := by linarith only [hδε2, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have hordδ := splitting_time_order (T := T) hδ hδ1 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHi := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
    hmetric (hS.smoothMetric.metricTensor_cont.mono (htime.trans hcarrier)) (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) := by
    have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (prod_mono (show Icc s d ⊆ Ico a T from
        fun t ht => ⟨(htime ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
    exact Real.continuous_exp.comp_continuousOn (hf.const_mul α)
  have hcs := weighted_product_time_integrable_and_le_sqrt_energies hK hg
    (ha.trans hstart) horder.1.le horder.2 hTb p H w hHi hw
    (fun _ _ _ => normSq0S_nonneg _ _ _ _)
    (fun _ _ _ => (Real.exp_pos _).le)
  have h0 := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb
    (fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2.trans hordδ.2⟩)
    (fun t ht => hcarrier ⟨ha.trans ht.1, ht.2.trans hordδ.2.le⟩)
    hδ hε hδε2 hr i
  have hhigh := hy.diagonal_gradient_exp_hessian_energy_le hS hK hg ha hTb
    hflow hcarrier hδ hε hr 0 (by simpa using hsmall)
    (by constructor <;> linarith only [hα.1, hα.2] : 2 * α ∈ Icc (0 : ℝ) (1 / 4)) i
  have hw2 (t : ℝ) (x : M) : w t x ^ 2 =
      Real.exp (2 * α * kernelPotential g K t T p x) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hhigh' : (∫ t in s..d, ∫ x, H t x * w t x ^ 2 ∂ν t) ≤ C := by
    convert hhigh using 1 <;>
      simp only [H, w, C, s, d, g, ν, hw2, pow_zero, mul_one,
        Nat.cast_zero, zero_add, pow_one, one_div]
    ring
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  exact mul_le_mul (Real.sqrt_le_sqrt h0) (Real.sqrt_le_sqrt hhigh')
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end RicciFlow.Bamler.Structure
