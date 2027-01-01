/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity

/-! # Summed unweighted Hessian energies of strong splitting maps -/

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

/-- The actual integral of the sum of squared Hessians is controlled
by the number of coordinates, with no additional integrability inputs. -/
theorem IsStrongSplittingMap.hessian_sum_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2) (hr : 0 < r) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      ∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (k : ℝ) * (2 * δ / ε) := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let H := fun (i : Fin k) t x => normSq0S (S.base.metric t) x 2
    (hessTensorAt (S.base.metric t) (y i t) x)
  have hδε' : δ ≤ ε := by linarith only [hδε, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε') (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε' (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsd : s < d := horder.1
  have hdT : d < T := horder.2
  have has : a ≤ s := ha.trans hstart
  have hcarrier' : Icc s d ⊆ J.carrier := hsub.trans hcarrier
  have hy' := hy.mono hδ hδε'
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHc (i : Fin k) : ContinuousOn (Function.uncurry (H i)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn S.base.metric (uniqueDiffOn_Icc hsd)
      hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier') (y i) (hy'.smooth i)
  have hspace (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) : Integrable (H i t) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp ((hHc i).uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htimeInt (i : Fin k) : IntervalIntegrable (fun t => ∫ x, H i t x ∂ν t) volume s d :=
    (hessian_energy_continuousOn S hS hK hg has hsd hdT hTb hcarrier' p (y i)
      (hy'.smooth i)).intervalIntegrable_of_Icc hsd.le
  change (∫ t in s..d, ∫ x, ∑ i : Fin k, H i t x ∂ν t) ≤ _
  calc
    _ = ∫ t in s..d, ∑ i : Fin k, ∫ x, H i t x ∂ν t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hsd.le
      intro t ht
      exact integral_finsetSum Finset.univ (fun i _ => hspace i t (Ioo_subset_Icc_self ht))
    _ = ∑ i : Fin k, ∫ t in s..d, ∫ x, H i t x ∂ν t :=
      intervalIntegral.integral_finsetSum (fun i _ => htimeInt i)
    _ ≤ ∑ _i : Fin k, 2 * δ / ε := Finset.sum_le_sum (fun i _ =>
      hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier hδ hε hδε hr i)
    _ = (k : ℝ) * (2 * δ / ε) := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

/-- A dimension-only threshold for the zero-power clause of the
strong-coordinate Hessian estimate. -/
def strongSplittingHessianThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  min (weakSplittingDimensionThreshold n) (min (ε / 2) (ε ^ 2 / (2 * (max 1 (n : ℝ)) ^ 3)))

theorem strongSplittingHessianThreshold_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < strongSplittingHessianThreshold n ε ∧
      strongSplittingHessianThreshold n ε ≤ weakSplittingDimensionThreshold n ∧
      strongSplittingHessianThreshold n ε ≤ ε / 2 ∧
      strongSplittingHessianThreshold n ε ≤ ε ^ 2 / (2 * (max 1 (n : ℝ)) ^ 3) := by
  unfold strongSplittingHessianThreshold
  refine ⟨lt_min (weakSplittingDimensionThreshold_spec n).1 (lt_min (by positivity)
    (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The source's two zero-power sums each contribute `k`. After the
uniform dimensional threshold, their product times the actual summed
Hessian energy is at most epsilon. This is the literal unit-radius
p=q=alpha=0 clause and its explicitly scale-invariant extension. -/
theorem IsStrongSplittingMap.hessian_zero_power_energy_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ strongSplittingHessianThreshold (Module.finrank ℝ E) ε) :
    (k : ℝ) ^ 2 *
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
        ∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε := by
  let n := Module.finrank ℝ E
  let N : ℝ := max 1 (n : ℝ)
  have hεpos : 0 < ε := hε.1
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hspec := strongSplittingHessianThreshold_spec n hε.1
  have hdim := hsmall.trans hspec.2.1
  have hδε := hsmall.trans hspec.2.2.1
  have hδone : δ < 1 := hdim.trans_lt (weakSplittingDimensionThreshold_spec n).2
  have hw : IsWeaklySplit S.base.metric K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hy.isWeakSplittingMap hδ hδone hr⟩
  have hk : k ≤ n := by
    exact_mod_cast hw.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hkR : (k : ℝ) ≤ N := (Nat.cast_le.mpr hk).trans (le_max_right _ _)
  have hcube := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hkR 3
  have hcap := (le_div_iff₀ (by positivity : 0 < 2 * N ^ 3)).mp
    (hsmall.trans hspec.2.2.2)
  have hratio : (2 * δ * N ^ 3) / ε ≤ ε :=
    (div_le_iff₀ hε.1).mpr (by nlinarith only [hcap])
  have hsum := hy.hessian_sum_energy_le hS hK hg ha hTb hflow hcarrier hδ hε hδε hr
  calc
    _ ≤ (k : ℝ) ^ 2 * ((k : ℝ) * (2 * δ / ε)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = 2 * δ * (k : ℝ) ^ 3 / ε := by ring
    _ ≤ 2 * δ * N ^ 3 / ε := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcube (by positivity)) hε.1.le
    _ ≤ ε := hratio

end RicciFlow.Bamler.Structure
