/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialTimeBound
import RicciFlow.Bamler.Structure.SelfsimilarPotentialTime
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateSquareTime
import RicciFlow.Bamler.Structure.AlmostRadialTimeParameters

/-! # The fourth almost-radial inequality at exponent zero

The actual potential-time and coordinate-square time estimates combine
on the original closed band. The threshold depends only on dimension and
tolerance; no entropy bound or positive-dimension assumption is required.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual radial time error has the explicit dimension-only r² coefficient. -/
theorem IsStrongSplittingMap.almostRadial_time_defect_quantitative_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hcap : δ ≤ (min ε (1 / 2)) ^ 2 / 32)
    (hdim : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E)) :
    let F := fun t => ∫ x,
      |deriv (fun s => almostRadialPotential S.base.metric K T r p y s x) t|
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        almostRadialTimeError (Module.finrank ℝ E) ε δ * r ^ 2 := by
  classical
  let N := Module.finrank ℝ E
  let C := 4 * Real.sqrt (2 * (N : ℝ) * δ / ε) / ε
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hη0 : 0 < min ε (1 / 2) := lt_min hε.1 (by norm_num)
  have hηsq : (min ε (1 / 2)) ^ 2 ≤ min ε (1 / 2) := by
    have hη1 := (min_le_left ε (1 / 2)).trans_lt hε.2
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ ≤ ε / 2 := by
    linarith only [hcap, hηsq, min_le_left ε (1 / 2), hε.1]
  have hδε' : δ < ε := by linarith only [hδε, hε.1]
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl hoδ.2.le).trans hss.time_domain
  have hw := hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr
  have hweak : IsWeaklySplit S.base.metric K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hw⟩
  have hk : k ≤ N := by
    exact_mod_cast hweak.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hR := hy.almostRadial_time_defect_integrable_and_le
    hS hK hg ha hTb hflow hδ hε hδε' hr
  have hP := hss.scaled_potential_time_integrable_and_le hst hS hK hg ha hTb hflow hε hδε
  have hC (i : Fin k) := hy.coordinate_square_time_derivative_integrable_and_le
    hS hK hg ha hTb hflowδ hcarrier hδ hε hr hcap i
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hC i).2)
  have hsum' : (∑ i : Fin k, ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      |deriv (fun s => y i s x ^ 2) t| ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      (N : ℝ) * (C * r ^ 2) := by
    have hh : (∑ i : Fin k, ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
        |deriv (fun s => y i s x ^ 2) t| ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        (k : ℝ) * (C * r ^ 2) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C, N]
        using hsum
    exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by
      exact mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hε.1.le) (sq_nonneg r)))
  refine ⟨hR.1, (hR.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left hP.2 (by norm_num)) hsum')).trans_eq ?_⟩
  dsimp only [almostRadialTimeError, C, N]
  ring

/-- The actual fourth radial error is integrable and at most epsilon r²,
for a positive dimension/band-only threshold and every positive radius. -/
theorem IsStrongSplittingMap.almostRadial_time_defect_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialTimeThreshold (Module.finrank ℝ E) ε) :
    let F := fun t => ∫ x,
      |deriv (fun s => almostRadialPotential S.base.metric K T r p y s x) t|
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 2 := by
  have hs := almostRadialTimeThreshold_spec (Module.finrank ℝ E) hε.1
  have hh := hy.almostRadial_time_defect_quantitative_bound hss hst hS hK hg ha hTb hflow
    hε (hsmall.trans hs.2.2.1) (hsmall.trans hs.2.1)
  exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right
    (hs.2.2.2 δ ⟨hss.epsilon_pos, hsmall⟩) (sq_nonneg r))⟩

end RicciFlow.Bamler.Structure
