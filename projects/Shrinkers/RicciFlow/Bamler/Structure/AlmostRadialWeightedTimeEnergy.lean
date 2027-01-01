/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialWeightedTimeBound
import RicciFlow.Bamler.Structure.AlmostRadialWeightedTimeParameters
import RicciFlow.Bamler.Structure.WeightedPotentialTime
import RicciFlow.Bamler.Structure.StrongSplittingWeightedCoordinateTime
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # The weighted fourth almost-radial inequality

Actual potential and coordinate time errors give a uniform vanishing bound.
Connectedness follows from the full positive heat kernel and the given pole;
it is not an additional hypothesis. Positive dimension remains explicit.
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
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted radial time error has a vanishing dimension/entropy
coefficient, at every positive radius and on the original closed band. -/
theorem IsStrongSplittingMap.almostRadial_weighted_time_defect_quantitative_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hcap : δ ≤ (min ε (1 / 32)) ^ 2 / 2)
    (hdim : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E))
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x,
      |deriv (fun s => almostRadialPotential S.base.metric K T r p y s x) t| *
        Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        almostRadialWeightedTimeError (Module.finrank ℝ E) Y ε δ * r ^ 2 := by
  classical
  let N := Module.finrank ℝ E
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (hoδ.1.trans hoδ.2)).trans_le hTb)
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  have hη0 : 0 < min ε (1 / 32) := lt_min hε.1 (by norm_num)
  have hη1 := (min_le_left ε (1 / 32)).trans_lt hε.2
  have hηsq : (min ε (1 / 32)) ^ 2 ≤ min ε (1 / 32) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hhalf : δ ≤ ε / 2 := by
    linarith only [hcap, hηsq, min_le_left ε (1 / 32)]
  have hδε : δ < ε := by linarith only [hhalf, hε.1]
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hw := hy.isWeakSplittingMap hδ hss.epsilon_lt_one hr
  have hweak : IsWeaklySplit S.base.metric K T δ r p (k : ℤ) := by
    unfold IsWeaklySplit
    simpa only [Int.toNat_natCast] using ⟨y, hw⟩
  have hk : k ≤ N := by
    exact_mod_cast hweak.dimension_le_of_small_epsilon hK hg ha hTb hδ hr hdim
  have hα16 : α ∈ Icc (0 : ℝ) (1 / 16) := by
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have hh := (le_div_iff₀ (show 0 < 5120 * ((N : ℝ) + 2) by positivity)).mp hα.2
    refine ⟨hα.1, ?_⟩
    nlinarith only [hh, mul_nonneg hN hα.1]
  have hR := hy.almostRadial_weighted_time_defect_integrable_and_le
    hS hK hg ha hTb hflow hδ hε hδε hr (α := α)
  have hP := hss.weighted_scaled_potential_time_integrable_and_le
    hst hS hK hg ha hTb hflow hε hhalf hα hanchor
  have hC := hy.coordinate_square_time_derivative_sum_exp_integrable_and_le
    hS hK hg ha hTb hflowδ hss.time_domain hδ hε hr hcap hα16
  have hC' := hC.2.trans (show
      2 * (k : ℝ) * Real.sqrt ((N : ℝ) / ε) *
        Real.sqrt (Real.sqrt (strongSplittingExponentialHessianBound N ε 1) *
          Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
            Real.sqrt ((1280 / ε) * (64 / ε) ^ 3))) * r ^ 2 ≤
      2 * (N : ℝ) * Real.sqrt ((N : ℝ) / ε) *
        Real.sqrt (Real.sqrt (strongSplittingExponentialHessianBound N ε 1) *
          Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
            Real.sqrt ((1280 / ε) * (64 / ε) ^ 3))) * r ^ 2 from by
    gcongr)
  refine ⟨hR.1, (hR.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left hP.2 (by norm_num)) hC')).trans_eq ?_⟩
  dsimp only [almostRadialWeightedTimeError, N]
  ring

/-- The actual fourth radial inequality, with its positive uniform threshold,
closed exponent range, all positive radii and no extra connectedness premise. -/
theorem IsStrongSplittingMap.almostRadial_weighted_time_defect_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialWeightedTimeThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x,
      |deriv (fun s => almostRadialPotential S.base.metric K T r p y s x) t| *
        Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 2 := by
  have hs := almostRadialWeightedTimeThreshold_spec (Module.finrank ℝ E) Y hε.1
  have hh := hy.almostRadial_weighted_time_defect_quantitative_bound hss hst hS hK hg ha hTb hflow
    hε (hsmall.trans hs.2.2.1) (hsmall.trans hs.2.1) hα hanchor
  exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right
    (hs.2.2.2 δ ⟨hss.epsilon_pos, hsmall⟩) (sq_nonneg r))⟩

end RicciFlow.Bamler.Structure
