/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityAnchors
import RicciFlow.VolumeDichotomy.RegularSliceComparison
import RicciFlow.VolumeDichotomy.ClosedOriginalNashCompactFamilies
import RicciFlow.VolumeDichotomy.ClosedCompactPotentialLimitMean
import RicciFlow.VolumeDichotomy.ClosedExhaustingFamilyMeasurability

/-! # Identifying the source Nash constant from distinguished compact tests

At unit age the actual closed potentials have a uniform full second moment,
derived from the presentation's own entropy floor and the closed-flow variance
estimate. Compact first and second moments on full-mass tests therefore identify
the limiting full mean and restore its global L2 integrability. This step applies
to the distinguished terminal probability without choosing an interior pole.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The row unit anchor is the actual full mean of its normalized logarithmic
potential, including a row whose earliest time is minus one. -/
theorem unitNashAnchor_eq_integral_potential (i : ℕ) :
    let H := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    P.unitNashAnchor i =
      (∫ y, kernelPotential (P.metric i) H (-1) 0 (P.pole i) y ∂P.sliceKernel (-1) i) -
        (Module.finrank ℝ E : ℝ) / 2 := by
  intro H
  let q := -((P.depth i : ℝ) + 1)
  have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
  have hleft : q ≤ (-1 : ℝ) := by
    dsimp only [q]
    linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
    (right_mem_Icc.mpr hq.le) hq.le
  exact pointedNashEntropy_eq_integral_potential hK hleft (by norm_num) le_rfl (P.pole i)

/-- The intrinsic unit-pole entropy floor and the actual variance estimate
bound the entire source potential square. No tail or integrability premise
is added to the closed presentation. -/
theorem eventually_unit_potential_square_bound :
    ∀ᶠ i in atTop,
      let H := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth
      let f := kernelPotential (P.metric i) H (-1) 0 (P.pole i)
      let ν := P.sliceKernel (-1) i
      IsProbabilityMeasure ν ∧ MemLp f 2 ν ∧
        (∫ y, f y ^ 2 ∂ν) ≤ 2 * (Module.finrank ℝ E : ℝ) +
          (|L| + (Module.finrank ℝ E : ℝ) / 2) ^ 2 := by
  filter_upwards [P.original_band_kernel_potential_variance (a := -1) (by norm_num),
    P.entropy] with i hi hlo
  intro H f ν
  obtain ⟨prob, mem, hvar⟩ := hi (-1) 0 le_rfl (by norm_num) le_rfl (P.pole i)
  let : IsProbabilityMeasure ν := prob
  have mean := P.unitNashAnchor_eq_integral_potential i
  change P.unitNashAnchor i = (∫ y, f y ∂ν) - (Module.finrank ℝ E : ℝ) / 2 at mean
  have lower : L ≤ P.unitNashAnchor i := by
    simpa only [unitNashAnchor, zero_sub] using hlo
  have upper := P.unitNashAnchor_nonpos i
  have nn : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have absMean : |∫ y, f y ∂ν| ≤ |L| + (Module.finrank ℝ E : ℝ) / 2 :=
    abs_le.mpr ⟨by linarith [neg_abs_le L], by linarith [abs_nonneg L]⟩
  have square := pow_le_pow_left₀ (abs_nonneg (∫ y, f y ∂ν)) absMean 2
  rw [sq_abs] at square
  have hvariance := ProbabilityTheory.variance_eq_sub mem
  change ProbabilityTheory.variance f ν = (∫ y, f y ^ 2 ∂ν) - (∫ y, f y ∂ν) ^ 2 at hvariance
  change ProbabilityTheory.variance f ν ≤
    (Module.finrank ℝ E : ℝ) * (1 + 0 - (-1)) at hvar
  refine ⟨prob, mem, ?_⟩
  nlinarith only [hvariance, hvar, square]

/-- Literal compact tests of the actual unit-row probabilities identify the
common source Nash limit with the specified limiting potential mean. Both
local moments are used to derive global L2 integrability and the full square
bound; no global integrability or full-mean convergence is assumed. -/
theorem unitNashAnchor_limit_eq_mean_of_compact_tests
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (n : ℕ → ℕ)
    (C : ∀ k, Fin (n k) → Set X) (D : ∀ k, Fin (n k) → ℕ → Set N)
    (hC : ∀ k j, MeasurableSet (C k j)) (hD : ∀ k j i, IsCompact (D k j i))
    (disj : ∀ k, Pairwise fun j l => Disjoint (C k j) (C k l))
    (rows : ∀ k, ∀ᶠ i in atTop, Pairwise fun j l => Disjoint (D k j i) (D k l i))
    (mass : Tendsto (fun k => ∑ j, μ.real (C k j)) atTop (𝓝 1))
    (loc : ∀ k j, IntegrableOn F (C k j) μ ∧ IntegrableOn (fun y => F y ^ 2) (C k j) μ) :
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let f i := kernelPotential (P.metric i) (H i) (-1) 0 (P.pole i)
    let ν i := P.sliceKernel (-1) i
    (∀ k j, Tendsto (fun i => (ν i).real (D k j i)) atTop (𝓝 (μ.real (C k j)))) →
    (∀ k j, Tendsto (fun i => ∫ y in D k j i, f i y ∂ν i) atTop
      (𝓝 (∫ y in C k j, F y ∂μ))) →
    (∀ k j, Tendsto (fun i => ∫ y in D k j i, f i y ^ 2 ∂ν i) atTop
      (𝓝 (∫ y in C k j, F y ^ 2 ∂μ))) →
    MemLp F 2 μ ∧ W = (∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2 ∧
      (∫ y, F y ^ 2 ∂μ) ≤ 2 * (Module.finrank ℝ E : ℝ) +
        (|L| + (Module.finrank ℝ E : ℝ) / 2) ^ 2 := by
  intro H f ν masses first second
  have meas := closedKernel_aestronglyMeasurable_of_compact_families μ F n C hC disj mass
    (fun k j => (loc k j).1.aestronglyMeasurable)
  have bound : ∀ᶠ i in atTop, Integrable (fun y => f i y ^ 2) (ν i) ∧
      (∫ y, f i y ^ 2 ∂ν i) ≤ 2 * (Module.finrank ℝ E : ℝ) +
        (|L| + (Module.finrank ℝ E : ℝ) / 2) ^ 2 :=
    P.eventually_unit_potential_square_bound.mono fun _ hi => ⟨hi.2.1.integrable_sq, hi.2.2⟩
  obtain ⟨integrable, square, means⟩ := closedKernel_limit_mean_of_compact_square_tests μ F meas
    ν f n C D hC (fun k j i => (hD k j i).measurableSet) disj rows mass
    (fun k j => (loc k j).2) second bound
  have entropy := P.original_nash_limit_of_compact_families (s := -1) (t := 0) (by norm_num)
    le_rfl P.pole n D hD rows (fun k j => μ.real (C k j))
    (fun k j => ∫ y in C k j, F y ∂μ) mass means masses first
  change Tendsto P.unitNashAnchor atTop
    (𝓝 ((∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2)) at entropy
  exact ⟨integrable, tendsto_nhds_unique hW entropy, square⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
