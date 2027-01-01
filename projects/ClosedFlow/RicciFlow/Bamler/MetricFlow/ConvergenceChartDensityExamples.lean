/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrictExamples
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-!
# Non-vacuity of the A0e supplier (lane item A0e)

Bamler, *Compactness theory of the space of super Ricci flows*, Section 9.4, the density line of
Theorem 9.21(a) in the atlas form (`ConvergenceChartDensity`). The supplier `nonterminalDensity`
on a concrete flow with a terminal slice that carries a singular measure, a pure-atom analogue of
V-9's example E (the project notes):

- `terminalSphereFlow`: the shrinking round 2-sphere `g_t = |t| g₀` over `(-∞, -1]`, built as
  `sphereFlow` (`RegularPartIntrinsicExamples`) but on a time set with greatest element `-1`, with
  its identity chart `terminalSphereChart` (`evolvingRegularChart`, Definition 9.11), whose
  relatively interior times include the terminal time `-1`;
- `terminalSphereKernel a`: the conjugate heat kernel based at a point `a` of the terminal slice
  (`conjugateHeatKernelOfGreatest`, Proposition 3.14), whose terminal measure is the point mass
  `δ_a`.

On it: Definition 9.11(5) does not reach the terminal time and reaches the earlier ones
(`exists_rightOpen_subset_times_iff`); the supplier is a chart density before the terminal time,
with the admissible `t₀ = -1` (`isChartDensityBefore_nonterminalDensity`); concretely, in the
identity chart at the time `-2` its slice is continuous and it is the density of `μ_{-2}`; and it
is nonnegative. The old hypothesis `IsChartDensity` asks in addition for a density of `δ_a` with
respect to the Riemannian volume of `g_{-1}` (the last example), which does not exist since points
of `S²` are null for it (not formalized here).

What cannot be exercised: `ConvergenceChart.density_tendsto_before`,
`ConvergenceChart.nonterminalDensity_tendsto` and `ConvergenceChart.exists_density_tendsto` take
an atlas member `K : ConvergenceChart P C J` together with `Setting P C J H`; the library has no
closed instance of an atlas member with `Setting` yet: A0d's member (IC-101,
`KernelExtension.toConvergenceChart`) needs only the member's field (f), `hf`, which lane L7F is to
discharge (review R-A0E, A3); on the empty-image member of R-L9A the conclusions are
vacuous. Their density input is exercised here through the supplier. Since IC-116 (review R-S7,
advisory A4) a closed dimension-0 instance of the density line, for an atlas member with
`Setting` and no remaining hypothesis (review R-A0E, advisory A7), is
`pointRealization_nonterminalDensity_tendsto` in `ConvergenceChartZeroDimConjugateExamples`.

Also (review R-L9B, advisory A7): the restricted sphere chart `sphereChartRestrict a` of the A0b
examples has a nonempty carrier, containing the antipode `-a`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

/-! ## The shrinking round sphere over `(-∞, -1]` -/

/-- The shrinking round sphere `g_t = |t| g₀` is a Ricci flow on `(-∞, -1]`. Infrastructure for
the examples (P). -/
theorem isRicciFlowOn_terminalSphere : IsRicciFlowOn flow (Iic (-1 : ℝ)) :=
  isRicciFlowOn_flow.mono (Iic_subset_Iio.2 (by norm_num))

/-- The time set `(-∞, -1]` has no least element. Infrastructure for the examples (P). -/
theorem exists_lt_mem_Iic_neg_one : ∀ t ∈ Iic (-1 : ℝ), ∃ s ∈ Iic (-1 : ℝ), s < t :=
  fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩

/-- **The metric flow of the shrinking round 2-sphere over `(-∞, -1]`**, built from the heat
kernel of the compact evolving heat-kernel theorem (journal Theorem 3.36), as `sphereFlow` but
with the terminal time `-1`. Definition for the examples (P, a data construction). -/
abbrev terminalSphereFlow : MetricFlow (Iic (-1 : ℝ)) :=
  evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Iic
    (metricFamilySmoothOn_of_forall_locallySmooth isRicciFlowOn_terminalSphere.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth flow ordConnected_Iic
      isRicciFlowOn_terminalSphere.locallySmooth)
    (isRicciFlowOn_terminalSphere.isSuperRicciFlowOn.mono interior_subset)

/-- **The identity chart of the sphere over `(-∞, -1]`** (`evolvingRegularChart`, journal
Definition 9.11), with chart times `(-∞, -1]`. Definition for the examples (P). -/
abbrev terminalSphereChart : terminalSphereFlow.RegularChart :=
  evolvingRegularChart ordConnected_Iic exists_lt_mem_Iic_neg_one isRicciFlowOn_terminalSphere
    _ _ _

/-- The terminal time `-1` is a relatively interior time of the identity chart. Infrastructure
for the examples (P). -/
theorem neg_one_mem_openTimes_terminalSphereChart : (-1 : ℝ) ∈ terminalSphereChart.openTimes :=
  ⟨self_mem_Iic, self_mem_nhdsWithin⟩

/-- The time `-2` is a relatively interior time of the identity chart. Infrastructure for the
examples (P). -/
theorem neg_two_mem_openTimes_terminalSphereChart : (-2 : ℝ) ∈ terminalSphereChart.openTimes :=
  ⟨show (-2 : ℝ) ≤ -1 by norm_num, self_mem_nhdsWithin⟩

/-- The time `-2` is not the greatest element of `(-∞, -1]`. Infrastructure for the examples
(P). -/
theorem not_isGreatest_Iic_neg_one_neg_two : ¬ IsGreatest (Iic (-1 : ℝ)) (-2) :=
  fun h => absurd (h.2 (self_mem_Iic : (-1 : ℝ) ∈ Iic (-1))) (by norm_num)

/-- **The conjugate heat kernel based at a point `a` of the terminal slice** of the sphere over
`(-∞, -1]` (`conjugateHeatKernelOfGreatest`, journal Proposition 3.14), with terminal measure
`δ_a`. Definition for the examples (P). -/
abbrev terminalSphereKernel (a : S2) : terminalSphereFlow.ConjugateHeatFlow :=
  terminalSphereFlow.conjugateHeatKernelOfGreatest isGreatest_Iic a

/-! ## The supplier on the sphere -/

/-- The terminal measure of `terminalSphereKernel a` is the point mass `δ_a`, a singular measure
at a relatively interior chart time. -/
example (a : S2) :
    ((terminalSphereKernel a).probability ⟨-1, self_mem_Iic⟩ :
      Measure (terminalSphereFlow.Slice ⟨-1, self_mem_Iic⟩)) =
      Measure.dirac (α := terminalSphereFlow.Slice ⟨-1, self_mem_Iic⟩) a :=
  conjugateHeatKernelOfGreatest_probability_self terminalSphereFlow isGreatest_Iic
    (a : terminalSphereFlow.Slice ⟨-1, self_mem_Iic⟩)

/-- **Definition 9.11(5) does not reach the terminal time**: no right-open order-connected set of
chart times of the identity chart contains `-1` (`exists_rightOpen_subset_times_iff`). -/
example : ¬ ∃ J ⊆ terminalSphereChart.times, J.OrdConnected ∧ (∀ a ∈ J, ∃ b ∈ J, a < b) ∧
    (-1 : ℝ) ∈ J :=
  fun h => (exists_rightOpen_subset_times_iff ordConnected_Iic terminalSphereChart
    neg_one_mem_openTimes_terminalSphereChart).1 h isGreatest_Iic

/-- **Definition 9.11(5) reaches the earlier times**: some right-open order-connected set of chart
times of the identity chart contains `-2`. -/
example : ∃ J ⊆ terminalSphereChart.times, J.OrdConnected ∧ (∀ a ∈ J, ∃ b ∈ J, a < b) ∧
    (-2 : ℝ) ∈ J :=
  (exists_rightOpen_subset_times_iff ordConnected_Iic terminalSphereChart
    neg_two_mem_openTimes_terminalSphereChart).2 not_isGreatest_Iic_neg_one_neg_two

/-- **The supplier is a chart density before the terminal time** of the sphere over
`(-∞, -1]`, for the conjugate heat kernel based at a terminal point: `t₀ = -1` is admissible
(`isChartDensityBefore_nonterminalDensity`). -/
example (a : S2) : IsChartDensityBefore terminalSphereFlow (-1)
    ((terminalSphereKernel a).restrict terminalSphereFlow inter_subset_left)
    (nonterminalDensity ordConnected_Iic (terminalSphereKernel a)) :=
  isChartDensityBefore_nonterminalDensity _ _ fun _ h => h.2 self_mem_Iic

/-- **The supplier in the identity chart at the time `-2`**: its slice `y ↦ v(-2, y)` on `S²` is
continuous, and `μ_{-2} = v(-2, ·) dg_{-2}` (`continuous_nonterminalDensity`,
`comap_eq_withDensity_nonterminalDensity`). -/
example (a : S2) :
    Continuous (fun y => nonterminalDensity ordConnected_Iic (terminalSphereKernel a)
      (terminalSphereChart.toSpaceTime (y, ⟨-2, neg_two_mem_openTimes_terminalSphereChart.1⟩))) ∧
    Measure.comap (terminalSphereChart.slice ⟨-2, neg_two_mem_openTimes_terminalSphereChart.1⟩)
        ((terminalSphereKernel a).probability ⟨-2,
          terminalSphereChart.times_subset neg_two_mem_openTimes_terminalSphereChart.1⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 terminalSphereChart.dim) terminalSphereChart.Carrier
        (terminalSphereChart.metric (-2))).withDensity fun y => ENNReal.ofReal
          (nonterminalDensity ordConnected_Iic (terminalSphereKernel a)
            (terminalSphereChart.toSpaceTime
              (y, ⟨-2, neg_two_mem_openTimes_terminalSphereChart.1⟩))) :=
  ⟨continuous_nonterminalDensity _ _ _ neg_two_mem_openTimes_terminalSphereChart
      not_isGreatest_Iic_neg_one_neg_two,
    comap_eq_withDensity_nonterminalDensity _ _ _ neg_two_mem_openTimes_terminalSphereChart
      not_isGreatest_Iic_neg_one_neg_two⟩

/-- The supplier for the sphere kernel is nonnegative everywhere (`nonterminalDensity_nonneg`). -/
example (a : S2) (z : terminalSphereFlow.SpaceTime) :
    0 ≤ nonterminalDensity ordConnected_Iic (terminalSphereKernel a) z :=
  nonterminalDensity_nonneg _ _ z

/-- **What the old hypothesis asks**: `IsChartDensity` for the sphere kernel would make the point
mass `δ_a`, pulled back by the identity chart at the terminal time, a measure with density with
respect to the Riemannian volume of `g_{-1}`. -/
example (a : S2) (w : terminalSphereFlow.SpaceTime → ℝ)
    (hw : IsChartDensity terminalSphereFlow (terminalSphereKernel a) w) :
    Measure.comap (terminalSphereChart.slice ⟨-1, self_mem_Iic⟩)
        (Measure.dirac (α := terminalSphereFlow.Slice ⟨-1, self_mem_Iic⟩) a) =
      (riemannianVolumeMeasure (𝓡 terminalSphereChart.dim) terminalSphereChart.Carrier
        (terminalSphereChart.metric (-1))).withDensity fun y => ENNReal.ofReal
          (w (terminalSphereChart.toSpaceTime (y, ⟨-1, self_mem_Iic⟩))) := by
  rw [← conjugateHeatKernelOfGreatest_probability_self terminalSphereFlow isGreatest_Iic
    (a : terminalSphereFlow.Slice ⟨-1, self_mem_Iic⟩)]
  exact (hw terminalSphereChart (-1) neg_one_mem_openTimes_terminalSphereChart).2

/-! ## R-L9B A7: the restricted sphere chart has a nonempty carrier -/

/-- **The restricted sphere chart `sphereChartRestrict a` has a nonempty carrier**: the antipode
`-a` lies in `S² \ {a}`, since `a = -a` would give `‖a + a‖ = 0`, while `‖a + a‖ = 2`. -/
example (a : S2) : Nonempty (sphereChartRestrict a).Carrier := by
  have ha : ‖(a : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
  let b : S2 := ⟨-(a : EuclideanSpace ℝ (Fin 3)), by rw [mem_sphere_zero_iff_norm, norm_neg, ha]⟩
  refine ⟨(⟨b, ?_⟩ : ↥(⟨{a}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens S2))⟩
  change b ∈ ({a}ᶜ : Set S2)
  intro hb
  have hb' : -(a : EuclideanSpace ℝ (Fin 3)) = a := congrArg Subtype.val (mem_singleton_iff.1 hb)
  have h0 : (a : EuclideanSpace ℝ (Fin 3)) + a = 0 := by
    nth_rewrite 1 [← hb']
    exact neg_add_cancel _
  have h2 : ‖(a : EuclideanSpace ℝ (Fin 3)) + a‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, ha, mul_one, Real.norm_two]
  rw [h0, norm_zero] at h2
  norm_num at h2

end Bamler.MetricFlow.SmoothConvergence
