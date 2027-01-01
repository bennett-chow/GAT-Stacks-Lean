/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedPositiveRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalRegularTangent

/-! # Original-source smoothness throughout a round tangent's strict past

A zero of the physical curvature radius would give an actual inner physical tangent
with negative Nash entropy and a Euclidean-embedded typical slice. The global
Euclidean logarithmic Sobolev inequality for its heat law rules this out. -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)) (D : B.RadiusAtlas p)

include hround e in
/-- The original physical curvature radius is positive at every preterminal point
of the supported representative of a round metric seed. -/
theorem RadiusAtlas.radius_pos_of_round_seed (z : (P).flow.SpaceTime) (hz : (z.time : ℝ) < 0) :
    0 < D.radius z :=
  D.radius_pos_of_euclidean_inner_entropy hround e
    (by
      intro b G ν E v A hneg hH
      exact A.ae_entropy_nonneg_of_euclidean_embedding hH) z hz

include hround e in
/-- Every compact subset of the strict past lies in finitely many original convergence
charts, with one positive finite radius that also bounds the true Ricci-flow radii from
below eventually along every corresponding sequence of original spacetime points. -/
theorem RadiusAtlas.compact_physical_radius_of_round_seed
    (K : Set (P).flow.SpaceTime) (hK : IsCompact K) (ht : ∀ z ∈ K, (z.time : ℝ) < 0) :
    (∃ J : Finset D.chartIndex, K ⊆ ⋃ j ∈ J, range (D.chart j).lim.toSpaceTime) ∧
    ∃ r > (0 : ℝ), (∀ z ∈ K, ENNReal.ofReal r < D.radius z) ∧
      let C := reindexOriginalSources (P) B.flow B.measures D.index
        B.originalCorrespondenceOnSupports
      ∀ z ∈ K, ∀ (t : ∀ i, physicalWindow (D.index i)) (x : ℕ → S.Space),
        C.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
          (fun o => match o with | none => z.point | some k => x k) ∅ →
        ∀ᶠ i in atTop, ENNReal.ofReal r < curvatureRadius (B.originalSolution (D.index i))
          (x i) (t i) := by
  classical
  have hpos (z) (hz : z ∈ K) := D.radius_pos_of_round_seed hround e z (ht z hz)
  refine ⟨hK.elim_finite_subcover _ (fun j => (D.chart j).lim.isOpen_range_toSpaceTime)
    (fun z hz => mem_iUnion.mpr (D.mem_chart_of_positive_radius z (ht z hz) (hpos z hz))), ?_⟩
  obtain hK₀ | hK₁ := K.eq_empty_or_nonempty
  · exact ⟨1, zero_lt_one, by simp [hK₀], by simp [hK₀]⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hK₁ (D.continuous.mono ht)
  obtain ⟨r, _, hr, hzr⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hpos z hz)
  have hf (w) (hw : w ∈ K) := hzr.trans_le (hmin hw)
  refine ⟨r, ENNReal.ofReal_pos.mp hr, hf, ?_⟩
  intro C w hw t x hconv
  exact (D.original_point_limits w (ht w hw) t x hconv).eventually
    (lt_mem_nhds (hf w hw))

end BryantBlueprint.PhysicalSourceSlabs
namespace BryantBlueprint
open SphericalEnd PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- From a physical entropy-flat approximation of a metric-only round seed, choose
a representative, the marked diagonal of original closed Ricci flows, and a countable
convergence atlas covering its entire strict past. The true conjugate measure on almost
every negative slice is the native cylinder probability in a distance-preserving marking. -/
theorem EntropyFlatTangent.exists_regular_round_seed (E : EntropyFlatTangent S Q)
    (hround : HasRoundThreeCylinderSlices Q) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow)
      (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)), 0 ∈ e.times ∧
      let V := ofConjugateHeatFlowSupport μ
      V.flow.IsFutureContinuous ∧ V.flow.IsHConcentrated (bamlerHn 4) ∧
      ∃ (E' : EntropyFlatTangent S V), E'.entropy = E.entropy ∧
        ∃ (B : PhysicalSourceSlabs E'.toPhysicalTangentSequence)
          (p : V.flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) (D : B.RadiusAtlas p),
          (∀ z : V.flow.SpaceTime, (z.time : ℝ) < 0 → 0 < D.radius z) ∧
          (⋃ i, range (D.chart i).lim.toSpaceTime) = {z | (z.time : ℝ) < 0} ∧
          ∀ᵐ t : ℝ, ∀ ht : t < 0, ∃ χ : V.flow.Slice ⟨t,ht.le⟩ ≃ᵐ RoundCylinder,
            (∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (χ x) (χ y)) ∧
            Measure.map χ (V.conjugate.probability ⟨t,ht.le⟩).toMeasure = cylinderConjugate t := by
  obtain ⟨F, μ, e, he, hf, hc, E', hE, B, p, D, _⟩ := E.exists_full_kernel_measure_radiusAtlas
  have hr := D.radius_pos_of_round_seed hround e
  refine ⟨F, μ, e, he, hf, hc, E', hE, B, p, D, hr, ?_,
    E'.ae_round_slice_native_law_of_positive_radius B D hround e hr⟩
  refine D.image.2.trans (subset_antisymm inter_subset_right ?_)
  intro z hz
  exact ⟨Classical.not_not.mp (fun hn => (hr z hz).ne' ((D.zero_iff _ hz).2 hn)), hz⟩

end BryantBlueprint
