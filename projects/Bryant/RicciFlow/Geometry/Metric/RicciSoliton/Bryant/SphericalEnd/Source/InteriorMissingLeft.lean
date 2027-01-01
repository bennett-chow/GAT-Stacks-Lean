/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorRectangleCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanDensityFloor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EuclideanLongitudinalCoordinates

/-! # Missing left endpoints in a compact regular Euclidean region -/
noncomputable section
open Set Filter Topology MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open Function
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

local notation "P" => ofConjugateHeatFlowSupport ν
variable (A : E.ZoomAtlas p) {s : ℝ} {hs : s ≤ 0} {q : ℝ≥0}

/-- The sum of the marked disjoint limit chart masses equals the probability
of their union in Euclidean space. -/
theorem ZoomAtlas.CompactCores.splitMarked_mass (D : A.CompactCores ⟨s, hs⟩ q)
    (j : (P).flow.Slice ⟨s, hs⟩ → Euc 4) (hj : Isometry j) (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ) :
    IsCompact (D.splitMarked A j T) ∧ (q : ℝ) <
      ((((P).conjugate.probability ⟨s, hs⟩).toMeasure.map (T ∘ j)).real (D.splitMarked A j T)) := by
  classical
  let Ω := ((P).conjugate.probability ⟨s, hs⟩).toMeasure
  let φ (i : ℕ) := (A.chart (D.chartIndex i)).lim
  let π (i : ℕ) := (φ i).slice ⟨s, interior_subset (D.interior_time i)⟩
  let K (i : ℕ) : Set ((P).flow.Slice ⟨s, hs⟩) := π i '' D.core i
  let U := ⋃ i ∈ D.finite, K i
  let X := T ∘ j
  have hKi (i : ℕ) : IsCompact (K i) := (D.compact i).image
    ((φ i).isOpenEmbedding_slice_of_leftAccumulation _ (isLeftAccumulationTime_Iic hs)).continuous
  have hU : IsCompact U := D.finite.finite_toSet.isCompact_biUnion fun i _ => hKi i
  have hX : Continuous X := T.continuous.comp hj.continuous
  have he : D.splitMarked A j T = X '' U := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hy
      exact ⟨π i x, mem_iUnion₂.mpr ⟨i.val, i.2, mem_image_of_mem _ hx⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, hi, x, hx, rfl⟩ := mem_iUnion₂.mp hv
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, x, hx, rfl⟩
  rw [he]
  refine ⟨hU.image hX, ?_⟩
  rw [map_measureReal_apply hX.measurable (hU.image hX).measurableSet,
    (T.injective.comp hj.injective).preimage_image]
  have hdisj : (D.finite : Set ℕ).PairwiseDisjoint K := fun _ _ _ _ h => D.disjoint h
  change (q:ℝ) < Ω.real (⋃ i ∈ D.finite, K i)
  rw [measureReal_biUnion_finset hdisj (fun i _ => (hKi i).measurableSet)]
  exact D.mass

/-- A positive density floor on a compact regular window makes the ordinary
Lebesgue volume of its unmarked left-endpoint set uniformly small. -/
theorem ZoomAtlas.CompactCores.splitMissing_volume_bound (D : A.CompactCores ⟨s, hs⟩ q)
    (j : (P).flow.Slice ⟨s, hs⟩ → Euc 4) (hj : Isometry j) (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ)
    (hT : MeasurePreserving T volume (volume.prod volume))
    {K : Set (Euc 3 × ℝ)} (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ D : Set (Euc 4), MeasurableSet D → D ⊆ T ⁻¹' K → ENNReal.ofReal c * volume D ≤
      (((P).conjugate.probability ⟨s, hs⟩).toMeasure.map j) D) :
    (volume.prod volume) (K \ D.splitMarked A j T) ≤
      (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (1-q) := by
  let Ω := ((P).conjugate.probability ⟨s, hs⟩).toMeasure
  let m := Ω.map (T ∘ j)
  let N := D.splitMarked A j T
  obtain ⟨hN, hm⟩ := D.splitMarked_mass A j hj T
  have hprob : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff
      (T.continuous.comp hj.continuous).measurable.aemeasurable).mpr
      (inferInstanceAs (IsProbabilityMeasure Ω))
  have hsmall : m Nᶜ ≤ ENNReal.ofReal (1-q) := by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub hN.measurableSet]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hm.le _)
  have hD : MeasurableSet (K \ N) := hK.measurableSet.diff hN.measurableSet
  have hh := hfloor (T ⁻¹' (K \ N)) (T.continuous.measurable hD) (preimage_mono sdiff_subset)
  rw [hT.measure_preimage hD.nullMeasurableSet] at hh
  have hident : (Ω.map j) (T ⁻¹' (K \ N)) = m (K \ N) := by
    unfold m
    rw [← Measure.map_map T.continuous.measurable hj.continuous.measurable,
      Measure.map_apply T.continuous.measurable hD]
  change ENNReal.ofReal c * (volume.prod volume) (K \ N) ≤ (Ω.map j) (T ⁻¹' (K \ N)) at hh
  rw [hident] at hh
  have hfin := hh.trans ((measure_mono (sdiff_subset_compl K N)).trans hsmall)
  have he : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  calc
    _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * (volume.prod volume) (K \ N)) := by
      rw [← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul_right hfin _

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
