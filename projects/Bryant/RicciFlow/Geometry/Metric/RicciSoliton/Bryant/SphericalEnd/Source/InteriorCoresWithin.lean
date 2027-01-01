/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCompactCores
import RicciFlow.MeasureTheory.DisjointCompactCores

/-! # Compact disjoint regular cores inside a prescribed measurable set -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal ProbabilityTheory
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
variable {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
    {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (A : E.ZoomAtlas p)

/-- Any mass threshold for the regular part of a measurable set can be realized by
finitely many disjoint physical chart cores contained in that set. -/
theorem ZoomAtlas.exists_compact_cores_within {s : (ofConjugateHeatFlowSupport ν).times}
    (V : Set ((ofConjugateHeatFlowSupport ν).flow.Slice s)) (hV : MeasurableSet V)
    (q : ℝ≥0) (hq : (q : ℝ≥0∞) < ((ofConjugateHeatFlowSupport ν).conjugate.probability s).toMeasure
      (A.interiorChartDomain s ∩ V)) :
    ∃ D : A.CompactCores s q, ∀ n,
      (A.chart (D.chartIndex n)).lim.slice ⟨s,interior_subset (D.interior_time n)⟩ ''
        D.core n ⊆ V := by
  classical
  let P := ofConjugateHeatFlowSupport ν
  let := A.countable
  let ι := {i : A.chartIndex // (s : ℝ) ∈ interior (A.chart i).lim.times}
  let φ := fun i : ι => (A.chart i.1).lim
  let σ (i : ι) : (φ i).Carrier → P.flow.Slice s :=
    (φ i).slice ⟨s,interior_subset i.2⟩
  let U (i : ι) := range (σ i) ∩ V
  let Ω := (P.conjugate.probability s).toMeasure
  have hopen (i : ι) : IsOpenEmbedding (σ i) :=
    (φ i).isOpenEmbedding_slice_of_leftAccumulation _ (isLeftAccumulationTime_Iic s.2)
  have hU : ⋃ i, U i = A.interiorChartDomain s ∩ V := (iUnion_inter V (fun i => range (σ i))).symm
  obtain ⟨I,j,K,hK,hd,hgt⟩ := Ω.exists_disjoint_compact_cores U
    (fun i => (hopen i).isOpen_range.measurableSet.inter hV) q (hU.symm ▸ hq)
  let L := fun n => σ (j n) ⁻¹' K n
  have himg (n : ℕ) : σ (j n) '' L n = K n :=
    image_preimage_eq_of_subset ((hK n).2.trans inter_subset_left)
  refine ⟨⟨I,fun n => (j n).1,fun n => (j n).2,L,fun n => ?_,?_,?_⟩,?_⟩
  · exact (hopen (j n)).isEmbedding.isCompact_iff.mpr ((himg n).symm ▸ (hK n).1)
  · intro n m hnm
    change Disjoint (σ (j n) '' L n) (σ (j m) '' L m)
    rw [himg,himg]
    exact hd hnm
  · change (q : ℝ) < ∑ n ∈ I, Ω.real (σ (j n) '' L n)
    simpa only [himg] using hgt
  · intro n
    change σ (j n) '' L n ⊆ V
    rw [himg]
    exact (hK n).2.trans inter_subset_right

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
