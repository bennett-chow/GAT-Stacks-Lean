/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPhysicalTruncatedPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactMassUnion
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleMass

/-! # The physical density cutoff on any original selection of chart representatives -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- On the prescribed rows all compact chart integrals of the density-truncated
physical potential converge, even if a finite number of rows miss the chart. -/
theorem original_truncated_potential_on_given_rows
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (s : ℝ) (hs : s ∈ interior K.lim.times)
    (x : (physicalRows[P,σ] none).flow.SpaceTime)
    (xs : ∀ i, (physicalRows[P,σ] (some i)).flow.SpaceTime) (J : Set ℝ)
    (hx : (physicalMaps[P,σ]).PointConvergesWithin
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).time)
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).point) J)
    (hst : s < (x.time : ℝ))
    (C : Set K.lim.Carrier) (hC : IsCompact C) (rowMap : ℕ → K.lim.Carrier → N)
    (actual : ∀ᶠ i in atTop, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ z,
      rowMap i z = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) z)).val) (δ : ℝ) :
    let R := physicalRows[P,σ] none
    let τ : R.times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
    let μ := R.flow.kernel τ x.time hst.le x.point
    let B := K.lim.slice ⟨s, interior_subset hs⟩ '' C
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((x.time : ℝ) - s))
    let F (y : R.flow.Slice τ) := -Real.log (R.flow.regularPartHeatKernel x ⟨τ, y⟩) - A
    let H i := heatKernelOverOfLocallySmooth (P.metric (σ (θ i))) ordConnected_Icc
      (P.ricciFlow (σ (θ i))).locallySmooth
    let ν i := conjugateKernelMeasure (P.metric (σ (θ i))) (H i)
      (xs (θ i)).time (xs (θ i)).point.val s
    let f i := kernelPotential (P.metric (σ (θ i))) (H i) s (xs (θ i)).time (xs (θ i)).point.val
    let cut (v : ℝ) := positiveSourceTimeTransition δ δ (Real.exp (-v)) * v
    IntegrableOn (fun y => cut (F y)) B μ ∧
      Tendsto (fun i => ∫ y in rowMap i '' C, cut (f i y) ∂ν i) atTop
        (𝓝 (∫ y in B, cut (F y) ∂μ)) := by
  classical
  intro R τ μ B A F H ν f cut
  rcases C.eq_empty_or_nonempty with rfl | ⟨y₀, _⟩
  · have empty : B = ∅ := image_empty _
    rw [empty]
    refine ⟨integrableOn_empty, ?_⟩
    simp only [image_empty, setIntegral_empty]
    exact tendsto_const_nhds
  obtain ⟨j, comp⟩ := P.original_strict_past_comparisons_on_fixed_subsequence full hH σ hσ
    (fun _ : Unit => K)
  obtain ⟨c, hW, hrow, hmap⟩ := comp θ hθ () s hs ⊤ ⟨y₀, Set.mem_univ _⟩
  let incl (z : K.lim.Carrier) : c.domain := ⟨z, by rw [hW]; exact Set.mem_univ _⟩
  have hincl : Continuous incl := continuous_id.subtype_mk _
  have hc := hC.image hincl
  have proj : Subtype.val '' (incl '' C) = C := by
    rw [image_image]
    exact image_id _
  have align : ∀ᶠ i in atTop, c.embed i '' (incl '' C) = rowMap (i+j) '' C := by
    filter_upwards [(tendsto_add_atTop_nat j).eventually actual] with i hi
    obtain ⟨_, hi⟩ := hi
    obtain ⟨_, hm⟩ := hmap i
    rw [image_image]
    exact image_congr fun z _ => (hm (incl z)).trans (hi z).symm
  let η (i : ℕ) := θ (i + j)
  have hη : StrictMono η := hθ.comp (strictMono_id.add_const j)
  obtain ⟨localInt, means⟩ := P.original_physical_truncated_potential_on_prescribed_compacts
    full hH σ hσ K η hη s hs y₀ c hrow hmap x xs J hx hst (incl '' C) hc δ
  have limImg : (K.lim.slice ⟨s, interior_subset hs⟩ ∘
      (Subtype.val : c.domain → K.lim.Carrier)) '' (incl '' C) = B := by
    exact (image_image (K.lim.slice ⟨s, interior_subset hs⟩) Subtype.val (incl '' C)).symm.trans
      (congrArg (fun Z => K.lim.slice ⟨s, interior_subset hs⟩ '' Z) proj)
  rw [limImg] at localInt means
  have sameK (i : ℕ) := congrArg (fun k => heatKernelOverOfLocallySmooth (P.metric k)
    ordConnected_Icc (P.ricciFlow k).locallySmooth) (congrFun hrow i)
  refine ⟨localInt, (tendsto_add_atTop_iff_nat j).mp (means.congr' ?_)⟩
  filter_upwards [align] with i hi
  simp only [hi, sameK, hrow, η, ν, f, H, cut]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
