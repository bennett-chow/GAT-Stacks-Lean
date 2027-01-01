/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPhysicalPotentialMoments
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactMassUnion
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleMass

/-! # Mass and both potential moments on any common selection of physical rows -/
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

/-- A compact chart core may be tracked on any common further selection of
original rows, including finitely many early indices where a chart is absent.
The signed and squared observables on the limit use the same actual transition
measure as the convergent masses. -/
theorem original_strict_past_moving_potential_moments_on_given_rows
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
      rowMap i z = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) z)).val) :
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
    (∀ᶠ i in atTop, IsCompact (rowMap i '' C)) ∧ IntegrableOn F B μ ∧
      IntegrableOn (fun y => F y ^ 2) B μ ∧
      Tendsto (fun i => (ν i).real (rowMap i '' C)) atTop (𝓝 (μ.real B)) ∧
      Tendsto (fun i => ∫ y in rowMap i '' C, f i y ∂ν i) atTop (𝓝 (∫ y in B, F y ∂μ)) ∧
      Tendsto (fun i => ∫ y in rowMap i '' C, (f i y) ^ 2 ∂ν i) atTop
        (𝓝 (∫ y in B, (F y) ^ 2 ∂μ)) := by
  classical
  intro R τ μ B A F H ν f
  rcases C.eq_empty_or_nonempty with rfl | ⟨y₀, _⟩
  · have empty : B = ∅ := image_empty _
    rw [empty]
    have first : (∫ y in (∅ : Set (R.flow.Slice τ)), F y ∂μ) = 0 :=
      setIntegral_empty
    have second : (∫ y in (∅ : Set (R.flow.Slice τ)), (F y) ^ 2 ∂μ) = 0 :=
      setIntegral_empty
    have zeroMass : μ.real ∅ = 0 := by exact measureReal_empty
    refine ⟨.of_forall fun i => (by simp : IsCompact (rowMap i '' ∅)), integrableOn_empty,
      integrableOn_empty, ?_, ?_, ?_⟩ <;>
      simp only [image_empty, setIntegral_empty, measureReal_empty, first, second, zeroMass] <;>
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
  have mass := P.original_strict_past_moving_kernel_mass_on_prescribed_comparison full hH σ hσ K
    η hη s hs y₀ c hrow hmap x xs J hx hst (incl '' C) hc
  rw [proj] at mass
  obtain ⟨one, two, means, squares⟩ := P.original_physical_potential_moments_on_prescribed_compacts
    full hH σ hσ K η hη s hs y₀ c hrow hmap x xs J hx hst (incl '' C) hc
  have limImg : (K.lim.slice ⟨s, interior_subset hs⟩ ∘
      (Subtype.val : c.domain → K.lim.Carrier)) '' (incl '' C) = B := by
    exact (image_image (K.lim.slice ⟨s, interior_subset hs⟩) Subtype.val (incl '' C)).symm.trans
      (congrArg (fun Z => K.lim.slice ⟨s, interior_subset hs⟩ '' Z) proj)
  rw [limImg] at one two means squares
  have compact := (P.original_strict_past_mass_on_given_rows full hH σ θ hσ hθ K s hs
    C hC rowMap actual).1
  have sameK (i : ℕ) := congrArg (fun k => heatKernelOverOfLocallySmooth (P.metric k)
    ordConnected_Icc (P.ricciFlow k).locallySmooth) (congrFun hrow i)
  refine ⟨compact, one, two, (tendsto_add_atTop_iff_nat j).mp (mass.congr' ?_),
    (tendsto_add_atTop_iff_nat j).mp (means.congr' ?_),
    (tendsto_add_atTop_iff_nat j).mp (squares.congr' ?_)⟩ <;>
    filter_upwards [align] with i hi <;> simp only [hi, sameK, hrow, η, ν, f, H]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
