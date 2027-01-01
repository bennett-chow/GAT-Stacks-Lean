/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalTangentScalarBracketMoments
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactMassUnion

/-! # Distinguished potential tests on any common original row selection -/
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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Compact images on one common original extraction retain their actual
masses and both distinguished potential moments. Finitely many early images
may be arbitrary; eventual compactness and every limiting integral are proved. -/
theorem original_distinguished_unit_moments_on_given_rows
    (full : Q.times = Iic 0)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (hs : (-1 : ℝ) ∈ interior K.lim.times)
    (C : Set K.lim.Carrier) (hC : IsCompact C) (rowMap : ℕ → K.lim.Carrier → N)
    (actual : ∀ᶠ i in atTop, ∃ hi : (-1 : ℝ) ∈ (K.chart (θ i)).times, ∀ y,
      rowMap i y = ((K.chart (θ i)).slice ⟨-1, hi⟩ (K.toCarrier (θ i) y)).val) :
    let R := P.originalOpenPairs none
    let hI := (P.original_strict_past_setting full hH).ordConnected_times none
    let τ : R.times := ⟨-1, K.lim.times_subset (interior_subset hs)⟩
    let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
    let B := K.lim.slice ⟨-1, interior_subset hs⟩ '' C
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1)))
    let F (y : R.flow.Slice τ) := -Real.log (nonterminalDensity hI R.conjugate ⟨τ,y⟩) - A
    let H i := heatKernelOverOfLocallySmooth (P.metric (σ (θ i))) ordConnected_Icc
      (P.ricciFlow (σ (θ i))).locallySmooth
    let ν i := P.sliceKernel (-1) (σ (θ i))
    let f i := kernelPotential (P.metric (σ (θ i))) (H i) (-1) 0 (P.pole (σ (θ i)))
    (∀ᶠ i in atTop, IsCompact (rowMap i '' C)) ∧ IntegrableOn F B μ ∧
      IntegrableOn (fun y => F y ^ 2) B μ ∧
      Tendsto (fun i => (ν i).real (rowMap i '' C)) atTop (𝓝 (μ.real B)) ∧
      Tendsto (fun i => ∫ y in rowMap i '' C, f i y ∂ν i) atTop (𝓝 (∫ y in B, F y ∂μ)) ∧
      Tendsto (fun i => ∫ y in rowMap i '' C, f i y ^ 2 ∂ν i) atTop
        (𝓝 (∫ y in B, F y ^ 2 ∂μ)) := by
  classical
  intro R hI τ μ B A F H ν f
  rcases C.eq_empty_or_nonempty with rfl | ⟨w, _⟩
  · have empty : B = ∅ := image_empty _
    rw [empty]
    refine ⟨.of_forall fun i => (by simp : IsCompact (rowMap i '' ∅)),
      integrableOn_empty, integrableOn_empty, ?_, ?_, ?_⟩ <;>
      simp only [image_empty, setIntegral_empty, measureReal_empty] <;>
      exact tendsto_const_nhds
  obtain ⟨j, comp⟩ := P.original_strict_past_comparisons_on_fixed_subsequence full hH σ hσ
    (fun _ : Unit => K)
  obtain ⟨c, hU, hrow, hmap⟩ := comp θ hθ () (-1) hs ⊤ ⟨w, mem_univ _⟩
  let incl (y : K.lim.Carrier) : c.domain := ⟨y, by rw [hU]; exact mem_univ _⟩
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
    exact image_congr fun y _ => (hm (incl y)).trans (hi y).symm
  let η (i : ℕ) := θ (i+j)
  have hη : StrictMono η := hθ.comp (strictMono_id.add_const j)
  obtain ⟨one, two, means, squares⟩ :=
    P.original_strict_past_distinguished_unit_potential_moments full hH σ hσ K η hη hs w c
      hrow hmap (incl '' C) hc
  have limImg : (K.lim.slice ⟨-1, interior_subset hs⟩ ∘
      (Subtype.val : c.domain → K.lim.Carrier)) '' (incl '' C) = B :=
    (image_image (K.lim.slice ⟨-1, interior_subset hs⟩) Subtype.val (incl '' C)).symm.trans
      (congrArg (fun Z => K.lim.slice ⟨-1, interior_subset hs⟩ '' Z) proj)
  rw [limImg] at one two means squares
  have compact := P.original_strict_past_mass_on_given_rows full hH σ θ hσ hθ K (-1) hs C hC
    rowMap actual
  have sameK (i : ℕ) := congrArg (fun k => heatKernelOverOfLocallySmooth (P.metric k)
    ordConnected_Icc (P.ricciFlow k).locallySmooth) (congrFun hrow i)
  refine ⟨compact.1, one, two, compact.2, (tendsto_add_atTop_iff_nat j).mp (means.congr' ?_),
    (tendsto_add_atTop_iff_nat j).mp (squares.congr' ?_)⟩ <;>
    filter_upwards [align] with i hi <;> simp only [hi, sameK, hrow, ν, f, H]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
