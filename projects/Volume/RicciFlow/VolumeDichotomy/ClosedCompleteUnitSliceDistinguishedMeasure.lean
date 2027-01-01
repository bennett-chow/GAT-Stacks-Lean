/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompleteUnitSlicePotential
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential

/-! # The actual distinguished probability from the complete unit-slice potential -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The potential determined on the completed unit slice recovers the actual
distinguished probability as the pushforward of its smooth-locus weighted volume.
The equality holds on every measurable set of the ambient physical slice. -/
theorem original_unit_probability_from_continuous_metric_potential
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : R.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    let ord : R.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    let non : R.times.Nontrivial := P.originalOpenPairs_nontrivial full none
    letI : SigmaCompactSpace (SliceManifold R.flow (-1) 4) :=
      SliceManifold.sigmaCompactSpace ord non
    let vol := riemannianVolumeMeasure (𝓡 4) _ (SliceManifold.metric R.flow (-1) 4)
    ∃ F : Q.flow.Slice ⟨-1,full.ge (by norm_num)⟩ → ℝ, Continuous F ∧
      (∀ x, F (e x) = distinguishedUnitPotential (Q := Q) 4 full (e x)) ∧
      (∀ y, W ≤ F y) ∧ LipschitzWith 1 (fun y => Real.sqrt (1 + (F y-W))) ∧
      (vol.withDensity (fun x => ENNReal.ofReal
        (Real.exp (-F (e x) - 2*Real.log (4*Real.pi))))).map e =
          Q.conjugate.probability ⟨-1,s.2.2⟩ := by
  intro R s e ord non sigma vol
  let : SigmaCompactSpace (SliceManifold R.flow (-1) 4) := sigma
  let : BorelSpace (SliceManifold R.flow (-1) 4) := borelSpace_borelOf _
  let μ : Measure (R.flow.Slice s) := R.conjugate.probability s
  let : IsProbabilityMeasure μ := (R.conjugate.probability s).property
  obtain ⟨F,cont,atRegular,floor,lip,_⟩ :=
    P.original_unit_distinguished_potential_continuous_extension hdim full pole conc future
      h17 hthree hε good W anchor
  refine ⟨F,cont,atRegular,floor,lip,?_⟩
  have times : R.times = Iio 0 := P.originalOpenPairs_times full none
  have hr : (-1 : ℝ) ∈ interior R.times := by rw [times,isOpen_Iio.interior_eq]; norm_num
  have before : ¬ IsGreatest R.times (-1) := by
    intro greatest
    have bad := greatest.2 (times.ge (show (-1/2 : ℝ) ∈ Iio 0 by norm_num))
    norm_num at bad
  obtain ⟨σ,_,ι,_,K,_,_,_,iso⟩ := P.exists_original_isometric_atlas_of_full_heat_mass
    full hdim pole conc future h17 hthree
  let t : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let V := P.originalAtlasSliceDomain σ K (-1) 4
  obtain ⟨_,_,mass,_⟩ := iso t
  have emb := SliceManifold.measurableEmbedding_toSlice (F := R.flow) (n := 4) ord non s.2
  have allMass : μ (range e) = 1 := by
    apply le_antisymm prob_le_one
    exact mass.ge.trans (measure_mono (show range (fun x : V => e x.val) ⊆ range e from
      fun _ ⟨x,hx⟩ => ⟨x.val,hx⟩))
  have live : ∀ᵐ y ∂μ, y ∈ range e := (mem_ae_iff_prob_eq_one emb.measurableSet_range).mpr allMass
  let k (x : SliceManifold R.flow (-1) 4) :=
    nonterminalDensity ord R.conjugate (x : R.flow.regularPart)
  have pos := (nativeSlice_distinguished_density_positive_and_smooth R ord hr 4).1
  have density (x : SliceManifold R.flow (-1) 4) :
      Real.exp (-F (e x) - 2*Real.log (4*Real.pi)) = k x := by
    have point := atRegular x
    change F (e x) = -Real.log (nonterminalDensity ord R.conjugate ⟨s,e x⟩) -
      (4 : ℝ)/2 * Real.log (4*Real.pi*(0-(-1))) at point
    rw [SliceManifold.mk_toSlice s.2 x] at point
    rw [point]
    convert Real.exp_log (pos x) using 1
    congr 1
    norm_num <;> ring
  have original : μ.comap e = vol.withDensity (fun x => ENNReal.ofReal (k x)) :=
    comap_toSlice_nonterminal_density ord non R.conjugate s.2 before 4
  change _ = μ
  simp_rw [density]
  rw [← original,emb.map_comap,Measure.restrict_eq_self_of_ae_mem live]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
