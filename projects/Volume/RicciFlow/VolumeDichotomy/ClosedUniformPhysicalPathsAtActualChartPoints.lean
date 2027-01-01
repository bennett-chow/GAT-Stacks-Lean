/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermOnAnOpenChartInterval
import RicciFlow.VolumeDichotomy.ClosedRegularChartLifespanOnPhysicalTimeBands

/-! # A uniform physical existence interval near a point of a prescribed convergence chart -/
noncomputable section
open Set Filter Function Topology TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The duration is chosen before the starting spacetime point ranges over a
neighborhood in the actual regular part. Each path solves the calibrated physical
ODE on the full centered interval. -/
theorem uniform_physical_characteristics_near_chart_point
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (U : Opens K.lim.Carrier) {t : ℝ} (ht : t ∈ interior K.lim.times) (x : U) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let t' : K.lim.openTimes := ⟨t,interior_subset ht,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y : R.flow.regularPart in 𝓝 (K.lim.toRegularPartChart (x.val,t')),
      ∃ c : ℝ → R.flow.regularPart, c (y.val.time : ℝ) = y ∧
        ∀ q ∈ Ioo ((y.val.time : ℝ)-δ) ((y.val.time : ℝ)+δ),
          P.HasPhysicalCharacteristicAt htimes σ W c q := by
  classical
  intro R t'
  let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
  let f (r : ℝ) (y : U) := -Real.log (v (r,y.val)) -
    (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W
  let Z (r : ℝ) (y : U) := -gradientFun ((K.lim.metric r).restrictOpen U) (f r) y
  have smooth := P.tangent_regular_chart_characteristic_field_smooth hb htimes σ hσ K U W
  obtain ⟨l,u,lu,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  obtain ⟨δ,pos,physical⟩ := closedRegularChart_uniform_ode_interval Z lu x
    (smooth.mono (prod_mono sub Subset.rfl))
  let e (p : U × K.lim.openTimes) := K.lim.toRegularPartChart (p.1.val,p.2)
  have embedding : IsOpenEmbedding e :=
    K.lim.toRegularPartChart.isOpenEmbedding.comp
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id)
  have swap : Continuous (fun p : U × K.lim.openTimes => (p.2.val,p.1)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  refine ⟨δ,pos,?_⟩
  change ∀ᶠ y in 𝓝 (e (x,t')), _
  rw [← embedding.map_nhds_eq]
  change ∀ᶠ p : U × K.lim.openTimes in 𝓝 (x,t'), _
  filter_upwards [(swap.tendsto (x,t')) physical] with p h
  obtain ⟨inBand,γ,initial,velocity⟩ := h
  let J := Ioo ((p.2.val : ℝ)-δ) (p.2.val+δ)
  have mid : p.2.val ∈ J := ⟨by linarith,by linarith⟩
  have reg {q : ℝ} (hq : q ∈ J) : q ∈ interior K.lim.times := sub (inBand hq)
  have ot {q : ℝ} (hq : q ∈ J) : q ∈ K.lim.openTimes :=
    ⟨interior_subset (reg hq),mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (reg hq))⟩
  let c (q : ℝ) := if hq : q ∈ J then K.lim.toRegularPartChart ((γ q).val,⟨q,ot hq⟩) else e p
  refine ⟨c,?_,?_⟩
  · change c p.2.val = e p
    simp only [c,dite_eq_left mid,initial,e]
    rfl
  · intro q hq
    refine ⟨K,U,γ,reg hq,?_,?_⟩
    · filter_upwards [isOpen_Ioo.mem_nhds hq] with s hs
      exact velocity s hs
    · have window : ∀ᶠ z : (univ : Set ℝ) in 𝓝 ⟨q,mem_univ q⟩, z.val ∈ J :=
        continuous_subtype_val.continuousAt (isOpen_Ioo.mem_nhds hq)
      filter_upwards [window] with z hz
      exact ⟨interior_subset (reg hz),by simp only [c,dite_eq_left hz]; rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
