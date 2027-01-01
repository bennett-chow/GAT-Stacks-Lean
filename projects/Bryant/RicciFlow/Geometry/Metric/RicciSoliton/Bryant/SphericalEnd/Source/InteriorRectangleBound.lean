/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorRectangleCoordinates

/-! # Measured rectangle parity on the actual physical second-zoom sequence -/
noncomputable section
open Set Filter Topology MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving Function
open scoped Function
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


/-- Uniform source estimate on every compact family of failed regular rectangle queries.
The first term charges left endpoints outside the selected limit cores. Each other
term tends to zero as the retained heat mass tends to one. -/
theorem ZoomAtlas.rectangle_probability_bound (A : E.ZoomAtlas p) {s : ℝ} (hs : s < 0)
    {ns : ℕ → ℕ} (hm : StrictMono ns)
    (htw : ConvergesWithinOnCompacts (fun o => E.supportedPairs A.index (o.map ns))
      (A.terminalCorrespondence.reindex (Option.map ns)) ({0} ∪ {s}))
    (hc : ∀ n, s ∈ A.terminalCorrespondence.commonTimes (some (ns n)) none)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩ → Euc 4) (hj : Isometry j)
    (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ) (b : ℝ)
    (m : Measure (Euc 3)) (l r a : Measure ℝ)
    [IsProbabilityMeasure m] [IsProbabilityMeasure l] [IsProbabilityMeasure r]
    [IsProbabilityMeasure a]
    (hmvol : m ≪ volume) (hlvol : l ≪ volume)
    (d : ℝ≥0) (hdom : ∀ W : Set (Euc 3 × ℝ),
      (m.prod l) W ≤ (d:ℝ≥0∞)*(volume.prod volume) W ∧
      (m.prod r) W ≤ (d:ℝ≥0∞)*(volume.prod volume) W ∧
      (m.prod a) W ≤ (d:ℝ≥0∞)*(volume.prod volume) W) :
    ∃ k : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ≥0) (D : A.CompactCores ⟨s, hs.le⟩ q)
      (V : Set (Euc 3 × ℝ × ℝ × ℝ)), IsCompact V →
      (∀ v ∈ V, v.2.1 < v.2.2.1 ∧ v.2.2.2 ≤ b) →
      (∀ i ∈ D.finite, ∀ v ∈ V, ∀ x ∈ D.core i,
        let y := D.splitCoordinate A j T i x
        let f := A.potential (D.chartIndex i) s x
        y.1 = v.1 → (y.2 = v.2.1 → f < v.2.2.2) ∧
          (y.2 = v.2.2.1 → v.2.2.2 < f) ∧ (y.2 ∈ Icc v.2.1 v.2.2.1 → f ≠ v.2.2.2)) →
      let M := (fun v : Euc 3 × ℝ × ℝ × ℝ => (v.1, v.2.1)) '' V \ D.splitMarked A j T
      let S₀ := (k:ℝ≥0∞)^3 * ((k:ℝ≥0∞) * ENNReal.ofReal (C * (1-q)))
      let S₁ := (k:ℝ≥0∞)^3 * ENNReal.ofReal (C * Real.sqrt (1-q))
      (m.prod (l.prod (r.prod a))) V ≤ (m.prod l) M + d*S₀ + d*S₀ + d*S₁ := by
  classical
  let k₀ : ℝ≥0 := ((4:ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal) * (4 * 2)
  let k : ℝ≥0 := ‖T.toContinuousLinearMap‖₊ * k₀
  obtain ⟨C, hC, himages⟩ := E.eventually_omitted_coordinate_images hs b k k
  refine ⟨k, C, hC, ?_⟩
  intro q D V hV hVb htests
  let κ := ↥D.finite
  let i (w : κ) := D.chartIndex w
  let L (w : κ) := D.core w.val
  let χ (w : κ) := D.splitCoordinate A j T w.val
  let M := (fun v : Euc 3 × ℝ × ℝ × ℝ => (v.1, v.2.1)) '' V \ D.splitMarked A j T
  have hχ (w : κ) : Continuous (χ w) := T.continuous.comp (hj.continuous.comp
    ((A.chart (i w)).lim.isOpenEmbedding_slice_of_leftAccumulation _
      (isLeftAccumulationTime_Iic hs.le)).continuous)
  have hM : MeasurableSet M := (hV.image (continuous_fst.prodMk continuous_snd.fst)).isClosed
    |>.measurableSet.diff (isCompact_iUnion (fun w : κ => (D.compact w).image (hχ w))).measurableSet
  have hd : Pairwise (Disjoint on fun w : κ => ((A.chart (i w)).lim.slice
      ⟨s, interior_subset (D.interior_time w)⟩ '' L w :
          Set ((ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs.le⟩))) :=
    fun _ _ h => D.disjoint (Subtype.val_injective.ne h)
  have hc₀ := A.eventually_coordinates_on_finite_cores hs hm htw hc j hj i
    (fun w => interior_subset (D.interior_time w)) L (fun w => D.compact w) hd
  have hwin := (A.strictMono.tendsto_atTop.comp hm.tendsto_atTop).eventually
    (E.eventually_subset_window s 0 (fun _ h => h.2))
  have htestn := hm.tendsto_atTop.eventually (D.eventually_stage_height_tests A hs j hj T hV htests)
  obtain ⟨n, hn, hcap, htn, himg, hnw⟩ := (hc₀.and ((D.eventually_physical_capture A hs hm htw).and
    (htestn.and (((A.strictMono.tendsto_atTop.comp hm.tendsto_atTop).eventually himages).and
      hwin)))).exists
  obtain ⟨Q, hQ, heq, hLip⟩ := hn
  choose ha he using heq
  let nn := A.index (ns n)
  let g := (E.slabSolution nn).base.metric
  let f := kernelPotential g (E.zoomKernel nn) s 0 (E.point nn).val
  let Ω := E.physicalKernelMeasure nn s
  let hk := E.slab_kernel nn s 0 hs hnw
  let : IsProbabilityMeasure Ω := hk.isProbabilityMeasure_conjugate le_rfl hs.le le_rfl _
  have hf := kernelPotential_contMDiff hk le_rfl hs le_rfl (E.point nn).val
  let σ (u : κ) (x : (A.chart (i u)).lim.Carrier) : S.Space :=
    (((A.chart (i u)).chart (ns n)).slice ⟨s, ha u⟩ ((A.chart (i u)).toCarrier (ns n) x)).val
  let Z (x : S.Space) := (T (Q x)).1
  let w (x : S.Space) := (T (Q x)).2
  have hZ : ContMDiff (𝓡 4) (𝓡 3) ∞ Z :=
    ((ContinuousLinearMap.fst ℝ (Euc 3) ℝ).comp T.toContinuousLinearMap).contMDiff.comp hQ
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w :=
    ((ContinuousLinearMap.snd ℝ (Euc 3) ℝ).comp T.toContinuousLinearMap).contMDiff.comp hQ
  have hpLip (x y : S.Space) : edist (T (Q x)) (T (Q y)) ≤
      (k:ℝ≥0∞) * riemannianEDistOf (g s) x y := by
    calc
      _ ≤ (‖T.toContinuousLinearMap‖₊:ℝ≥0∞) * edist (Q x) (Q y) :=
        T.toContinuousLinearMap.lipschitzWith _ _
      _ ≤ _ := by
        have hh : edist (Q x) (Q y) ≤ (k₀:ℝ≥0∞) * riemannianEDistOf (g s) x y := by
          simpa only [k₀, ENNReal.coe_mul, ENNReal.coe_ofNat] using hLip x y
        simpa only [k, ENNReal.coe_mul, mul_assoc] using mul_le_mul_right hh
          (‖T.toContinuousLinearMap‖₊:ℝ≥0∞)
  let P := ⋃ u : κ, σ u '' L u
  have hPcore (u : κ) : A.physicalCore (i u) s (L u) (ns n) = σ u '' L u := by
    simp only [ZoomAtlas.physicalCore, dite_eq_left (ha u)]
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hP : P = ⋃ u ∈ D.finite, A.physicalCore (D.chartIndex u) s (D.core u) (ns n) := by
    change (⋃ u : κ, _) = _
    simp_rw [← hPcore]
    rw [iUnion_subtype]
  have hPc : IsCompact P := isCompact_iUnion (fun u : κ => hPcore u ▸ hcap.1 u u.2)
  have hsmall : Ω.real Pᶜ ≤ 1 - q := by
    rw [probReal_compl_eq_one_sub hPc.measurableSet, hP]
    exact sub_le_sub_left hcap.2.2.le _
  let N := Pᶜ ∩ f ⁻¹' Iic b
  let Side := (fun x => (Z x, w x)) '' N
  let Top := (fun x => (Z x, f x)) '' N
  obtain ⟨hS, hU, hsbound, htubound⟩ := himg Z w hZ.continuous hw
    (fun x y => (le_max_left _ _).trans (hpLip x y))
    (fun x y => (le_max_right _ _).trans (hpLip x y)) P hPc.isClosed
  let S₀ := (k:ℝ≥0∞)^3 * ((k:ℝ≥0∞) * ENNReal.ofReal (C * (1-q)))
  let S₁ := (k:ℝ≥0∞)^3 * ENNReal.ofReal (C * Real.sqrt (1-q))
  have hb₀ : (volume.prod volume) Side ≤ S₀ := hsbound.trans (mul_le_mul_right
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsmall hC)) _) _)
  have hb₁ : (volume.prod volume) Top ≤ S₁ := htubound.trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hC)) _)
  have hsep : Pairwise (Disjoint on fun u => χ u '' L u) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp (hd huv) (mem_image_of_mem _ hx)
      ⟨y, hy, hj.injective (T.injective hyx)⟩
  let : Nonempty S.Space := ⟨(E.point nn).val⟩
  have hpar := SphericalEnd.measure_event_le_of_parameterized_physical_cores
    (𝓡 4) Z w f hZ hw hf.continuous m l r a hmvol hlvol hV.measurableSet L χ σ
    (fun u => (T.injective.comp (hj.injective.comp
      ((A.chart (i u)).lim.injective_slice _))).injOn) hsep
    (fun u x hx => congrArg T (he u x hx)) hM hS hU
    (b := b) (fun x hx hx' => ⟨⟨x, ⟨hx, hx'⟩, rfl⟩, ⟨x, ⟨hx, hx'⟩, rfl⟩⟩)
    (fun v hv => ⟨(hVb v hv).1, (hVb v hv).2, fun hm => ⟨mem_image_of_mem _ hv, hm⟩⟩)
    (fun v hv u x hx hxu => by
      have hh := htn u.val u.2 v hv x hx hxu
      have htime : s ∈ ((A.chart (D.chartIndex u.val)).chart (ns n)).times := ha u
      simpa only [ZoomAtlas.physicalChartPotential, SmoothConvergence.pullFun,
        dite_eq_left htime, RegularChart.toSpaceTime_time, RegularChart.toSpaceTime_point] using hh)
  dsimp only
  exact hpar.trans (add_le_add
    (add_le_add (add_le_add_right ((hdom Side).1.trans (mul_le_mul_right hb₀ _)) _ |>
      (measure_union_le M Side).trans) ((hdom Side).2.1.trans (mul_le_mul_right hb₀ _)))
    ((hdom Top).2.2.trans (mul_le_mul_right hb₁ _)))

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
