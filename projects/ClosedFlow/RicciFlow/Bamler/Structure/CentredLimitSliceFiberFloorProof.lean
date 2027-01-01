/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSliceComponentSurvivalProof
import RicciFlow.Bamler.Structure.SliceSplitIdentitiesProof
import RicciFlow.Bamler.Structure.RegularLevelSmoothPathProof
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftChildren

/-! # Child 7a-3(i-b), the fiber floor on the slice manifold, from 7a-4

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
and the first half of line 7142. Units and pointing as in
`CentredLimitFiberSurvivalChildren.lean`: the centre `(pᵢ, zᵢ)` sits at shifted time `-1/2`.

* `centredLimitSliceComponentChartCover_of_identities` (**proved over 7a-2**): the frozen
  `CentredLimitSliceComponentChartCoverStatement` (7a-3(i-c-1),
  `CentredLimitSliceComponentSurvivalProof.lean`). `u = y∞ ∘ val` is smooth on
  `N = SliceManifold R.flow (-1/2) 4` with orthonormal gradients (the tie, 7a-2 and the proved
  `sliceSplitIdentities`), hence submersive (`scalarFamilySubmersiveAt_of_orthonormal`), so the
  proved `regularLevelSmoothPath` joins `s₀` to `x'` by a smooth path `γ` in `{u = 0}`. The
  slice-chart images whose charts contain the window `(-1/2 - 1/(m+2), -1/2 + 1/(m+2))` form an
  increasing open cover `W m` of `N`; the compact `γ([0, 1])` lies in one `W m`. The flow box over
  `W m` (`RegularChart.flowBox`) is the identity at `-1/2`, so `γ([0, 1])` is a preconnected
  subset of its chart fiber through `s₀`.
* `centredLimitSliceFiberFloor_of_floorLimit` (**proved over 7a-4 and 7a-2**): the frozen
  `CentredLimitSliceFiberFloorStatement` (7a-3(i-b)): the chart of the cover statement is a
  chart through `x∞` with `x'` in its fiber component through `x∞`; 7a-4 at that chart.

Both 7a-2 (`CentredLimitTieIdentitiesStatement`) and 7a-4 (`CentredLimitFiberFloorLimitStatement`)
are frozen Lane A nodes. No binder here is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`,
`hOther`, `hBoot`, a Nash transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity, `prop161_frontier`, `cor162_canonical_frontier`, `CentredPastRadiusFloor*`,
`*WindowCurvatureBound*`, `Enlarged*`, `CurvatureDecay*` or an all-`φ`/all-`Δ` hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 7a-3(i-c-1) over 7a-2: the slice component lies in one chart component through
`x∞`.** A smooth path `γ` from `s₀` to `x'` in the regular level `{y∞ ∘ val = 0}` of the slice
manifold; its compact image lies in the open set `W m` of slice points on charts over one common
window; the flow box over `W m` is the chart. -/
theorem centredLimitSliceComponentChartCover_of_identities
    (hid : CentredLimitTieIdentitiesStatement.{u} E) :
    CentredLimitSliceComponentChartCoverStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT s₀ hs₀ x' hx'
  obtain ⟨hI, hIn, -⟩ := iic_zero_window_facts hlim.2.1
  have hIt : R.times ∈ 𝓝 (-1 / 2 : ℝ) := by
    rw [hlim.2.1]
    exact Iic_mem_nhds (by norm_num)
  have hsm : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z' : SliceManifold R.flow (-1 / 2) 4 =>
      yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) := fun a =>
    contMDiff_sliceManifold_of_charts R.flow hIt (yfun a) fun c hc hint hcd =>
      (hT c hc hint hcd).1 a
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  have := SliceManifold.sigmaCompactSpace (F := R.flow) (t := (-1 / 2 : ℝ)) (n := 4) hI hIn
  obtain ⟨hON, -⟩ := sliceSplitIdentities R.flow hI hIn (-1 / 2) 4 2 hIt yfun
    (fun c hc hint hcd => hid hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
      hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd)
    (fun c hc hint hcd => (hT c hc hint hcd).1)
  obtain ⟨γ, hγ, hγ0, hγ1, hγz⟩ := regularLevelSmoothPath 4 2 (SliceManifold R.flow (-1 / 2) 4)
    (fun a z' => yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) hsm
    (fun x _ => scalarFamilySubmersiveAt_of_orthonormal (SliceManifold.metric R.flow (-1 / 2) 4)
      _ x fun a b => hON a b x) s₀ x' hx'
  -- the increasing open cover by slice-chart images over a common window
  let W : ℕ → Set (SliceManifold R.flow (-1 / 2) 4) := fun m =>
    ⋃ (c' : R.flow.RegularChart) (hop : (-1 / 2 : ℝ) ∈ c'.openTimes) (hd : c'.dim = 4)
      (_ : Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)) ⊆ c'.times),
      range (c'.toSliceManifold hop hd)
  have hWo : ∀ m, IsOpen (W m) := fun m =>
    isOpen_iUnion fun c' => isOpen_iUnion fun hop => isOpen_iUnion fun hd =>
      isOpen_iUnion fun _ => c'.isOpen_range_toSliceManifold hop hd
  have hWmono : Monotone W := by
    intro m m' hmm' x hx
    simp only [W, mem_iUnion] at hx ⊢
    obtain ⟨c', hop, hd, hw, hx⟩ := hx
    have hle : 1 / ((m' : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm' 2)
    refine ⟨c', hop, hd, (Ioo_subset_Ioo ?_ ?_).trans hw, hx⟩ <;> linarith
  have hWcov : ∀ x, ∃ m, x ∈ W m := by
    intro x
    have hop := x.mem_openTimes_regularChartAt
    have hn : x.regularChartAt.times ∈ 𝓝 (-1 / 2 : ℝ) := by
      rw [← nhdsWithin_eq_nhds.2 hIt]
      exact hop.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine ⟨m, ?_⟩
    simp only [W, mem_iUnion]
    refine ⟨_, hop, x.dim_regularChartAt, ?_, x.pointAt, x.toSliceManifold_pointAt⟩
    intro s hs
    apply hball
    have hle : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image hγ.continuous
  obtain ⟨m, hKm⟩ := hK.elim_directed_cover W hWo
    (fun x _ => mem_iUnion.2 (hWcov x)) hWmono.directed_le
  -- the flow box over `W m`
  have hε0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have hε2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let S : Opens (SliceManifold R.flow (-1 / 2) 4) := ⟨W m, hWo m⟩
  have hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hJI : Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)) ⊆ R.times := by
    rw [hlim.2.1]
    intro r hr
    exact show r ≤ 0 by linarith [hr.2]
  have ht : (-1 / 2 : ℝ) ∈ Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)) :=
    ⟨by linarith, by linarith⟩
  have hJ : ∀ r ∈ Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)),
      Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)) ∈ 𝓝[R.times] r :=
    fun r hr => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  have hsurv : ∀ x ∈ S, Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)) ⊆
      (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes (x : R.flow.regularPart) := by
    intro x hx r hr
    change x ∈ W m at hx
    simp only [W, mem_iUnion] at hx
    obtain ⟨c', hop, hd, hw, b, rfl⟩ := hx
    have hopen : ∀ s ∈ Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)),
        s ∈ c'.openTimes := fun s hs =>
      ⟨hw hs, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hw)⟩
    have hφ : c'.toRegularPartChart ∈ (R.flow.regularPartSpacetime hI hIn hcompat).atlas :=
      ⟨c', rfl⟩
    exact (RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := R.flow.regularPartSpacetime hI hIn hcompat) (φ := c'.toRegularPartChart) hφ b
      (hopen _ ht) (hopen r hr)).mem_survivalTimes
  have hself := RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ
    hsurv ht
  have hs₀S : s₀ ∈ S := hKm ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
  have hx'S : x' ∈ S := hKm ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
  have hP : IsPreconnected (Subtype.val ⁻¹' (γ '' Icc 0 1) : Set S) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert isPreconnected_Icc.image γ hγ.continuous.continuousOn using 1
    · ext x
      constructor
      · rintro ⟨x', hx', rfl⟩
        exact hx'
      · intro hx
        exact ⟨(⟨x, hKm hx⟩ : S), hx, rfl⟩
  refine ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv, ht, ?_, rfl,
    (⟨s₀, hs₀S⟩ : S), (hself _).trans hs₀, (⟨x', hx'S⟩ : S), ?_, hself _⟩
  · change (-1 / 2 : ℝ) ∈ interior (Ioo _ _)
    rw [interior_Ioo]
    exact ht
  · refine hP.subset_connectedComponentIn (x := (⟨s₀, hs₀S⟩ : S))
      ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
    rintro q'' ⟨t', -, ht'⟩ a
    change yfun a ((RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ
      hsurv).toSpaceTime (q'', ⟨-1 / 2, ht⟩)) = 0
    rw [hself q'', ← ht']
    exact hγz t' a

/-- **Child 7a-3(i-b) (`CentredLimitSliceFiberFloorStatement`) over 7a-4 and 7a-2.** The chart of
`centredLimitSliceComponentChartCover_of_identities` passes through `x∞` and carries `x'` in its
fiber component through `x∞`; 7a-4 at that chart gives the row points of radius `≥ 1/2`. -/
theorem centredLimitSliceFiberFloor_of_floorLimit
    (hfloor : CentredLimitFiberFloorLimitStatement.{u} E)
    (hid : CentredLimitTieIdentitiesStatement.{u} E) :
    CentredLimitSliceFiberFloorStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT s₀ hs₀ x' hx'
  obtain ⟨c, hc, hint, hcd, q, hq, q', hq', hq'x⟩ :=
    centredLimitSliceComponentChartCover_of_identities hid hdim A X e y w T₀ L z p B δ D h Y
      hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT s₀ hs₀ x' hx'
  obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ := hfloor hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd q hq q' hq'
  exact ⟨κ'', hκ'', xs, hrad, hq'x ▸ hxs⟩

end RicciFlow.Bamler.Structure
