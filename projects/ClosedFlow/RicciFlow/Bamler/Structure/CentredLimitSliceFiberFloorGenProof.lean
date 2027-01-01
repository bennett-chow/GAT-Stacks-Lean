/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildrenProof
import RicciFlow.Bamler.Structure.CentredLimitSliceFiberFloorProof

/-! # Child (a3-i) in dimension `n`, the fiber floor on the slice manifold, over 7a-4

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
and the first half of line 7142. Target: `CentredLimitSliceFiberFloorStatementGen E n`
(`CentredLimitFiberTubeGenSplit.lean:111`), the port of the `n = 4`
`CentredLimitSliceFiberFloorStatement`, which is proved by
`centredLimitSliceFiberFloor_of_floorLimit` (`CentredLimitSliceFiberFloorProof.lean:182`) over
7a-2 and 7a-4. Here, with `n - 2` coordinates:

* `centredLimitSliceComponentChartCoverGen` (**proved**): the port of
  `centredLimitSliceComponentChartCover_of_identities` (`CentredLimitSliceFiberFloorProof.lean:60`)
  with the proved (a2) `centredLimitTieIdentitiesGen` in place of 7a-2: a smooth path in the
  regular level `{y∞ ∘ val = 0}` of `N = SliceManifold R.flow (-1/2) n`, its compact image in one
  slice-chart cover set `W m`, and the flow box over `W m`;
* `CentredLimitFiberFloorLimitStatementGen` (**open child**, 7a-4 in dimension `n`): the port of
  `CentredLimitFiberFloorLimitStatement` (`CentredLimitFiberSurvivalChildren.lean:306`, proved at
  `n = 4` by `centredLimitFiberFloorLimit`, `Prop171FourFrontierV12.lean:39`, over the lift tree
  `CentredLimitFiberFloorLimitProof.lean` + `CentredLimitFiberLiftChildren.lean`);
* `centredLimitSliceFiberFloorGen_of_floorLimit`: (a3-i) over that child;
* `centredLimitFiberTubeSurvivalGen_of_floorLimit`: (a3) over 7a-4-Gen, (a3-ii) and (a3-iii).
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

/-! ## The statements -/

/-- **7a-3(i-c-1) in dimension `n`: the slice component lies in one chart component through
`x∞`** (port of `CentredLimitSliceComponentChartCoverStatement`,
`CentredLimitSliceComponentSurvivalProof.lean:86`; Bamler III line 7142). With the binders of
(a3-i), every point `x'` of the component `Σ⁰∞` through `s₀` of `{y∞ ∘ val = 0}` in
`N = SliceManifold R.flow (-1/2) n` is `c(q', -1/2)` for a regular chart `c` of dimension `n` with
`-1/2` an interior chart time, through `x∞ = c(q, -1/2)`, with `q'` in the component through `q`
of the chart fiber. -/
def CentredLimitSliceComponentChartCoverStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ s₀ : SliceManifold R.flow (-1 / 2) n,
      ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    ∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) n |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      ∃ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times ∧ c.dim = n ∧ ∃ q : c.Carrier,
          c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∧
          ∃ q' ∈ connectedComponentIn
              {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
            c.toSpaceTime (q', ⟨-1 / 2, hc⟩) = ((x' : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child 7a-4 in dimension `n`: the fiber floor in the limit, chart form** (port of
`CentredLimitFiberFloorLimitStatement`, `CentredLimitFiberSurvivalChildren.lean:306`; Bamler III
line 7141 and the first half of line 7142, assumption (v) of `Lem_improve_rrm_10`). For every
tied `y∞` and every regular chart `c` of dimension `n` with `-1/2` an interior chart time and a
point `q` with `c(q, -1/2) = x∞`, every point `q'` of the component through `q` of the chart
fiber `{y∞ ∘ c(·, -1/2) = 0}` is, along a further subsequence `κ''`, a within-`C` limit of row
points `x'ᵢ` with `r_Rm(x'ᵢ, sᵢ) ≥ 1/2`.

*Why true.* As at `n = 4` (`centredLimitFiberFloorLimit_of_lift`, over the lifted paths
`CentredLimitFiberLiftStatement` and the proved length comparison `intrinsicFiberFloorCurve`),
with `n - 2` coordinates: a path `γ` from `q` to `q'` in the chart fiber (a regular level,
orthonormal gradients by (a2)) lifts by the implicit function theorem and the `C¹_loc` tie to
row curves in `{yᵢ(sᵢ, ·) = yᵢ(sᵢ, pᵢ)}` from `pᵢ` of length `≤ ℓ(γ) + 1 < Dᵢ` for large `i`;
the source floor `fiberFloorGen (n - 2)` (`IntrinsicFiberFloorAtGen` on the intrinsic `Dᵢ`-ball
about `pᵢ`, `CentredSplitRowsGen.floor`, `radius_tendsto`) gives `r_Rm ≥ 1/2` at their
endpoints. Size: the `n = 4` tree, `CentredLimitFiberFloorLimitProof.lean` (341 lines) and
`CentredLimitFiberLiftChildren.lean` (334 lines) over the proved `regularLevelSmoothPath`,
`centredLimitCentreCapture` and `chartwiseFiberPathLift`; port est. 300–450.
*Paper check.* Not vacuous (flat rows `ℝ² × ℝ^{n-2}`: the fiber is `ℝ² × {0}`, radius `∞`).
`n = 2`: `Fin 0`, the chart fiber is the whole chart slice and the floor holds on the whole
`Dᵢ`-ball. Restricting to the component through `x∞` is necessary. `κ''` and `x'ᵢ` depend on
`q'`. The radius is read at the centre time `sᵢ` of the source, where the floor binder sits. -/
def CentredLimitFiberFloorLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      ∀ q' ∈ connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
      ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧ ∃ xs : ∀ j, (X (φ (κ (κ' (κ'' j))))).data.M,
        (∀ j, ENNReal.ofReal (1 / 2) ≤
          curvatureRadius (X (φ (κ (κ' (κ'' j))))).data.S (xs j) (s (φ (κ (κ' (κ'' j)))))) ∧
        CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-! ## The chart cover, proved -/

/-- **7a-3(i-c-1) in dimension `n`, proved** (port of
`centredLimitSliceComponentChartCover_of_identities`). A smooth path `γ` from `s₀` to `x'` in the
regular level `{y∞ ∘ val = 0}` of the slice manifold; its compact image lies in the open set
`W m` of slice points on charts over one common window; the flow box over `W m` is the chart. -/
theorem centredLimitSliceComponentChartCoverGen {n : ℕ} :
    CentredLimitSliceComponentChartCoverStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT s₀ hs₀ x' hx'
  obtain ⟨hI, hIn, -⟩ := iic_zero_window_facts hlim.2.1
  have hIt : R.times ∈ 𝓝 (-1 / 2 : ℝ) := by
    rw [hlim.2.1]
    exact Iic_mem_nhds (by norm_num)
  have hsm : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z' : SliceManifold R.flow (-1 / 2) n =>
      yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) := fun a =>
    contMDiff_sliceManifold_of_charts R.flow hIt (yfun a) fun c hc hint hcd =>
      (hT c hc hint hcd).1 a
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have := SliceManifold.sigmaCompactSpace (F := R.flow) (t := (-1 / 2 : ℝ)) (n := n) hI hIn
  obtain ⟨hON, -⟩ := sliceSplitIdentities R.flow hI hIn (-1 / 2) n (n - 2) hIt yfun
    (fun c hc hint hcd => centredLimitTieIdentitiesGen hdim hn A X y s p B δ D h Y hent φ R C
      hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd)
    (fun c hc hint hcd => (hT c hc hint hcd).1)
  obtain ⟨γ, hγ, hγ0, hγ1, hγz⟩ := regularLevelSmoothPath n (n - 2)
    (SliceManifold R.flow (-1 / 2) n)
    (fun a z' => yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime)) hsm
    (fun x _ => scalarFamilySubmersiveAt_of_orthonormal (SliceManifold.metric R.flow (-1 / 2) n)
      _ x fun a b => hON a b x) s₀ x' hx'
  -- the increasing open cover by slice-chart images over a common window
  let W : ℕ → Set (SliceManifold R.flow (-1 / 2) n) := fun m =>
    ⋃ (c' : R.flow.RegularChart) (hop : (-1 / 2 : ℝ) ∈ c'.openTimes) (hd : c'.dim = n)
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
    have hn' : x.regularChartAt.times ∈ 𝓝 (-1 / 2 : ℝ) := by
      rw [← nhdsWithin_eq_nhds.2 hIt]
      exact hop.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn'
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine ⟨m, ?_⟩
    simp only [W, mem_iUnion]
    refine ⟨_, hop, x.dim_regularChartAt, ?_, x.pointAt, x.toSliceManifold_pointAt⟩
    intro r' hr'
    apply hball
    have hle : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr'.1, hr'.2]
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image hγ.continuous
  obtain ⟨m, hKm⟩ := hK.elim_directed_cover W hWo
    (fun x _ => mem_iUnion.2 (hWcov x)) hWmono.directed_le
  -- the flow box over `W m`
  have hε0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  let S : Opens (SliceManifold R.flow (-1 / 2) n) := ⟨W m, hWo m⟩
  have hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hJI : Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)) ⊆ R.times := by
    rw [hlim.2.1]
    intro r hr
    have hε2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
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
    have hopen : ∀ r' ∈ Ioo (-1 / 2 - 1 / ((m : ℝ) + 2)) (-1 / 2 + 1 / ((m : ℝ) + 2)),
        r' ∈ c'.openTimes := fun r' hr' =>
      ⟨hw hr', mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hr'.1 hr'.2) hw)⟩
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

/-! ## The assemblies -/

/-- **Child (a3-i) in dimension `n` over 7a-4-Gen** (port of
`centredLimitSliceFiberFloor_of_floorLimit`). The chart of
`centredLimitSliceComponentChartCoverGen` passes through `x∞` and carries `x'` in its fiber
component through `x∞`; 7a-4-Gen at that chart gives the row points of radius `≥ 1/2`. -/
theorem centredLimitSliceFiberFloorGen_of_floorLimit {n : ℕ}
    (hfloor : CentredLimitFiberFloorLimitStatementGen.{u} E n) :
    CentredLimitSliceFiberFloorStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT s₀ hs₀ x' hx'
  obtain ⟨c, hc, hint, hcd, q, hq, q', hq', hq'x⟩ :=
    centredLimitSliceComponentChartCoverGen hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ
      c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT s₀ hs₀ x' hx'
  obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ := hfloor hdim hn A X y s p B δ D h Y hent φ R C hlim
    κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd q hq q' hq'
  exact ⟨κ'', hκ'', xs, hrad, hq'x ▸ hxs⟩

/-- **(a3) in dimension `n` over 7a-4-Gen, (a3-ii) and (a3-iii).** -/
theorem centredLimitFiberTubeSurvivalGen_of_floorLimit {n : ℕ}
    (hfloor : CentredLimitFiberFloorLimitStatementGen.{u} E n)
    (hsv : CentredLimitSliceComponentSurvivalStatementGen.{u} E n)
    (hcomp : CentredLimitComponentForwardSurvivalStatementGen.{u} E n) :
    CentredLimitFiberTubeSurvivalStatementGen.{u} E n :=
  centredLimitFiberTubeSurvivalGen_of_floorSurvival
    (centredLimitSliceFiberFloorGen_of_floorLimit hfloor) hsv hcomp

end RicciFlow.Bamler.Structure
