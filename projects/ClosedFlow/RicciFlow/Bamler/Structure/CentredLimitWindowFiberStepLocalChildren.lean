/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberStepChildren
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelMembershipProof
import RicciFlow.Bamler.MetricFlow.SliceMetric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTransition
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialBoundedCurvatureAtDistance

/-! # Children of (κ3b-ii), the local lifting step, and its proof

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7131, 7140–7143. The frozen (κ3b-ii)
`CentredLimitWindowFiberStepLocalStatement` (`CentredLimitWindowFiberStepChildren.lean`) is
closed by `centredLimitWindowFiberStepLocal_of_children` over three generic children, all proved
here:

* (a) `WindowLinkWorldlineStatement` (`windowLinkWorldline`): two charts through one regular
  point at `-1/2`, both over `[-5/8, -1/2]`, agree at `-5/8` (uniqueness of worldlines,
  `RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent`, as in κ4b).
* (b) `SliceChartEDistLeStatement` (`sliceChartEDistLe`): slice maps do not increase distance,
  `d_{g_t}(ι a, ι b) ≤ d_{g'_t}(a, b)` (existing:
  `RegularChart.riemannianEDistOf_sliceMetric_le`).
* (c) `RiemannianUniformBallStatement` (`riemannianUniformBall`): in a Hausdorff Riemannian
  manifold, for `U ∈ 𝓝 p` there are `r > 0`
  and `V ∈ 𝓝 p` with `B(y, r) ⊆ U` for all `y ∈ V` (balls form a basis; triangle inequality).

## Refutation of the children (checked by hand)

(a): true; this is κ4b's argument (both endpoints regular, so `[-5/8, -1/2]` lies in the open
times of both charts, and `TransitionsTimeIndependent` from `H`-concentration). (b): true; a
local isometry preserves curve lengths. (c): true in every Riemannian manifold. None is vacuous
(flat `ℝ⁴`).

## The assembly

At a level point `q''`, `hsurv` at `t = -11/16` gives a chart `χ` over `[-11/16, -1/2]` through
`c(q'', -1/2)`, so `-5/8` is an interior time and `-1/2` a regular time of `χ`; `χ` has the same
metric at `-5/8` and `-1/2` (hypothesis, (κ3b-i)). For `q'` near `q''`, `c(q', -1/2) = χ(b', -1/2)`
and (a) gives `x' = χ(b', -5/8)`. For a fiber point `x₂` with `d_S(x', x₂) < ρ`:
`d_{g₋₅/₈}(x', x₂) ≤ d_S(x', x₂)`, so `x₂ = χ(b₂, -5/8)` with `d_χ(b', b₂) = d_{g₋₅/₈}(x', x₂)`
(`exists_riemannianEDistOf_sliceMetric_eq`, ball by (c)); `χ(b₂, -1/2) = c(q₂, -1/2)` (ball by
(c)); `d_c(q', q₂) = d_{g₋₁/₂}(ιc q', ιc q₂) ≤ d_χ(b', b₂)` by (b) and the constant metric. Finite
distance keeps `q₂` in the component of `q`, and `χ` links `q₂` to `x₂`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

/-! ## The three children -/

/-- **Child (a): uniqueness of worldlines over `[-5/8, -1/2]`.** -/
def WindowLinkWorldlineStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.flow.TransitionsTimeIndependent →
    ∀ (χ c_l : R.flow.RegularChart) (b : χ.Carrier) (b_l : c_l.Carrier)
      (h₁ : (-1 / 2 : ℝ) ∈ c_l.times) (h₂ : (-5 / 8 : ℝ) ∈ c_l.times)
      (hχ : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ χ.openTimes),
      uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.times →
      R.flow.IsRegularPoint (c_l.toSpaceTime (b_l, ⟨-1 / 2, h₁⟩)) →
      R.flow.IsRegularPoint (c_l.toSpaceTime (b_l, ⟨-5 / 8, h₂⟩)) →
      χ.toSpaceTime (b, ⟨-1 / 2, (hχ ⟨by norm_num, le_rfl⟩).1⟩) =
        c_l.toSpaceTime (b_l, ⟨-1 / 2, h₁⟩) →
      χ.toSpaceTime (b, ⟨-5 / 8, (hχ ⟨le_rfl, by norm_num⟩).1⟩) =
        c_l.toSpaceTime (b_l, ⟨-5 / 8, h₂⟩)

/-- **Child (b): slice maps do not increase distance.** -/
def SliceChartEDistLeStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (χ : F.RegularChart) {t : ℝ} {n : ℕ}
    (ht : t ∈ χ.openTimes) (hn : χ.dim = n) (a b : χ.Carrier),
    riemannianEDistOf (SliceManifold.metric F t n) (χ.toSliceManifold ht hn a)
      (χ.toSliceManifold ht hn b) ≤ riemannianEDistOf (χ.metric t) a b

/-- **Child (c): uniform small balls inside a neighbourhood.** -/
def RiemannianUniformBallStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M) (p : M)
    (U : Set M), U ∈ 𝓝 p → ∃ r : ℝ, 0 < r ∧ ∃ V ∈ 𝓝 p, ∀ y ∈ V, riemannianBallOf g y r ⊆ U

/-! ## Proofs of the children -/

/-- **Child (a), proved** (κ4b's worldline argument). -/
theorem windowLinkWorldline : WindowLinkWorldlineStatement.{u} := by
  intro R hTI χ c_l b b_l h₁ h₂ hχ hlI hreg12 hreg58 heq
  have hlIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hlI
  have hl12 : (-1 / 2 : ℝ) ∈ c_l.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c_l (b_l, ⟨-1 / 2, h₁⟩) hreg12
  have hl58 : (-5 / 8 : ℝ) ∈ c_l.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c_l (b_l, ⟨-5 / 8, h₂⟩) hreg58
  have hOl : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.openTimes := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · exact h1 ▸ hl58
    rcases eq_or_lt_of_le ht.2 with h2 | h2
    · exact h2 ▸ hl12
    exact ⟨hlIcc ht,
      mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hlIcc)⟩
  have hmem12 : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have hmem58 : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  exact RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI χ c_l hχ hOl hmem12
    hmem58 heq

/-- **Child (b), proved** (`RegularChart.riemannianEDistOf_sliceMetric_le`). -/
theorem sliceChartEDistLe : SliceChartEDistLeStatement.{u} :=
  fun _ χ _ _ ht hn a b => χ.riemannianEDistOf_sliceMetric_le ht hn a b

/-- **Child (c), proved.** -/
theorem riemannianUniformBall : RiemannianUniformBallStatement.{u} := by
  intro d M _ _ _ _ g p U hU
  obtain ⟨r, hr, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds g p hU
  refine ⟨r / 2, half_pos hr, {y | riemannianEDistOf g p y < ENNReal.ofReal (r / 2)},
    RicciFlow.Geometry.eventually_riemannianEDistOf_lt g p (ENNReal.ofReal_pos.2 (half_pos hr)),
    fun y hy z hz => hball ?_⟩
  change riemannianEDistOf g p z < ENNReal.ofReal r
  calc riemannianEDistOf g p z ≤ riemannianEDistOf g p y + riemannianEDistOf g y z :=
        riemannianEDistOf_triangle g p y z
    _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := ENNReal.add_lt_add hy hz
    _ = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]

/-! ## The assembly -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **(κ3b-ii) over (a), (b) and (c).** -/
theorem centredLimitWindowFiberStepLocal_of_children (ha : WindowLinkWorldlineStatement.{u})
    (hb : SliceChartEDistLeStatement.{u}) (hc : RiemannianUniformBallStatement.{u}) :
    CentredLimitWindowFiberStepLocalStatement.{u} E := by
  intro _ _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ _ c₀ q₀ hq₀ hc₀d hc₀t _ κ' _ c q hq
    _ hcd hint _ _ _ _ _ _ hsurv Lc _ ψ _ yS _ _ _ Φ _ _ _ _ hconst q'' hq''c hq''l
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  -- the chart `χ` over `[-11/16, -1/2]` through `c(q'', -1/2)`
  obtain ⟨χ, b'', h₁, -, hI, hb''⟩ := hsurv q'' hq''l (-11 / 16) ⟨by norm_num, by norm_num⟩
  have hIcc : Icc (-11 / 16 : ℝ) (-1 / 2) ⊆ χ.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI
  have huχ : uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ χ.times := by
    rw [uIcc_of_le (by norm_num)]
    exact fun t ht => hIcc ⟨by linarith [ht.1], ht.2⟩
  have hd : χ.dim = 4 := (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem χ c h₁ hq hb'').trans hcd
  have h12 : (-1 / 2 : ℝ) ∈ χ.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint χ (b'', ⟨-1 / 2, h₁⟩) (hb'' ▸ hreg q'')
  have hχO : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ χ.openTimes := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h2 | h2
    · exact h2 ▸ h12
    exact ⟨hIcc ⟨by linarith [ht.1], ht.2⟩, mem_nhdsWithin_of_mem_nhds
      (Filter.mem_of_superset (Icc_mem_nhds (by linarith [ht.1]) h2) hIcc)⟩
  have h58 : (-5 / 8 : ℝ) ∈ χ.openTimes := hχO ⟨le_rfl, by norm_num⟩
  have hc12 : (-1 / 2 : ℝ) ∈ c.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c (q, ⟨-1 / 2, hq⟩) (hreg q)
  have hmeq : χ.metric (-5 / 8) = χ.metric (-1 / 2) :=
    SmoothRiemannianMetric.ext_inner (hconst χ hd huχ)
  set ι5 := χ.toSliceManifold h58 hd with hι5
  set ι1 := χ.toSliceManifold h12 hd with hι1
  set ιc := c.toSliceManifold hc12 hcd with hιc
  have hb''c : ι1 b'' = ιc q'' := SliceManifold.ext (Subtype.ext hb'')
  -- the three uniform balls
  obtain ⟨r₁, hr₁, V₁, hV₁, hV₁s⟩ := hc 4 (SliceManifold R.flow (-5 / 8) 4)
    (SliceManifold.metric R.flow (-5 / 8) 4) (ι5 b'') (range ι5)
    ((χ.isOpen_range_toSliceManifold h58 hd).mem_nhds (mem_range_self b''))
  obtain ⟨r₂, hr₂, V₂, hV₂, hV₂s⟩ := hc 4 (SliceManifold R.flow (-1 / 2) 4)
    (SliceManifold.metric R.flow (-1 / 2) 4) (ιc q'') (range ιc)
    ((c.isOpen_range_toSliceManifold hc12 hcd).mem_nhds (mem_range_self q''))
  obtain ⟨r₃, hr₃, V₃, hV₃, hV₃s⟩ := hc χ.dim χ.Carrier (χ.metric (-5 / 8)) b'' (ι1 ⁻¹' range ιc)
    (((c.isOpen_range_toSliceManifold hc12 hcd).preimage
      (χ.continuous_toSliceManifold h12 hd)).mem_nhds ⟨q'', hb''c.symm⟩)
  have hV : V₃ ∩ ι5 ⁻¹' V₁ ∈ 𝓝 b'' :=
    inter_mem hV₃ ((χ.continuous_toSliceManifold h58 hd).continuousAt.preimage_mem_nhds hV₁)
  have hV' : ι1 '' (V₃ ∩ ι5 ⁻¹' V₁) ∈ 𝓝 (ιc q'') := by
    rw [← hb''c]
    exact (χ.isOpenEmbedding_toSliceManifold h12 hd).image_mem_nhds.2 hV
  have : LocallyConnectedSpace c.Carrier :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c.dim)) (M := c.Carrier)
  have hcomp : connectedComponent q ∈ 𝓝 q'' := by
    rw [connectedComponent_eq hq''c]
    exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hιcc := (c.continuous_toSliceManifold hc12 hcd).continuousAt (x := q'')
  refine ⟨connectedComponent q ∩ ιc ⁻¹' V₂ ∩ ιc ⁻¹' (ι1 '' (V₃ ∩ ι5 ⁻¹' V₁)),
    inter_mem (inter_mem hcomp (hιcc.preimage_mem_nhds hV₂)) (hιcc.preimage_mem_nhds hV'),
    min (ENNReal.ofReal r₁) (min (ENNReal.ofReal r₂) (ENNReal.ofReal r₃)),
    lt_min (ENNReal.ofReal_pos.2 hr₁) (lt_min (ENNReal.ofReal_pos.2 hr₂)
      (ENNReal.ofReal_pos.2 hr₃)), ?_⟩
  rintro q' ⟨⟨hq'c, hq'V₂⟩, b', ⟨hb'V₃, hb'V₁⟩, hb'eq⟩ x' x₂ ⟨c_l, b_l, hl₁, hl₂, hlI, hl12, hl58⟩
    - - hdS
  -- (a): `x' = χ(b', -5/8)`
  have hb'st : χ.toSpaceTime (b', ⟨-1 / 2, (hχO ⟨by norm_num, le_rfl⟩).1⟩) =
      c_l.toSpaceTime (b_l, ⟨-1 / 2, hl₁⟩) :=
    (congrArg (fun s : SliceManifold R.flow (-1 / 2) 4 =>
      ((s : R.flow.regularPart) : R.flow.SpaceTime)) hb'eq).trans hl12.symm
  have hx' : ι5 b' = (x' : SliceManifold R.flow (-5 / 8) 4) :=
    SliceManifold.ext (Subtype.ext ((ha R hTI χ c_l b' b_l hl₁ hl₂ hχO hlI
      (hl12 ▸ hreg q') (hl58 ▸ ((x' : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
      hb'st).trans hl58))
  -- distances
  have hS : riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4) (ι5 b')
      (x₂ : SliceManifold R.flow (-5 / 8) 4) ≤
      riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂ := by
    rw [hx']
    exact riemannianEDistOf_le_restrictOpen (SliceManifold.metric R.flow (-5 / 8) 4)
      (windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂
  have hlt := lt_of_le_of_lt hS hdS
  obtain ⟨b₂, hb₂, hdb⟩ := χ.exists_riemannianEDistOf_sliceMetric_eq h58 hd b' (hV₁s _ hb'V₁)
    (lt_of_lt_of_le hlt (min_le_left _ _))
  have hb₂B : b₂ ∈ riemannianBallOf (χ.metric (-5 / 8)) b' r₃ := by
    change riemannianEDistOf (χ.metric (-5 / 8)) b' b₂ < ENNReal.ofReal r₃
    rw [hdb]
    exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨q₂, hq₂⟩ : b₂ ∈ ι1 ⁻¹' range ιc := hV₃s b' hb'V₃ hb₂B
  have hle : riemannianEDistOf (SliceManifold.metric R.flow (-1 / 2) 4) (ιc q') (ιc q₂) ≤
      riemannianEDistOf (χ.metric (-5 / 8)) b' b₂ := by
    rw [← hb'eq, hq₂, hmeq]
    exact hb R.flow χ h12 hd b' b₂
  obtain ⟨w₂, hw₂, hdw⟩ := c.exists_riemannianEDistOf_sliceMetric_eq hc12 hcd q'
    (hV₂s _ hq'V₂) (p := ιc q₂)
    (lt_of_le_of_lt hle (by
      rw [hdb]
      exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))))
  rw [c.injective_toSliceManifold hc12 hcd hw₂] at hdw
  have hfin : riemannianEDistOf (c.metric (-1 / 2)) q' q₂ ≤
      riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂ := by
    rw [hdw]
    exact hle.trans (hdb.le.trans hS)
  refine ⟨q₂, ?_, ⟨χ, b₂, h₁, h58.1, huχ, ?_, ?_⟩, hfin⟩
  · rw [connectedComponent_eq hq'c]
    exact mem_connectedComponent_of_riemannianEDistOf_lt_top _
      (lt_of_le_of_lt hfin (lt_of_lt_of_le hdS le_top))
  · exact (congrArg (fun s : SliceManifold R.flow (-1 / 2) 4 =>
      ((s : R.flow.regularPart) : R.flow.SpaceTime)) hq₂).symm
  · exact congrArg (fun s : SliceManifold R.flow (-5 / 8) 4 =>
      ((s : R.flow.regularPart) : R.flow.SpaceTime)) hb₂

/-- **(κ3b-ii), proved.** -/
theorem centredLimitWindowFiberStepLocal : CentredLimitWindowFiberStepLocalStatement.{u} E :=
  centredLimitWindowFiberStepLocal_of_children windowLinkWorldline sliceChartEDistLe
    riemannianUniformBall

/-- **(κ3) over (κ1)**, with (κ3a), (κ3b-i) and (κ3b-ii) proved. -/
theorem centredLimitWindowFiberClosed_of_constancy
    (h1 : CentredLimitWindowFiberConstancyStatement.{u} E) :
    CentredLimitWindowFiberClosedStatement.{u} E :=
  centredLimitWindowFiberClosed_of_stepLocal h1 centredLimitWindowFiberStepLocal

end RicciFlow.Bamler.Structure
