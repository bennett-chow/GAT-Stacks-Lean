/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberStepLocalChildren

/-! # Child (κ3-Gen) of (α3a′-Gen): the linked fiber points are closed in the fiber, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7131 and 7140–7143. Target: `CentredLimitWindowFiberClosedStatementGen E n`
(`CentredLimitWindowFiberOriginGenSplit.lean`), a port of the proved `n = 4` (κ3)
`CentredLimitWindowFiberClosedStatement`, whose tree is

* the assembly `centredLimitWindowFiberClosed_of_children` (`CentredLimitWindowFiberClosedProof`),
* (κ3a) chains, from the generic `windowFiberChain_of_orthonormal`
  (`CentredLimitWindowFiberChainProof.lean:48`, `Fin 2`),
* (κ3b-i) `windowChartMetricConstancy` (`CentredLimitWindowFiberStepChildren.lean:117`),
* (κ3b-ii) `centredLimitWindowFiberStepLocal_of_children`
  (`CentredLimitWindowFiberStepLocalChildren.lean:146`) over the generic, proved, dimension-free
  `windowLinkWorldline`, `sliceChartEDistLe`, `riemannianUniformBall` (reused unchanged).

## This file

* (κ3a-Gen) `WindowFiberChainOrthonormalStatementGen`: the generic chain lemma with `k`
  coordinates (open child; port of `windowFiberChain_of_orthonormal`, `Fin 2 ↦ Fin k`).
* (κ3b-i-Gen) `windowChartMetricConstancyGen`, **proved** (port, `c'.dim = n`).
* (κ3b-ii-Gen) `CentredLimitWindowFiberStepLocalStatementGen`, stated with only the hypotheses its
  `n = 4` proof uses, and **proved** (`centredLimitWindowFiberStepLocalGen`, `4 ↦ n`).
* The glue `centredLimitWindowFiberClosedGen_of_children` (port of the `n = 4` assembly; (κ1)
  enters as the hypothesis `hcon` of the Gen statement) and
  `centredLimitWindowFiberClosedGen_of_chain` (over (κ3a-Gen) only).

No step uses `n = 4`; `n = 2` gives `Fin 0` coordinates, where every point is a level point.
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

/-! ## (κ3a-Gen): generic fiber chains with `k` coordinates (open child) -/

/-- **Child (κ3a-Gen): generic fiber chains of bounded length, `k` coordinates.** On a Riemannian
manifold, if `y₁, …, y_k` are smooth with orthonormal gradients, every point `a` of the level set
of `ȳ = (y₁, …, y_k)` through `x`, near `x`, is joined to `x` by chains in the level set of every
mesh `ρ > 0` and total length `≤ C`, with `C` independent of `ρ`.

*Why true.* In the chart at `x`, `G = ȳ ∘ φ⁻¹ : ℝᵈ → ℝᵏ` has surjective derivative at `φ x`
(`dG(∇y_b) = e_b` by orthonormality), so the implicit function theorem gives a Lipschitz
parametrization `ψ` of the level set near `x` by `ker G'`; the chain `φ⁻¹(ψ(sᵢ u))`,
`sᵢ = (m - i)/m`, has steps `≤ c‖u‖/m` by the local comparison of `d_g` with the chart norm.
`k = 0`: `G'` maps onto `ℝ⁰`, the level set is a neighbourhood of `x`, segments in the chart.
*Port of* `windowFiberChain_of_orthonormal` (`CentredLimitWindowFiberChainProof.lean:48`,
`Fin 2 ↦ Fin k`, `windowVec ↦ windowVecGen`, the surjectivity witness `∑_b c_b ∇y_b` over
`Fin k`). *Size.* ~190 lines. -/
def WindowFiberChainOrthonormalStatementGen : Prop :=
  ∀ (d k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [RegularSpace M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (yS : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    ∀ x : M, ∀ᶠ a in 𝓝 x, windowVecGen yS a = windowVecGen yS x → ∃ C : ℝ, ∀ ρ : ℝ≥0∞, 0 < ρ →
      ∃ (m : ℕ) (zs : ℕ → M), zs 0 = a ∧ zs m = x ∧
        (∀ i, windowVecGen yS (zs i) = windowVecGen yS x) ∧
        (∀ i < m, riemannianEDistOf g (zs i) (zs (i + 1)) < ρ) ∧
        ∑ i ∈ Finset.range m, riemannianEDistOf g (zs i) (zs (i + 1)) ≤ ENNReal.ofReal C

/-! ## (κ3b-i-Gen): metric constancy along a window chart, proved -/

section Generic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A metric with `Rm = 0` at `x` has `Ric = 0` at `x` (copy of the private
`windowStep_ricci_eq_zero`). -/
private theorem windowStepGen_ricci_eq_zero [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (x : M) (hRm : metricRm04At g x = 0) (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w = 0 := by
  have hvv : ∀ v : TangentSpace I x, ricciTensor (I := I) g x v v = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp
    let : Nontrivial E' := ⟨⟨v, 0, hv⟩⟩
    let : NeZero (Module.finrank ℝ E') := ⟨(Module.finrank_pos (R := ℝ) (M := E')).ne'⟩
    have hvpos : 0 < g.inner x v v := g.pos x v hv
    obtain ⟨e, hON, hperp⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_perp_pos (I := I) g x v hvpos
    rw [← DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_eq_sum_perp
      (I := I) g x v hvpos e hON hperp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [g.symm x, ← DifferentialGeometry.rm04_eq_inner_riem]
    simp [metricRm04StandardAt, hRm]
  have hpol := hvv (v + w)
  simp only [map_add, FunLike.coe_add, Pi.add_apply] at hpol
  rw [hvv v, hvv w, ricciTensor_symm g x w v] at hpol
  linarith

/-- A Ricci flow with `Ric = 0` on `[a, b)` has the same metric at `a` and `b` (copy of the
private `windowStep_metric_const`). -/
private theorem windowStepGen_metric_const (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hric : ∀ s ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      ricciTensor (I := I) (g s) x v w = 0)
    (x : M) (v w : TangentSpace I x) : (g a).inner x v w = (g b).inner x v w := by
  have hcont : ContinuousOn (fun r => (g r).inner x v w) (Icc a b) := fun t ht =>
    ((hg.equation t (hJ ht) x v w).continuousWithinAt).mono hJ
  have hder : ∀ t ∈ Ico a b, HasDerivWithinAt (fun r => (g r).inner x v w) 0 (Ici t) t := by
    intro t ht
    have h := hg.equation t (hJ (Ico_subset_Icc_self ht)) x v w
    rw [hric t ht x v w, mul_zero] at h
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE ht.2) fun r hr => hJ ⟨ht.1.trans hr.1, hr.2⟩
  exact (constant_of_has_deriv_right_zero hcont hder b (right_mem_Icc.2 hab)).symm

end Generic

/-- **Child (κ3b-i-Gen): metric constancy along a window chart** (Bamler III line 7138, `Rm = 0`
before `-1/2`). Port of `WindowChartMetricConstancyStatement` with `c'.dim = n`. -/
def WindowChartMetricConstancyStatementGen (n : ℕ) : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))),
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ c' : R.flow.RegularChart, c'.dim = n → uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      ∀ (q : c'.Carrier) (v w : TangentSpace (𝓡 c'.dim) q),
        (c'.metric (-5 / 8)).inner q v w = (c'.metric (-1 / 2)).inner q v w

/-- **Child (κ3b-i-Gen), proved** (port of `windowChartMetricConstancy`). -/
theorem windowChartMetricConstancyGen (n : ℕ) : WindowChartMetricConstancyStatementGen.{u} n := by
  intro R hRm c' hd hsub q v w
  rw [uIcc_of_le (by norm_num)] at hsub
  exact windowStepGen_metric_const c'.metric c'.isRicciFlowOn (by norm_num) hsub
    (fun s hs x v w => windowStepGen_ricci_eq_zero _ x
      (hRm c' s (hsub (Ico_subset_Icc_self hs)) hs.2 hd x) v w) q v w

/-! ## (κ3b-ii-Gen): the uniform lifting step, proved -/

/-- **Child (κ3b-ii-Gen): the uniform lifting step over constant window metrics** (Bamler III
lines 7131, 7140–7143). Port of `CentredLimitWindowFiberStepLocalStatement` with `4 ↦ n`, keeping
only the hypotheses its proof uses: time-independent transitions (from `IsLimitRowSlabLimit`),
`c.dim = n`, `-1/2 ∈ interior c.times`, the survival charts `hsurv`, and the conclusion of
(κ3b-i-Gen). Every level point `q''` of the component of `q` has a neighbourhood `W` and a step
`ρ > 0` such that a slice point `x₂` within `ρ` of a point `x'` linked to `q' ∈ W` is linked to a
point `q₂` of the component of `q` with `d_c(q', q₂) ≤ d_S(x', x₂)`.

*Why true.* `hsurv` at `-11/16` gives a chart `χ` over `[-11/16, -1/2]` through `c(q'', -1/2)`,
of dimension `n`, with the same metric at `-5/8` and `-1/2`; worldline uniqueness identifies a
point linked to `q'` near `q''` with `χ(b', -5/8)`; slice maps of charts are local isometries
onto open sets, so uniform small balls give `q₂`. Proved: `centredLimitWindowFiberStepLocalGen`. -/
def CentredLimitWindowFiberStepLocalStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] (R : MetricFlowPair.{u} (Iic (0 : ℝ))),
    R.flow.TransitionsTimeIndependent →
  ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = n)
    (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times) (c : R.flow.RegularChart) (q : c.Carrier)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
    c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
    (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
      ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
        c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    (∀ c' : R.flow.RegularChart, c'.dim = n → uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      ∀ (q₁ : c'.Carrier) (v w : TangentSpace (𝓡 c'.dim) q₁),
        (c'.metric (-5 / 8)).inner q₁ v w = (c'.metric (-1 / 2)).inner q₁ v w) →
    ∀ q'' : c.Carrier, q'' ∈ connectedComponent q → (∀ a, yinf a q'' = 0) →
      ∃ W ∈ 𝓝 q'', ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ q' ∈ W,
        ∀ x' x₂ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        WindowFiberLinkGen c hq q' (x' : SliceManifold R.flow (-5 / 8) n) → riemannianEDistOf
          (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) x' x₂ < ρ →
        ∃ q₂ : c.Carrier, q₂ ∈ connectedComponent q ∧
          WindowFiberLinkGen c hq q₂ (x₂ : SliceManifold R.flow (-5 / 8) n) ∧
          riemannianEDistOf (c.metric (-1 / 2)) q' q₂ ≤ riemannianEDistOf
            (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) x' x₂

/-- **(κ3b-ii-Gen), proved** (port of `centredLimitWindowFiberStepLocal_of_children`, over the
proved generic `windowLinkWorldline`, `sliceChartEDistLe`, `riemannianUniformBall`). -/
theorem centredLimitWindowFiberStepLocalGen (n : ℕ) :
    CentredLimitWindowFiberStepLocalStatementGen.{u} n := by
  intro _ R hTI c₀ q₀ hc₀d hc₀t c q hq yinf hcd hint hsurv hconst q'' hq''c hq''l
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
  have hd : χ.dim = n := (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem χ c h₁ hq hb'').trans hcd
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
  obtain ⟨r₁, hr₁, V₁, hV₁, hV₁s⟩ := riemannianUniformBall n (SliceManifold R.flow (-5 / 8) n)
    (SliceManifold.metric R.flow (-5 / 8) n) (ι5 b'') (range ι5)
    ((χ.isOpen_range_toSliceManifold h58 hd).mem_nhds (mem_range_self b''))
  obtain ⟨r₂, hr₂, V₂, hV₂, hV₂s⟩ := riemannianUniformBall n (SliceManifold R.flow (-1 / 2) n)
    (SliceManifold.metric R.flow (-1 / 2) n) (ιc q'') (range ιc)
    ((c.isOpen_range_toSliceManifold hc12 hcd).mem_nhds (mem_range_self q''))
  obtain ⟨r₃, hr₃, V₃, hV₃, hV₃s⟩ := riemannianUniformBall χ.dim χ.Carrier (χ.metric (-5 / 8)) b''
    (ι1 ⁻¹' range ιc) (((c.isOpen_range_toSliceManifold hc12 hcd).preimage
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
    hdS
  -- worldline uniqueness: `x' = χ(b', -5/8)`
  have hb'st : χ.toSpaceTime (b', ⟨-1 / 2, (hχO ⟨by norm_num, le_rfl⟩).1⟩) =
      c_l.toSpaceTime (b_l, ⟨-1 / 2, hl₁⟩) :=
    (congrArg (fun s : SliceManifold R.flow (-1 / 2) n =>
      ((s : R.flow.regularPart) : R.flow.SpaceTime)) hb'eq).trans hl12.symm
  have hx' : ι5 b' = (x' : SliceManifold R.flow (-5 / 8) n) :=
    SliceManifold.ext (Subtype.ext ((windowLinkWorldline R hTI χ c_l b' b_l hl₁ hl₂ hχO hlI
      (hl12 ▸ hreg q') (hl58 ▸ ((x' : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
      hb'st).trans hl58))
  -- distances
  have hS : riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) n) (ι5 b')
      (x₂ : SliceManifold R.flow (-5 / 8) n) ≤
      riemannianEDistOf (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        x' x₂ := by
    rw [hx']
    exact riemannianEDistOf_le_restrictOpen (SliceManifold.metric R.flow (-5 / 8) n)
      (windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) x' x₂
  have hlt := lt_of_le_of_lt hS hdS
  obtain ⟨b₂, hb₂, hdb⟩ := χ.exists_riemannianEDistOf_sliceMetric_eq h58 hd b' (hV₁s _ hb'V₁)
    (lt_of_lt_of_le hlt (min_le_left _ _))
  have hb₂B : b₂ ∈ riemannianBallOf (χ.metric (-5 / 8)) b' r₃ := by
    change riemannianEDistOf (χ.metric (-5 / 8)) b' b₂ < ENNReal.ofReal r₃
    rw [hdb]
    exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨q₂, hq₂⟩ : b₂ ∈ ι1 ⁻¹' range ιc := hV₃s b' hb'V₃ hb₂B
  have hle : riemannianEDistOf (SliceManifold.metric R.flow (-1 / 2) n) (ιc q') (ιc q₂) ≤
      riemannianEDistOf (χ.metric (-5 / 8)) b' b₂ := by
    rw [← hb'eq, hq₂, hmeq]
    exact sliceChartEDistLe R.flow χ h12 hd b' b₂
  obtain ⟨w₂, hw₂, hdw⟩ := c.exists_riemannianEDistOf_sliceMetric_eq hc12 hcd q'
    (hV₂s _ hq'V₂) (p := ιc q₂)
    (lt_of_le_of_lt hle (by
      rw [hdb]
      exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))))
  rw [c.injective_toSliceManifold hc12 hcd hw₂] at hdw
  have hfin : riemannianEDistOf (c.metric (-1 / 2)) q' q₂ ≤
      riemannianEDistOf (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        x' x₂ := by
    rw [hdw]
    exact hle.trans (hdb.le.trans hS)
  refine ⟨q₂, ?_, ⟨χ, b₂, h₁, h58.1, huχ, ?_, ?_⟩, hfin⟩
  · rw [connectedComponent_eq hq'c]
    exact mem_connectedComponent_of_riemannianEDistOf_lt_top _
      (lt_of_le_of_lt hfin (lt_of_lt_of_le hdS le_top))
  · exact (congrArg (fun s : SliceManifold R.flow (-1 / 2) n =>
      ((s : R.flow.regularPart) : R.flow.SpaceTime)) hq₂).symm
  · exact congrArg (fun s : SliceManifold R.flow (-5 / 8) n =>
      ((s : R.flow.regularPart) : R.flow.SpaceTime)) hb₂

/-! ## The assembly -/

/-- Riemannian distance is finite within a connected component (copy of the private
`windowFiberClosed_edist_ne_top`). -/
private theorem windowFiberClosedGen_edist_ne_top {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) {x z : M} (hz : z ∈ connectedComponent x) :
    riemannianEDistOf g x z ≠ ⊤ := by
  have hnear : ∀ {O w : M}, riemannianEDistOf g O w ≠ ⊤ →
      ∀ᶠ w' in 𝓝 w, riemannianEDistOf g O w' ≠ ⊤ := by
    intro O w hw
    have h := eventually_riemannianEDistOf_ne_top (P := Unit) (fun _ => g) g (τ := ()) hw
    exact ((continuous_const.prodMk continuous_id).tendsto w).eventually h
  have hA : IsClopen {w | riemannianEDistOf g x w ≠ ⊤} := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun w hw => hnear hw⟩
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw => ?_)
    have hww : riemannianEDistOf g w w ≠ ⊤ := by rw [riemannianEDistOf_self]; simp
    filter_upwards [hnear hww] with w' hw' hxw'
    refine hw (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hxw', ?_⟩)
      (riemannianEDistOf_triangle g x w' w))
    rwa [riemannianEDistOf_comm]
  have hx : x ∈ {w | riemannianEDistOf g x w ≠ ⊤} := by
    change riemannianEDistOf g x x ≠ ⊤
    rw [riemannianEDistOf_self]; simp
  exact hA.connectedComponent_subset hx hz

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(κ3-Gen) over (κ3a-Gen) and (κ3b-ii-Gen)**, with (κ3b-i-Gen) proved; port of
`centredLimitWindowFiberClosed_of_children`. Lift a (κ3a-Gen) chain from a nearby linked fiber
point to `x` by the (κ3b-ii-Gen) steps, with a uniform step from a finite subcover of the compact
`Σ ∩ B̄(q, d(q, q₁) + C + 1)` (`hfib`); the lifted points are level points by `hcon`. -/
theorem centredLimitWindowFiberClosedGen_of_children {n : ℕ}
    (hchain : WindowFiberChainOrthonormalStatementGen.{u})
    (hstep : CentredLimitWindowFiberStepLocalStatementGen.{u} n) :
    CentredLimitWindowFiberClosedStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift hcon x hx0 hxcl
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hch := hchain n (n - 2) _
    (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) yS hcl.1 hgr x
  have hst := hstep R hTI c₀ q₀ hc₀d hc₀t c q hq yinf hcd hint hsurv
    (windowChartMetricConstancyGen n R hRm)
  set dS := riemannianEDistOf (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
    with hdS
  set dc := riemannianEDistOf (c.metric (-1 / 2)) with hdc
  -- a linked fiber point has a level partner (`hcon`, the conclusion of (κ1-Gen))
  have hlev : ∀ (x' : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), windowVecGen yS x' = 0 →
      WindowFiberLinkGen c hq q' (x' : SliceManifold R.flow (-5 / 8) n) →
        ∀ a, yinf a q' = 0 := by
    intro x' q' h0 hl a
    rw [← hcon x' q' hl a]
    simpa [windowVecGen] using congrArg (fun v : EuclideanSpace ℝ (Fin (n - 2)) => v a) h0
  -- a linked point near `x`, and its chain bound
  obtain ⟨x₁, hx₁V, hx₁Λ⟩ := mem_closure_iff_nhds.1 hxcl _ hch
  obtain ⟨hx₁0, q₁, hq₁, hl₁⟩ := hx₁Λ
  obtain ⟨Cc, hCc⟩ := hx₁V (hx₁0.trans hx0.symm)
  -- the compact piece of the level set
  have hfin : dc q q₁ ≠ ⊤ := windowFiberClosedGen_edist_ne_top _ hq₁
  set Rr : ℝ := (dc q q₁).toReal + max Cc 0 + 1 with hRr
  set K : Set c.Carrier := ({q' | ∀ a, yinf a q' = 0} ∩
    closure (riemannianBallOf (c.metric (-1 / 2)) q Rr)) ∩ connectedComponent q with hKdef
  have hK : IsCompact K := (hfib Rr).inter_right isClosed_connectedComponent
  have hloc : ∀ q'' ∈ K, ∃ W ∈ 𝓝 q'', ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ q' ∈ W,
      ∀ x' x₂ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      WindowFiberLinkGen c hq q' (x' : SliceManifold R.flow (-5 / 8) n) → dS x' x₂ < ρ →
      ∃ q₂ : c.Carrier, q₂ ∈ connectedComponent q ∧
        WindowFiberLinkGen c hq q₂ (x₂ : SliceManifold R.flow (-5 / 8) n) ∧
        dc q' q₂ ≤ dS x' x₂ :=
    fun q'' hq'' => hst q'' hq''.2 hq''.1.1
  choose! W hW ρ hρ hP using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover W hW
  have hρ₀ : 0 < t.inf ρ := (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun j hj => hρ j (htK j hj)
  obtain ⟨m, zs, hz0, hzm, hzf', hzs, hsum⟩ := hCc (t.inf ρ) hρ₀
  have hzf : ∀ i, windowVecGen yS (zs i) = 0 := fun i => (hzf' i).trans hx0
  -- the distance budget
  have hbudget : ∀ q' : c.Carrier, dc q₁ q' ≤ ENNReal.ofReal Cc →
      q' ∈ riemannianBallOf (c.metric (-1 / 2)) q Rr := by
    intro q' hq'
    change dc q q' < ENNReal.ofReal Rr
    have h0 : (0 : ℝ) ≤ (dc q q₁).toReal := ENNReal.toReal_nonneg
    calc dc q q' ≤ dc q q₁ + dc q₁ q' := riemannianEDistOf_triangle _ q q₁ q'
      _ ≤ ENNReal.ofReal (dc q q₁).toReal + ENNReal.ofReal (max Cc 0) := by
          rw [ENNReal.ofReal_toReal hfin]
          exact add_le_add le_rfl (hq'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = ENNReal.ofReal ((dc q q₁).toReal + max Cc 0) :=
          (ENNReal.ofReal_add h0 (le_max_right _ _)).symm
      _ < ENNReal.ofReal Rr := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith
  -- lift the chain step by step
  have key : ∀ i ≤ m, ∃ q' ∈ connectedComponent q,
      WindowFiberLinkGen c hq q' ((zs i : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) : SliceManifold R.flow (-5 / 8) n) ∧
      dc q₁ q' ≤ ∑ j ∈ Finset.range i, dS (zs j) (zs (j + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨q₁, hq₁, ?_, by simp [hdc, riemannianEDistOf_self]⟩
      rw [hz0]
      exact hl₁
    | succ i ih =>
      intro hi
      obtain ⟨q', hq', hl', hd'⟩ := ih (by omega)
      have hsumi : ∑ j ∈ Finset.range i, dS (zs j) (zs (j + 1)) ≤
          ∑ j ∈ Finset.range m, dS (zs j) (zs (j + 1)) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
      have hq'K : q' ∈ K :=
        ⟨⟨hlev (zs i) q' (hzf i) hl', subset_closure (hbudget q' (hd'.trans (hsumi.trans hsum)))⟩,
          hq'⟩
      obtain ⟨j, hjt, hq'W⟩ := mem_iUnion₂.1 (hcov hq'K)
      obtain ⟨q₂, hq₂, hl₂, hd₂⟩ := hP j (htK j hjt) q' hq'W (zs i) (zs (i + 1)) hl'
        ((hzs i (by omega)).trans_le (Finset.inf_le hjt))
      refine ⟨q₂, hq₂, hl₂, ?_⟩
      rw [Finset.sum_range_succ]
      exact (riemannianEDistOf_triangle _ q₁ q' q₂).trans (add_le_add hd' hd₂)
  obtain ⟨q', hq', hl', -⟩ := key m le_rfl
  refine ⟨hx0, q', hq', ?_⟩
  rw [← hzm]
  exact hl'

/-- **(κ3-Gen) over (κ3a-Gen) alone**, with (κ3b-i-Gen) and (κ3b-ii-Gen) proved. -/
theorem centredLimitWindowFiberClosedGen_of_chain {n : ℕ}
    (hchain : WindowFiberChainOrthonormalStatementGen.{u}) :
    CentredLimitWindowFiberClosedStatementGen.{u} E n :=
  centredLimitWindowFiberClosedGen_of_children hchain (centredLimitWindowFiberStepLocalGen n)

end RicciFlow.Bamler.Structure
