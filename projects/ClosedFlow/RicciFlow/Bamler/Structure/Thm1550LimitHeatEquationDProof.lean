/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowThm1550ChartParabolicProof
import RicciFlow.Bamler.Structure.LimitRowThm1550ChartC0Proof
import RicciFlow.Bamler.Structure.LimitRowThm1550ExtractionProof
import RicciFlow.Bamler.Structure.CentredPastWindowLimitHeatCalculus
import RicciFlow.Bamler.Structure.Thm1550TimeInvariantProof
import RicciFlow.Analysis.Manifold.CenterOfMassParamConvGlue
import RicciFlow.Analysis.Manifold.LocalReadSubseqGlue

/-! # (L-t1) `Thm1550LimitHeatEquationStatement k` over (Lc-1), by the window drift mechanism

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345; proof 5346–5348, "standard local derivative
estimates"); the `n = 4` model is `centredPastWindowLimitHeat_of_children`
(`CentredPastWindowLimitHeatProof.lean`).

`thm1550LimitHeatEquation_of_bounds` proves (L-t1) over (Lc-1)
`LimitRowThm1550ChartBoundsStatement k` alone, for every `k`. At `c(p, s) ∈ ℛ_{(a,0)}` with `s`
interior, take `ch = chartAt p` and a window `[s - r, s + r] ⊆ interior c.times ∩ (a, 0)`:

* the moving-chart reads `fₙ(z, σ) = yⁿ_l(Tₙ + σ, ψₙ(c(ch⁻¹ z, σ)))` along `φ ∘ ξ` agree on
  `ch.target × (s - r, s + r)` with the swapped reads of `Thm1550Converges`, so they converge in
  `C^∞` on compacta there to the swapped limit read `g` (`mapCInf_comp_linearIsometryEquiv`,
  `LimitRowGlueLocalDensityProof`);
* `g` is `C^∞`: (Lc-1) bounds the reads uniformly in `C^r` on compacta and `Thm1550Converges`
  gives pointwise convergence, so `contDiffOn_and_mapCInf_of_pointwise_bounds` applies.
  (`C^∞` convergence on compacta alone does not force a smooth limit: `iteratedFDeriv` of a
  non-differentiable difference is `0`, so the bounds are needed.)
* eventually `fₙ` solves the drift equation at `(ch p, s)` (`lrhcgD_read_contDiffAt`,
  `lrhcgD_heatDrift`, with the band of `IsStrongSplittingMap` containing `Tₙ + s` since
  `tolₙ → 0`; the point is eventually in `D.domain` by `D.exhausts`, and `det Gₙ ≠ 0` by
  `lrhcgD_metricCompact`), with coefficients converging by `limitRowChartCoeffTendstoD`;
* `driftEqn_limit` passes the equation to `g`, and `regularChart_sliceLaplacian_eq_drift`
  with the slice jets (`fderiv_timeSlice`, `iteratedFDeriv_two_timeSlice`) identifies the right
  side with `Δ_{g_s}(y∞_l ∘ c(·, s))(p)`.

Corollaries: (L-t1), (b-lines-Gen) and (b-lines) over (Lc-1d) `LimitRowThm1550SliceBoundsStatement`
alone ((Lc-1a), (Lc-1b), (Lc-1c) and (Lc-2) are proved).

No `hstar`, B1, `NashRowOriginalRadius*`, SC or FX input; the draft
`LimitRowSplittingCoordBoundProof` is not imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(L-t1) over (Lc-1).** See the module docstring. -/
theorem thm1550LimitHeatEquation_of_bounds {k : ℕ}
    (hB : LimitRowThm1550ChartBoundsStatement.{u} E k) :
    Thm1550LimitHeatEquationStatement.{u} E k := by
  intro _ Y Z y htol hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs p hp l
  set ch := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hchdef
  have hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hpch : p ∈ ch.source := mem_chart_source _ p
  have hsT : s ∈ c.times := interior_subset hs
  have hsa : a < s := by simpa using hp.2.1
  have hs0 : s < 0 := by simpa using hp.2.2
  -- the window `[s - r, s + r]`
  have hnhds : interior c.times ∩ Ioo a 0 ∈ 𝓝 s :=
    inter_mem (isOpen_interior.mem_nhds hs) (isOpen_Ioo.mem_nhds ⟨hsa, hs0⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set r := ε / 2 with hr
  have hab : s - r ≤ s + r := by linarith
  have hball' : Icc (s - r) (s + r) ⊆ interior c.times ∩ Ioo a 0 := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hsub : Icc (s - r) (s + r) ⊆ interior c.times := fun t ht => (hball' ht).1
  have hwin : Icc (s - r) (s + r) ⊆ Ioo a 0 := fun t ht => (hball' ht).2
  have hsI : s ∈ Ioo (s - r) (s + r) := ⟨by linarith, by linarith⟩
  set x : EuclideanSpace ℝ (Fin c.dim) × ℝ := (ch p, s) with hxdef
  set O : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := ch.target ×ˢ Ioo (s - r) (s + r) with hOdef
  have hx : x ∈ O := ⟨ch.map_source hpch, hsI⟩
  have hOo : IsOpen O := ch.open_target.prod isOpen_Ioo
  set sw := LinearIsometryEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin c.dim)) ℝ with hsw
  have hswx : ∀ x' : EuclideanSpace ℝ (Fin c.dim) × ℝ, sw x' = (x'.2, x'.1) := fun _ => rfl
  set U := lrstChartRegion₀ c ch (thm1550Reg R.flow a) with hUdef
  have hUo : IsOpen U := isOpen_lrstChartRegion₀ c ch (R.flow.isOpen_regularPart.inter
    ((isOpen_Ioi.preimage R.flow.continuous_time).inter
      (isOpen_Iio.preimage R.flow.continuous_time)))
  have hOU : O ⊆ sw ⁻¹' U := by
    intro x' hx'
    rw [mem_preimage, hswx]
    have hIcc : x'.2 ∈ Icc (s - r) (s + r) := Ioo_subset_Icc_self hx'.2
    refine ⟨hsub hIcc, hx'.1, fun h => ?_⟩
    refine ⟨⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hsub hIcc)), _, rfl⟩,
      ?_, ?_⟩
    · simpa using (hwin hIcc).1
    · simpa using (hwin hIcc).2
  -- the moving reads and the limit read in `(z, σ)` coordinates
  set f : ℕ → EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := fun n x' =>
    y (φ (ξ n)) l ((Z (φ (ξ n))).T + x'.2)
      (D.map (ξ n) (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) with hfdef
  set G : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
    fun q => lrstChartFun c (yinf l) q.1 (ch.symm q.2) with hGdef
  set g : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ := G ∘ sw with hgdef
  have hconv1 := hconv.1 l c ch hch
  -- the limit read is smooth: (Lc-1) bounds and pointwise convergence
  have hbd := (hB Y Z y htol hy φ R C hZ a M hlt hS hI hIn hcompat D).1 l c ch hch
  have hGsm : ContDiffOn ℝ ∞ G U := by
    refine (contDiffOn_and_mapCInf_of_pointwise_bounds hUo
      (fun n => thm1550ChartRead D y l c ch (ξ n)) G (fun K hK hKU r' => ?_)
      (fun q hq => ?_)).1
    · obtain ⟨B, hB'⟩ := hbd K hK hKU r'
      exact ⟨B, hξ.tendsto_atTop.eventually hB'⟩
    · have hK := hconv1 {q} isCompact_singleton (singleton_subset_iff.2 hq) 0
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨k0, hk0⟩ := hK (δ / 2) (half_pos hδ)
      refine ⟨k0, fun i hi => ?_⟩
      have h0 := hk0 i hi 0 le_rfl q (mem_singleton _)
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h0 (half_lt_self hδ)
  have hgO : ContDiffOn ℝ ∞ g O :=
    (hGsm.comp sw.contDiff.contDiffOn (fun _ h => h)).mono hOU
  have hgx : ContDiffAt ℝ ∞ g x := hgO.contDiffAt (hOo.mem_nhds hx)
  -- the moving reads converge on `O`
  have hconvO : MapCInfConvergenceOnCompacts O f g := by
    have h1 := mapCInf_comp_linearIsometryEquiv sw hconv1
    have h2 := RicciFlow.Analysis.Manifold.mapCInfConvergenceOnCompacts_mono hOU h1
    refine RicciFlow.Analysis.Manifold.mapCInfConvergenceOnCompacts_of_eventually_eqOn hOo
      (Eventually.of_forall fun n x' hx' => ?_) h2
    have hIcc : x'.2 ∈ Icc (s - r) (s + r) := Ioo_subset_Icc_self hx'.2
    have hT : x'.2 ∈ c.times := interior_subset (hsub hIcc)
    simp only [hfdef, hswx, hT, ↓reduceDIte]
    rw [cchd_window_slice (D.map (ξ n)) c hab hsub ch hIcc hT x'.1]
  -- the eventual drift equation at `x`
  have hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < a := fun n hn => by
    have h' := hlt (n - M)
    rwa [Nat.sub_add_cancel hn] at h'
  have hξt : Tendsto ξ atTop atTop := hξ.tendsto_atTop
  have hDev : ∀ᶠ i in atTop, stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ D.domain i :=
    (D.exhausts {stChartWindowPoint c hab hsub (ch.symm x.1, x.2)} isCompact_singleton
      (singleton_subset_iff.2 (lrhcgD_mem_star htol hZ hS c hab hsub hwin _ _))).mono
      fun i hi => hi (mem_singleton _)
  obtain ⟨Lm, -, hLdet, hLev⟩ := lrhcgD_metricCompact htol hZ hS D c hsub hwin hch
    isCompact_singleton (singleton_subset_iff.2 hx)
  have hband : ∀ᶠ i in atTop, (Z (φ i)).tolerance < -s :=
    (tendsto_order.1 (htol.comp hZ.1.tendsto_atTop)).2 _ (by linarith)
  have hgood : ∀ᶠ i in atTop, M ≤ i ∧
      stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ D.domain i ∧
      (ccpMetric Z φ D.map c ch i x).det ≠ 0 ∧ (Z (φ i)).tolerance < -s := by
    filter_upwards [eventually_ge_atTop M, hDev, hLev, hband] with i h1 h2 h3 h4
    exact ⟨h1, h2, hLdet _ (h3 _ (mem_singleton _)), h4⟩
  have hTs : ∀ i, M ≤ i → (Z (φ i)).tolerance < -s → (Z (φ i)).T + x.2 ∈
      Ioo (splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1)
        (splittingEnd (Z (φ i)).T (Z (φ i)).tolerance 1) := by
    intro i hi htl
    have he := (Z (φ i)).shiftStart_eq
    have hs1 := hst i hi
    simp only [splittingStart, splittingEnd, one_pow, mul_one, hxdef] at he ⊢
    exact ⟨by linarith, by linarith⟩
  have hcoef := limitRowChartCoeffTendstoD htol hZ hS D c hsub hwin hch hx
  have heq := driftEqn_limit (f := f) (g := g)
    (Ac := fun n => ccpA Z φ D.map c ch (ξ n)) (bc := fun n => ccpB Z φ D.map c ch (ξ n))
    (A := fun k l' => (regularChartMetricJet c ch x).1⁻¹ k l') (b := regularChartDrift c ch x)
    hconvO hx hgx ((hξt.eventually hgood).mono fun n hn =>
      ⟨lrhcgD_read_contDiffAt D c hab hsub hwin hch (ξ n) (hst _ hn.1) (y (φ (ξ n)) l)
        ((hy (φ (ξ n))).smooth l) hx (hTs _ hn.1 hn.2.2.2) hn.2.1,
       lrhcgD_heatDrift D c hab hsub hwin hch (ξ n) (hst _ hn.1) (y (φ (ξ n)) l)
        ((hy (φ (ξ n))).smooth l) (fun t ht q' => (hy (φ (ξ n))).heat l t ht q') hx
        (hTs _ hn.1 hn.2.2.2) hn.2.1 hn.2.2.1⟩)
    (fun k l' => (hcoef.1 k l').comp hξt) (fun k => (hcoef.2 k).comp hξt)
  -- the slice of the limit at `s`
  have hpts : ∀ q, c.toSpaceTime (q, ⟨s, hsT⟩) ∈ thm1550Reg R.flow a := fun q =>
    ⟨⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs), _, rfl⟩, hp.2.1, hp.2.2⟩
  have hYsm := (hconv.2 c s hsT hpts).1 l
  have hslice : (fun v => yinf l (c.toSpaceTime (ch.symm v, ⟨s, hsT⟩))) =
      fun v => g (v, s) := by
    funext v
    simp only [hgdef, hGdef, Function.comp_apply, hswx, lrstChartFun, hsT, ↓reduceDIte]
  have hs1 : ∀ k : Fin c.dim, fderiv ℝ g x (EuclideanSpace.single k (1 : ℝ), 0) =
      fderiv ℝ (fun v => yinf l (c.toSpaceTime (ch.symm v, ⟨s, hsT⟩))) (ch p) (basisVec k) :=
    fun k => (fderiv_timeSlice hOo hgO hslice hx (basisVec k)).symm
  have hs2 : ∀ k l' : Fin c.dim, iteratedFDeriv ℝ 2 g x
      ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l' (1 : ℝ), 0)] =
      iteratedFDeriv ℝ 2 (fun v => yinf l (c.toSpaceTime (ch.symm v, ⟨s, hsT⟩))) (ch p)
        ![basisVec k, basisVec l'] :=
    fun k l' => (iteratedFDeriv_two_timeSlice hOo hgO hslice hx (basisVec k) (basisVec l')).symm
  have h3 := regularChart_sliceLaplacian_eq_drift c hch hYsm s (ch.map_source hpch)
  rw [ch.left_inv hpch] at h3
  have hval : fderiv ℝ g x (0, 1) =
      sliceLaplacian c.metric s (fun q => yinf l (c.toSpaceTime (q, ⟨s, hsT⟩))) p := by
    rw [heq, h3]
    simp only [hs1, hs2]
    rfl
  -- the time derivative
  have hgd := (hgx.differentiableAt (by simp)).hasFDerivAt
  have hκ : HasFDerivAt (fun σ : ℝ => ((ch p, σ) : EuclideanSpace ℝ (Fin c.dim) × ℝ))
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin c.dim)).prod (ContinuousLinearMap.id ℝ ℝ)) s :=
    (hasFDerivAt_const (ch p) s).prodMk (hasFDerivAt_id s)
  have hT : HasDerivAt (fun σ => g (ch p, σ)) (fderiv ℝ g x (0, 1)) s := by
    have h0 := (hgd.comp s hκ).hasDerivAt
    convert h0 using 1 <;> simp [Function.comp_def]
  have hfun : (fun σ => g (ch p, σ)) = fun σ => c.chartValue (yinf l) σ p := by
    funext σ
    by_cases hσ : σ ∈ c.times <;>
      simp only [hgdef, hGdef, Function.comp_apply, hswx, ch.left_inv hpch, lrstChartFun, hσ,
        ↓reduceDIte, RegularChart.chartValue]
  rw [hfun, hval] at hT
  exact hT

/-! ## Corollaries over (Lc-1d) alone -/

/-- **(L-t1) over (Lc-1d)** ((Lc-1a), (Lc-1b), (Lc-1c) proved). -/
theorem thm1550LimitHeatEquation_of_sliceBounds {k : ℕ}
    (hD : LimitRowThm1550SliceBoundsStatement.{u} E k) :
    Thm1550LimitHeatEquationStatement.{u} E k :=
  thm1550LimitHeatEquation_of_bounds
    (limitRowThm1550ChartBounds_of_C0_slice (limitRowThm1550ChartC0Bounds E k) hD)

/-- **(b-lines-Gen) over (Lc-1d) alone**, every `n` and `k`. -/
theorem limitRowTiedLinesOfTieGen_of_sliceBounds {n k : ℕ}
    (hD : LimitRowThm1550SliceBoundsStatement.{u} E k) :
    LimitRowTiedLinesOfTieStatementGen.{u} E n k :=
  limitRowTiedLinesOfTieGen_of_bounds_heatEquation
    (limitRowThm1550ChartBounds_of_C0_slice (limitRowThm1550ChartC0Bounds E k) hD)
    (thm1550LimitHeatEquation_of_sliceBounds hD)

/-- **(b-lines) at `n = 4` over (Lc-1d) alone** at `k = 2`. -/
theorem limitRowTiedLinesOfTie_of_sliceBounds
    (hD : LimitRowThm1550SliceBoundsStatement.{u} E 2) :
    LimitRowTiedLinesOfTieStatement.{u} E :=
  limitRowTiedLinesOfTie_of_bounds_heatEquation
    (limitRowThm1550ChartBounds_of_C0_slice (limitRowThm1550ChartC0Bounds E 2) hD)
    (thm1550LimitHeatEquation_of_sliceBounds hD)

end RicciFlow.Bamler.Structure
