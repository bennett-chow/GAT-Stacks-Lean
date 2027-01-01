/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenLocalOsc
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramFloorClosed
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramOscInterior
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenKernelMassVolume
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramPoint
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartNormal
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartOsc
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartGram
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartLocal
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenFiberChartTriangle

/-! # The fiber chart, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_almost_eucl_slice_loc`, in chart
form. This file proves the frozen `SplitFiberLocalChartStatementGen E n`
(`Prop173FloorSelectionGenLocalOsc`), by the dimension-four slice-chart route (ambient normal
chart, coisometry, implicit-function graph) instead of the fiber exponential map. At a fiber
point `z` with `d^Σ(x, z) < h/10`, with `r = h/40`:

* **Ambient normal chart.** `h ≤ r_Rm(x, t)` gives `|Rm| ≤ r⁻²` on `B_t(z, r)`, and
  `prop173GenNoncollapse` gives `vol B_t(z, r) ≥ c rⁿ`; `fiberChartNormalChartGen` gives a
  `(1 ± 1/20)` chart `ψ = exp_z ∘ L` on `B(0, ρ₀ r)`.
* **Oscillation.** `gramOscInteriorWindowGen` bounds `|∇y'ᵢ| ≤ C`, `|∇²y'ᵢ| ≤ C/h` on
  `B_t(x, 37h/40) ⊇ B_t(z, r)`; `fiberChartNormalOscillationGen` makes `D(y'ᵢ ∘ ψ)` vary by
  at most `θ'` on `B(0, ρ₁ r)`, and identifies `D(y'ᵢ ∘ ψ)(0) = dy'ᵢ(L ·)`.
* **Coisometry.** `splitFiberGramPointGen` makes the Gram matrix of `y'` at `z` `β`-close to
  the identity; `fiberChart_gram_lower_adjoint` and
  `fiberChart_exists_coisometry_normalizer` give an injective `Mx` with `‖Mx‖ ≤ 2` such that
  `Mx D(y' ∘ ψ)(0)` is a coisometry.
* **Graph.** `fiberChart_plane_of_graph` with `F = Mx (y' ∘ ψ)` (whose zero set is the fiber,
  as `det B ≠ 0`) gives `Φ = ψ ∘ γ` with `P = Q = 2` on `B(0, ρ h)`, `ρ = min ρ₀ ρ₁ / 800`.
* **Fiber ball.** `subsetPathEDist_triangle` and `subsetPathEDist_le_of_plane_chart` give
  `d^Σ(x, Φ v) < h/10 + 2√2 ρ h < .9 h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The zero set of `B (y - a)` is the fiber when `det B ≠ 0`. -/
private theorem fiberChart_linearAction_eq_zero_iff {M : Type*} {k : ℕ}
    (y : Fin k → ℝ → M → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (hB : B.det ≠ 0) (t : ℝ)
    (a : Fin k → ℝ) (x p : M) (hx : ∀ j, y j t x = a j) :
    (∀ i, splittingLinearAction B (poleShiftedCoordinates y t x) i t p = 0) ↔
      ∀ j, y j t p = a j := by
  have hform : ∀ i, splittingLinearAction B (poleShiftedCoordinates y t x) i t p =
      B.mulVec (fun j => y j t p - a j) i := by
    intro i
    simp only [splittingLinearAction, poleShiftedCoordinates, Matrix.mulVec, dotProduct, hx]
  simp only [hform]
  constructor
  · intro h j
    have h0 : B.mulVec (fun j => y j t p - a j) = 0 := funext h
    have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hB h0) j
    simpa [sub_eq_zero] using this
  · intro h i
    have : (fun j => y j t p - a j) = 0 := funext fun j => by simp [h j]
    rw [this, Matrix.mulVec_zero]
    rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The final clauses of the fiber chart, from the plane chart on `B(0, ρ₂ r / 10)`. -/
private theorem fiberChart_conclude {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) (x z : X.data.M) {h ρ₂ r : ℝ}
    (hh0 : 0 < h) (hρ₂ : 0 < ρ₂) (hρ₂h : ρ₂ ≤ 1 / 2) (hrdef : r = h / 40)
    (hzd : subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x z <
      ENNReal.ofReal (h / 10))
    (Φ : EuclideanSpace ℝ (Fin 2) → X.data.M) (hΦ0 : Φ 0 = z)
    (hΦs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ (ball 0 (ρ₂ * r / 10)))
    (hΦi : InjOn Φ (ball 0 (ρ₂ * r / 10)))
    (hΦS : MapsTo Φ (ball 0 (ρ₂ * r / 10)) (splitFiber y t a))
    (hΦcov : ∀ z' ∈ splitFiber y t a,
      riemannianEDistOf (X.data.S.base.metric t) z z' < ENNReal.ofReal (ρ₂ * r / 20) →
        ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ₂ * r / 20), Φ v = z')
    (hΦm : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ₂ * r / 10),
      ∀ e : EuclideanSpace ℝ (Fin 2),
        (1 - 1 / 20) * ‖e‖ ^ 2 ≤ (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e) ∧
        (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e) ≤ 2 * ‖e‖ ^ 2) :
    Φ 0 = z ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) ∞ Φ
        (Metric.ball 0 (2 * (ρ₂ / 800 * h))) ∧
      InjOn Φ (Metric.ball 0 (ρ₂ / 800 * h)) ∧
      MapsTo Φ (Metric.ball 0 (ρ₂ / 800 * h))
        (splitFiberIntrinsicBallGen X y t a x (9 * h / 10)) ∧
      (∀ z' ∈ splitFiber y t a,
        subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) z z' <
          ENNReal.ofReal (ρ₂ / 800 * h) →
        ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ₂ / 800 * h), Φ v = z') ∧
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ₂ / 800 * h),
        ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 ≤ 2 * (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)) ∧
      (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ₂ / 800 * h),
        ∀ e : EuclideanSpace ℝ (Fin 2), (X.data.S.base.metric t).inner (Φ v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, E) Φ v e) ≤ 2 * ‖e‖ ^ 2) := by
  set g := X.data.S.base.metric with hgdef
  have hρh : ρ₂ / 800 * h = ρ₂ * r / 20 := by rw [hrdef]; ring
  have h2ρh : 2 * (ρ₂ / 800 * h) = ρ₂ * r / 10 := by rw [hrdef]; ring
  have hr : 0 < r := by rw [hrdef]; linarith
  have h2010 : ρ₂ * r / 20 ≤ ρ₂ * r / 10 := by
    have := mul_pos hρ₂ hr
    linarith
  refine ⟨hΦ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2ρh]
    exact hΦs
  · rw [hρh]
    exact hΦi.mono (ball_subset_ball h2010)
  · intro v hv
    rw [hρh] at hv
    have hv10 : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (ρ₂ * r / 10) :=
      ball_subset_ball h2010 hv
    refine ⟨hΦS hv10, ?_⟩
    have hpath := subsetPathEDist_le_of_plane_chart (g t) (splitFiber y t a) Φ
      (P := 2) (by norm_num) hΦs hΦS (fun v' hv' e => (hΦm v' hv' e).2) hv10
    rw [hΦ0] at hpath
    have hvn : ‖v‖ < ρ₂ * r / 20 := by simpa using hv
    have hs2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hlen : 2 * Real.sqrt 2 * ‖v‖ ≤ 4 * h / 5 := by
      have h1 : 2 * Real.sqrt 2 * ‖v‖ ≤ 4 * ‖v‖ := by
        nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]
      have h2 : ρ₂ * r / 20 ≤ h / 5 := by
        rw [hrdef]
        nlinarith
      linarith
    calc subsetPathEDist (g t) (splitFiber y t a) x (Φ v)
        ≤ subsetPathEDist (g t) (splitFiber y t a) x z +
            subsetPathEDist (g t) (splitFiber y t a) z (Φ v) :=
          subsetPathEDist_triangle _ _ _ _ _
      _ ≤ subsetPathEDist (g t) (splitFiber y t a) x z +
            ENNReal.ofReal (2 * Real.sqrt 2 * ‖v‖) := by gcongr
      _ < ENNReal.ofReal (h / 10) + ENNReal.ofReal (2 * Real.sqrt 2 * ‖v‖) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hzd
      _ ≤ ENNReal.ofReal (9 * h / 10) := by
          rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro z' hz' hd
    have hd' : riemannianEDistOf (g t) z z' < ENNReal.ofReal (ρ₂ * r / 20) := by
      rw [← hρh]
      exact splitFiberIntrinsicBallGen_subset X y t a z (ρ₂ / 800 * h) ⟨hz', hd⟩
    obtain ⟨v, hv, hΦv⟩ := hΦcov z' hz' hd'
    exact ⟨v, by rw [hρh]; exact hv, hΦv⟩
  · intro v hv e
    rw [hρh] at hv
    have h1 := (hΦm v (ball_subset_ball h2010 hv) e).1
    have h0 : 0 ≤ ‖e‖ ^ 2 := by positivity
    linarith
  · intro v hv e
    rw [hρh] at hv
    exact (hΦm v (ball_subset_ball h2010 hv) e).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **The fiber chart, dimension `n`.** `SplitFiberLocalChartStatementGen E n` holds, with
`P = Q = 2` and `ρ = min ρ₀ ρ₁ / 800` (normal-chart and oscillation radii). -/
theorem splitFiberLocalChartGen (n : ℕ) : SplitFiberLocalChartStatementGen.{u} E n := by
  intro hE hn2 Y
  subst hE
  have hnpos : 0 < Module.finrank ℝ E := by omega
  set k := Module.finrank ℝ E - 2 with hkdef
  -- constants
  set β : ℝ := 3 / 4 / ((k : ℝ) + 1) with hβdef
  have hβ : 0 < β := by positivity
  have hβk : ((k : ℝ) + 1) * β ≤ 3 / 4 := by
    rw [hβdef, mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) ≠ 0)]
  obtain ⟨η₁, hη₁, hGram⟩ := splitFiberGramPointGen (E := E) (Module.finrank ℝ E) rfl hn2 Y β hβ
  obtain ⟨C, hC, hWin⟩ := gramOscInteriorWindowGen (E := E) hnpos Y
  set c₀ := prop173GenNoncollapseConstant (Module.finrank ℝ E) Y (1 / 40) with hc₀def
  have hc₀ : 0 < c₀ := prop173GenNoncollapseConstant_pos _ Y (by norm_num) hnpos
  set c' : ℝ := c₀ * 40 ^ Module.finrank ℝ E with hc'def
  have hc' : 0 < c' := by positivity
  obtain ⟨ρ₀, hρ₀, hNormal⟩ :=
    fiberChartNormalChartGen (E := E) hnpos (c := c') (θ := 1 / 20) hc' (by norm_num)
  set θ' : ℝ := 1 / (200 * ((k : ℝ) + 1)) with hθ'def
  have hθ' : 0 < θ' := by positivity
  obtain ⟨ρ₁, hρ₁, hρ₁h, hOsc⟩ := fiberChartNormalOscillationGen (E := E) hnpos C θ' hθ'
  set ρ₂ := min ρ₀ ρ₁ with hρ₂def
  have hρ₂ : 0 < ρ₂ := lt_min hρ₀ hρ₁
  have hρ₂h : ρ₂ ≤ 1 / 2 := (min_le_right _ _).trans hρ₁h
  set η₀ := min (min η₁ (min (gramOscCoordEtaGen (Module.finrank ℝ E)) 1)) (1 / 2) with hη₀def
  have hη₀ : 0 < η₀ :=
    lt_min (lt_min hη₁ (lt_min (gramOscCoordEtaGen_pos _) one_pos)) (by norm_num)
  refine ⟨η₀, ρ₂ / 800, 2, 2, hη₀, by positivity, by norm_num, by norm_num, ?_⟩
  intro η hη X δ y hX hδ hks0 hreg hy hstat t ht a hfib x hx h hh hks hss hend hcurv hent
    hpass z hz hzd
  obtain ⟨B, hBdet, hsplit, hstatic⟩ := hpass
  have hηpos : 0 < η := hη.1
  have hη1 : η ≤ η₁ := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηw : η ∈ Ioc (0 : ℝ) (min (gramOscCoordEtaGen (Module.finrank ℝ E)) 1) :=
    ⟨hηpos, hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hη2 : η ≤ 1 / 2 := hη.2.trans (min_le_right _ _)
  have hh0 : 0 < h := hh.1
  set g := X.data.S.base.metric with hgdef
  -- the ambient distance from `x` to `z`
  have hzx : riemannianEDistOf (g t) x z < ENNReal.ofReal (h / 10) :=
    splitFiberIntrinsicBallGen_subset X y t a x (h / 10) ⟨hz, hzd⟩
  -- the curvature radius
  have hcR : ENNReal.ofReal h ≤ curvatureRadius X.data.S x t :=
    ENNReal.ofReal_le_of_le_toReal hcurv
  have hIsCR : IsCurvatureRadius X.data.S x t (39 * h / 40) :=
    isCurvatureRadius_of_lt X.data.S (by positivity)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hh0).mpr (by linarith)) hcR)
  -- times
  have hst : splittingStart t η h ≤ t := by
    unfold splittingStart
    have : 0 ≤ η⁻¹ * h ^ 2 := by positivity
    linarith
  have hkt : X.kernelStart ≤ t := hks.trans hst
  have htcar : t ∈ X.domain.carrier :=
    X.domain.regular_subset (hreg ⟨hkt, by linarith [ht.2]⟩)
  have htband : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) :=
    ⟨hss.trans hst, by nlinarith [sq_nonneg h]⟩
  -- the chart scale and the curvature bound on `B_t(z, r)`
  set r : ℝ := h / 40 with hrdef
  have hr : 0 < r := by positivity
  have hball : ∀ y' : X.data.M, riemannianEDistOf (g t) z y' < ENNReal.ofReal r →
      riemannianEDistOf (g t) x y' < ENNReal.ofReal (h / 8) := by
    intro y' hy'
    calc riemannianEDistOf (g t) x y'
        ≤ riemannianEDistOf (g t) x z + riemannianEDistOf (g t) z y' :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (h / 10) + ENNReal.ofReal r := ENNReal.add_lt_add hzx hy'
      _ = ENNReal.ofReal (h / 8) := by
          rw [← ENNReal.ofReal_add (by positivity) hr.le]
          congr 1
          rw [hrdef]
          ring
  have hRmz : ∀ y' : X.data.M, riemannianEDistOf (g t) z y' < ENNReal.ofReal r →
      curvDerivNorm 0 (g t) y' ≤ r⁻¹ ^ 2 := by
    intro y' hy'
    have hxy : riemannianEDistOf (g t) x y' < ENNReal.ofReal (39 * h / 40) :=
      (hball y' hy').trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have htime : |t - t| ≤ (39 * h / 40) ^ 2 := by
      rw [sub_self, abs_zero]
      positivity
    have hb := hIsCR.2 t htcar htime y' hxy
    change Real.sqrt (normSq0S (X.data.S.base.metric t) y' 4 (X.data.S.base.rm04 t y')) ≤ _
    refine hb.trans ?_
    have hle : r ≤ 39 * h / 40 := by rw [hrdef]; linarith
    gcongr
  -- the volume lower bound on `B_t(z, r)`
  have hvol0 := prop173GenNoncollapse hnpos X hX hreg Y (ρ := 1 / 40) ⟨by norm_num, le_rfl⟩ x ht
    ⟨hηpos, hη2⟩ hh0 hks hcR hent z
    (hzx.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
  have hvol : ENNReal.ofReal (c' * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t)
        {y' | riemannianEDistOf (g t) z y' < ENNReal.ofReal r} := by
    have e1 : c' * r ^ Module.finrank ℝ E = c₀ * h ^ Module.finrank ℝ E := by
      rw [hc'def, hrdef, div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    have e2 : (1 / 40 : ℝ) * h = r := by rw [hrdef]; ring
    rw [e1]
    rw [e2] at hvol0
    exact hvol0
  -- the normal chart
  obtain ⟨ψ, L, hL, hψ0, hsrc, hψexp, hψm⟩ := hNormal X.data.M (g t) z r hr hRmz hvol
  -- the scalars `y' = B (y - y(x))`
  set f : Fin k → X.data.M → ℝ := fun i =>
    splittingLinearAction B (poleShiftedCoordinates y t x) i t with hfdef
  have hyt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ (fun p j => y j t p) :=
    contMDiff_pi_space.mpr fun j => splitting_component_contMDiff (hy.smooth j) htband
  have hfs : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i) := by
    intro i
    have hlin : ContDiff ℝ ∞ (fun q : Fin k → ℝ => ∑ j, B i j * (q j - y j t x)) := by
      fun_prop
    exact hlin.comp_contMDiff hyt
  -- the window bounds on `B_t(z, r)`
  have hbd : ∀ i, ∀ z' : X.data.M, riemannianEDistOf (g t) z z' < ENNReal.ofReal r →
      (g t).inner z' (gradientFun (g t) (f i) z') (gradientFun (g t) (f i) z') ≤ C ^ 2 ∧
      normSq0S (g t) z' 2 (hessTensorAt (g t) (f i) z') ≤ (C / r) ^ 2 := by
    intro i z' hz'
    have hxz' : riemannianEDistOf (g t) x z' < ENNReal.ofReal (37 * h / 40) :=
      (hball z' hz').trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨h1, h2, -⟩ := hWin X hX hreg hy B ht hηw hh hks hss hend hIsCR hent hsplit i t z'
      ⟨by nlinarith [sq_nonneg h], le_rfl⟩ hxz'
    refine ⟨h1, h2.trans ?_⟩
    have hle : C / h ≤ C / r := div_le_div_of_nonneg_left hC.le hr (by rw [hrdef]; linarith)
    exact pow_le_pow_left₀ (by positivity) hle 2
  -- the oscillation of each chart component
  have hO := fun i => hOsc X.data.M (g t) z r hr hRmz L hL (f i) (hfs i) (hbd i)
  -- the Gram matrix at `z`
  have hzS : z ∈ splitFiberIntrinsicBallGen X y t a x (9 * h / 10) :=
    ⟨hz, hzd.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))⟩
  have hA := hGram η ⟨hηpos, hη1⟩ X δ y hX hδ hks0 hreg hy hstat t ht a hfib x hx h hh hks
    hss hend hcurv hent B hsplit hstatic z hzS
  -- the fiber is the zero set of `f`
  have hSf : ∀ p, p ∈ splitFiber y t a ↔ ∀ i, f i p = 0 := fun p =>
    (fiberChart_linearAction_eq_zero_iff y B hBdet t a x p hx).symm
  have hfz : ∀ i, f i z = 0 := (hSf z).mp hz
  -- the plane chart
  have hR : 0 < ρ₂ * r := by positivity
  have hsub0 : ball (0 : E) (ρ₂ * r) ⊆ ball (0 : E) (ρ₀ * r) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hsub1 : ball (0 : E) (ρ₂ * r) ⊆ ball (0 : E) (ρ₁ * r) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have hdim : Module.finrank ℝ E = k + 2 := by omega
  obtain ⟨Φ, hΦ0, hΦs, hΦi, hΦS, hΦcov, hΦm⟩ := fiberChart_plane_of_components hdim (g t)
    (splitFiber y t a) z ψ L hL hR hψ0 (hsub0.trans hsrc) (fun v hv => hψexp v (hsub0 hv))
    (fun v hv e => hψm v (hsub0 hv) e) f hSf hfz (fun i => (hO i).1) (fun i => (hO i).2.1)
    (fun i v hv => (hO i).2.2 v (hsub1 hv)) hβ.le hβk hA
  exact ⟨Φ, fiberChart_conclude X y t a x z hh0 hρ₂ hρ₂h hrdef hzd Φ hΦ0 hΦs hΦi hΦS hΦcov
    hΦm⟩

end RicciFlow.Bamler.Structure
