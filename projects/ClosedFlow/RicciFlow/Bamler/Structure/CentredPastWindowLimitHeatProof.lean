/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLimitHeatCalculus

/-! # Child (H) of (W) over its two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (iii),
`eq_y_infty_identities` ("`∂_t y∞ = Δ y∞`"); Bamler II, arXiv:2008.09298v2, Theorem 9.31.

`centredPastWindowLimitHeat_of_children` proves the frozen (H)
`CentredPastWindowLimitHeatStatement` (`CentredPastWindowTiedLimitChildren.lean`) over
(H1) `CentredPastWindowChartReadLimitStatement` and (H2) `LimitRowChartCoeffTendstoStatement`
(`CentredPastWindowLimitHeatChildren.lean`). At `(q, s)`, with an atlas chart `ch ∋ q` and a
window `[a', b'] ∋ s` inside `(s₀ - ε, s₀ + ε)`:

* the glued maps `Dg` on `(a, 0)` along the whole sequence (as in (L));
* the reads `fᵢ` of the centred coordinates in the moving chart solve the drift equation with
  coefficients `ccpA`, `ccpB` at `(ch q, s)`, eventually (`lrhcg_heatDrift`: the point lies
  in `Dg.domain i` eventually by `Dg.exhausts`, and `det Gᵢ ≠ 0` eventually by
  `lrhcg_metricCompact`);
* (H1) gives `fᵢ → Ψ ∘ (ch⁻¹ × id)` in `C^∞` along `κ ∘ κ''`, and (H2) the coefficients;
* `driftEqn_limit` passes the equation to the limit; `fderiv_timeSlice` and
  `iteratedFDeriv_two_timeSlice` turn the spatial space-time jets into jets of `Ψ(ch⁻¹ ·, s)`;
  `regularChart_sliceLaplacian_eq_drift` identifies the right side with `Δ_{g'_s} Ψ(·, s)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(H) over (H1) and (H2).** See the module docstring. -/
theorem centredPastWindowLimitHeat_of_children
    (hR : CentredPastWindowChartReadLimitStatement.{u} E)
    (hC : LimitRowChartCoeffTendstoStatement.{u} E) :
    CentredPastWindowLimitHeatStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ yinf htie c s₀ ε hε hsubc
    hsubw Ψ hsm hagree s hs l q
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hs₀w : s₀ ∈ Ioo a (-1 / 2) := hsubw ⟨by linarith, by linarith⟩
  have ha0 : a < 0 := by linarith [hs₀w.1, hs₀w.2]
  -- the glued maps on the window `(a, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial ha0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    a N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim a N hlt hS
        hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hst : ∀ i, N ≤ i → (h.limitRow Y hent (φ i)).shiftStart < a := fun i hi => by
    have h' := hlt (i - N)
    rwa [Nat.sub_add_cancel hi] at h'
  -- the small window `[a', b'] ∋ s`
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ (s - (s₀ - ε)) / 2 ∧ r ≤ (s₀ + ε - s) / 2 :=
    ⟨min ((s - (s₀ - ε)) / 2) ((s₀ + ε - s) / 2),
      lt_min (by linarith [hs.1]) (by linarith [hs.2]), min_le_left _ _, min_le_right _ _⟩
  have hab : s - r ≤ s + r := by linarith
  have hab' : Icc (s - r) (s + r) ⊆ Ioo (s₀ - ε) (s₀ + ε) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : Icc (s - r) (s + r) ⊆ interior c.times := fun t ht =>
    mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hab' ht))
      (Ioo_subset_Icc_self.trans hsubc))
  have hwin : Icc (s - r) (s + r) ⊆ Ioo a 0 := fun t ht =>
    ⟨(hsubw (Ioo_subset_Icc_self (hab' ht))).1,
      by linarith [(hsubw (Ioo_subset_Icc_self (hab' ht))).2]⟩
  have hsI : s ∈ Ioo (s - r) (s + r) := ⟨by linarith, by linarith⟩
  -- smoothness and the heat equation of the centred coordinates on the row window
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have hev : ∀ᶠ i in atTop, Icc ((z i).time + 1 / 2 + a) ((z i).time + 1 / 2) ⊆
      Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) := by
    filter_upwards [(tendsto_inv_nhdsGT_zero.comp hδ).eventually_ge_atTop (-(1 / 2) - a)]
      with i hi
    simp only [Function.comp_apply] at hi
    refine Icc_subset_Icc ?_ (by linarith)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.1.tendsto_atTop.eventually hev)
  have hsh := fun i => poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) (y i) (B i) (z i).time (p i)
    (h.smooth i) (fun j t ht x => h.heat i j t ht x)
  have hsmA : ∀ m, N₁ ≤ m → ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (centredPoleCoords B y (fun i => (z i).time) p (φ m) j))
      (Icc ((h.limitRow Y hent (φ m)).T + a) (h.limitRow Y hent (φ m)).T ×ˢ univ) :=
    fun m hm j => ((hsh (φ m)).1 j).mono (prod_mono (hN₁ m hm) subset_rfl)
  have hheatA : ∀ m, N₁ ≤ m → ∀ j, ∀ s ∈ Icc ((h.limitRow Y hent (φ m)).T + a)
      (h.limitRow Y hent (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => centredPoleCoords B y (fun i => (z i).time) p (φ m) j s x)
        (sliceLaplacian (h.limitRow Y hent (φ m)).S.base.metric s
          (centredPoleCoords B y (fun i => (z i).time) p (φ m) j s) x)
        (Icc ((h.limitRow Y hent (φ m)).T + a) (h.limitRow Y hent (φ m)).T) s :=
    fun m hm j s hs x => ((hsh (φ m)).2 j s (hN₁ m hm hs) x).mono (hN₁ m hm)
  -- the chart at `q`
  obtain ⟨ch, hch, hq⟩ : ∃ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, q ∈ ch.source :=
    ⟨chartAt _ q, chart_mem_atlas _ q, mem_chart_source _ q⟩
  have hx : ((ch q, s) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈ ch.target ×ˢ Ioo (s - r) (s + r) :=
    ⟨ch.map_source hq, hsI⟩
  -- the children
  obtain ⟨κ'', hκ'', hconv⟩ := hR hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ
    yinf htie c s₀ ε hε hsubc hsubw Ψ hsm hagree N hlt hS hI hIn hcompat Dg (s - r) (s + r)
    hab hsub hab' ch hch l
  have hcoef := hC Y (h.limitRow Y hent) htol φ R C hlim a N hS hI hIn hcompat Dg c (s - r)
    (s + r) hsub hwin ch hch (ch q, s) hx
  have hκκ : Tendsto (fun n => κ (κ'' n)) atTop atTop := (hκ.comp hκ'').tendsto_atTop
  -- the eventual drift equation at `(ch q, s)`
  have hDev : ∀ᶠ i in atTop, stChartWindowPoint c hab hsub (ch.symm (ch q, s).1, (ch q, s).2) ∈
      Dg.domain i :=
    (Dg.exhausts {stChartWindowPoint c hab hsub (ch.symm (ch q, s).1, (ch q, s).2)}
      isCompact_singleton (singleton_subset_iff.2
      (lrhcg_mem_star htol hlim hS c hab hsub hwin _ _))).mono fun i hi => hi (mem_singleton _)
  obtain ⟨Lm, -, hLdet, hLev⟩ := lrhcg_metricCompact htol hlim hS Dg c hsub hwin hch
    isCompact_singleton (singleton_subset_iff.2 hx)
  have hgood : ∀ᶠ i in atTop, N ≤ i ∧ N₁ ≤ i ∧
      stChartWindowPoint c hab hsub (ch.symm (ch q, s).1, (ch q, s).2) ∈ Dg.domain i ∧
      (ccpMetric (h.limitRow Y hent) φ Dg.map c ch i (ch q, s)).det ≠ 0 := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N₁, hDev, hLev] with i h1 h2 h3 h4
    exact ⟨h1, h2, h3, hLdet _ (h4 _ (mem_singleton _))⟩
  -- the limit and its smoothness
  have hUo : IsOpen (ch.target ×ˢ Ioo (s₀ - ε) (s₀ + ε)) := ch.open_target.prod isOpen_Ioo
  have hgat : ∀ x ∈ ch.target ×ˢ Ioo (s₀ - ε) (s₀ + ε),
      ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => Ψ l (ch.symm x.1) x.2) x :=
    fun x hx' => contDiffAt_chart_prod_of_contMDiffAt hch hx'.1
      (f := Function.uncurry (Ψ l)) ((hsm l).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hx'.2⟩))
  have hgU : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => Ψ l (ch.symm x.1) x.2)
      (ch.target ×ˢ Ioo (s₀ - ε) (s₀ + ε)) := fun x hx' => (hgat x hx').contDiffWithinAt
  have hxU : ((ch q, s) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈
      ch.target ×ˢ Ioo (s₀ - ε) (s₀ + ε) := ⟨ch.map_source hq, hs⟩
  -- the limit equation
  have heq := driftEqn_limit (g := fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Ψ l (ch.symm x.1) x.2)
    (Ac := fun n => ccpA (h.limitRow Y hent) φ Dg.map c ch (κ (κ'' n)))
    (bc := fun n => ccpB (h.limitRow Y hent) φ Dg.map c ch (κ (κ'' n)))
    (A := fun k l' => (regularChartMetricJet c ch (ch q, s)).1⁻¹ k l')
    (b := regularChartDrift c ch (ch q, s))
    hconv hx (hgat _ hxU) ((hκκ.eventually hgood).mono fun n hn =>
      ⟨lrhcg_read_contDiffAt Dg c hab hsub hwin hch (κ (κ'' n)) (hst _ hn.1)
        (centredPoleCoords B y (fun i => (z i).time) p (φ (κ (κ'' n))) l)
        (hsmA _ hn.2.1 l) hx hn.2.2.1,
       lrhcg_heatDrift Dg c hab hsub hwin hch (κ (κ'' n)) (hst _ hn.1)
        (centredPoleCoords B y (fun i => (z i).time) p (φ (κ (κ'' n))) l)
        (hsmA _ hn.2.1 l) (hheatA _ hn.2.1 l) hx hn.2.2.1 hn.2.2.2⟩)
    (fun k l' => (hcoef.1 k l').comp hκκ) (fun k => (hcoef.2 k).comp hκκ)
  -- the slice jets
  have hYsm : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q' => Ψ l q' s) := by
    have hin : ContMDiff (𝓡 c.dim) ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ∞ (fun q' : c.Carrier => (q', s)) :=
      contMDiff_id.prodMk contMDiff_const
    intro q'
    exact ((hsm l).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩)).comp
      q' (hin q')
  have hs1 : ∀ k : Fin c.dim, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Ψ l (ch.symm x.1) x.2) (ch q, s) (EuclideanSpace.single k (1 : ℝ), 0) =
      fderiv ℝ (fun v => Ψ l (ch.symm v) s) (ch q) (basisVec k) := fun k =>
    (fderiv_timeSlice hUo hgU rfl hxU (basisVec k)).symm
  have hs2 : ∀ k l' : Fin c.dim, iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Ψ l (ch.symm x.1) x.2) (ch q, s)
        ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l' (1 : ℝ), 0)] =
      iteratedFDeriv ℝ 2 (fun v => Ψ l (ch.symm v) s) (ch q) ![basisVec k, basisVec l'] :=
    fun k l' => (iteratedFDeriv_two_timeSlice hUo hgU rfl hxU (basisVec k) (basisVec l')).symm
  have h3 := regularChart_sliceLaplacian_eq_drift c hch hYsm s (ch.map_source hq)
  rw [ch.left_inv hq] at h3
  have hval : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => Ψ l (ch.symm x.1) x.2)
      (ch q, s) (0, 1) = sliceLaplacian c.metric s (fun q' => Ψ l q' s) q := by
    rw [heq, h3]
    simp only [hs1, hs2]
  -- the time derivative
  have hgd := ((hgat _ hxU).differentiableAt (by simp)).hasFDerivAt
  have hκ' : HasFDerivAt (fun σ : ℝ => ((ch q, σ) : EuclideanSpace ℝ (Fin c.dim) × ℝ))
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin c.dim)).prod (ContinuousLinearMap.id ℝ ℝ)) s :=
    (hasFDerivAt_const (ch q) s).prodMk (hasFDerivAt_id s)
  have hT : HasDerivAt (fun σ => Ψ l (ch.symm (ch q)) σ)
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => Ψ l (ch.symm x.1) x.2)
        (ch q, s) (0, 1)) s := by
    have h0 := (hgd.comp s hκ').hasDerivAt
    convert h0 using 1 <;> simp [Function.comp_def]
  rw [ch.left_inv hq, hval] at hT
  exact hT

end RicciFlow.Bamler.Structure
