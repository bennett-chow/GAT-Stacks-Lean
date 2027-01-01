/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLimitHeatGenPort

/-! # (L-Gen) a tied function is locally a smooth coordinate limit, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (i), lines 7127–7131;
Bamler II, arXiv:2008.09298v2, Theorem 9.31.

`centredPastWindowLocalLimitGen` proves the frozen (L-Gen)
`CentredPastWindowLocalLimitStatementGen` (`CentredPastWindowTiedLimitGenPort.lean:134`), as the
port of the proved `n = 4` `centredPastWindowLocalLimit_of_coordSup`
(`CentredPastWindowLocalLimitProof.lean:55`) over the dimension-`n` window coordinate sup
`centredWindowChartCoordSupGen` (J205):

* the glued maps `Dg` of Theorem 9.31 along the whole sequence on the window `(a, 0)`
  (`limitRowSpacetimeWholeSequence'`, bare `LimitRow`);
* `ε` with `[s₀ - ε, s₀ + ε] ⊆ interior c.times ∩ (a, -1/2)`, the space-time coordinate family
  `F.map i (q, σ) = Dg.map i (c(q, π σ))`, smoothness from `lrhcg_read_contDiffAt`, jet bounds
  from the generic `limitRowHeatChartJet` with `centredWindowChartCoordSupGen`;
* the joint limit (`spaceTimeCoordLimit_of_joint spaceTimeCoordJointLimit`, any `k`, here
  `k = n - 2`) along `κ` gives `κ''` and `Ψ` with slice coordinate limits;
* `Dg.point_tendsto` and the tie along `κ ∘ κ'' ∘ (· + N)` pin `y∞ ∘ c = Ψ`.

`centredPastWindowTiedLimitGen'_of_coordBound`: (W-Gen) over (B′-Gen) alone, with (L-Gen) and
(H-Gen) `centredPastWindowLimitHeatGen` proved.

Port dictionary: `h.limitRow ↦ h.pastLimitRow Y hent`, `(z i).time ↦ s i` (row time
`sᵢ + 1/2`), `centredPoleCoords B y (fun i => (z i).time) p ↦ centredPoleCoordsGen B y s p`,
`Fin 2 ↦ Fin (n - 2)`, `h.tendsto, h.pos ↦ h.tol_tendsto, h.tol_pos`. `n = 2`: `Fin 0`.

No `hstar`, B1, `NashRowOriginalRadius*`, SC, FX, WC1, WC2, PW-*, K′, D, D-K, K1, `hBoot`,
`NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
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

/-- **(L-Gen) `CentredPastWindowLocalLimitStatementGen`, with no open children** (port of
`centredPastWindowLocalLimit_of_coordSup centredWindowChartCoordSup` over the dimension-`n`
`centredWindowChartCoordSupGen`). See the module docstring. -/
theorem centredPastWindowLocalLimitGen {n : ℕ} :
    CentredPastWindowLocalLimitStatementGen.{u} E n := by
  intro _ hdim hn A X y sq p B δ D h Y hent φ R C hlim a κ hκ yinf htie c s₀ hs₀ hs₀w
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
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
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim a N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim a N hlt
        hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx t ht htm =>
        hpt x (D'.star_subset_regular hx) hx.1 t ht htm⟩⟩⟩
  have hst : ∀ i, N ≤ i → (h.pastLimitRow Y hent (φ i)).shiftStart < a := fun i hi => by
    have h' := hlt (i - N)
    rwa [Nat.sub_add_cancel hi] at h'
  -- the window `[s₀ - ε, s₀ + ε]`
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hs₀
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ / 2 ∧ ε ≤ (s₀ - a) / 2 ∧
      ε ≤ (-1 / 2 - s₀) / 2 :=
    ⟨min (ρ / 2) (min ((s₀ - a) / 2) ((-1 / 2 - s₀) / 2)),
      lt_min (by linarith) (lt_min (by linarith [hs₀w.1]) (by linarith [hs₀w.2])),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hab : s₀ - ε ≤ s₀ + ε := by linarith
  have hsub : Icc (s₀ - ε) (s₀ + ε) ⊆ interior c.times := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hwin' : Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hwin : Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a 0 :=
    fun t ht => ⟨(hwin' ht).1, by linarith [(hwin' ht).2]⟩
  have hstar : ∀ (q : c.Carrier) (t : ℝ), stChartWindowPoint c hab hsub (q, t) ∈
      limitRowStar (h.pastLimitRow Y hent) φ R C N a hI hIn hcompat :=
    fun q t => lrhcg_mem_star htol hlim hS c hab hsub hwin q t
  have hGc := continuous_stChartWindowPoint c hab hsub
  -- smoothness and the heat equation of the centred coordinates on the row window
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
  have hev : ∀ᶠ i in atTop, Icc (sq i + 1 / 2 + a) (sq i + 1 / 2) ⊆
      Icc (splittingStart (sq i) (δ i) 1) (sq i + 1) := by
    filter_upwards [(tendsto_inv_nhdsGT_zero.comp hδ).eventually_ge_atTop (-(1 / 2) - a)]
      with i hi
    simp only [Function.comp_apply] at hi
    refine Icc_subset_Icc ?_ (by linarith)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.1.tendsto_atTop.eventually hev)
  have hsh := fun i => poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (sq i) (δ i) 1) (sq i + 1)) (y i) (B i) (sq i) (p i)
    (h.smooth i) (fun j t ht x => h.heat i j t ht x)
  have hsmA : ∀ m, N₁ ≤ m → ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (centredPoleCoordsGen B y sq p (φ m) j))
      (Icc ((h.pastLimitRow Y hent (φ m)).T + a) (h.pastLimitRow Y hent (φ m)).T ×ˢ univ) :=
    fun m hm j => ((hsh (φ m)).1 j).mono (prod_mono (hN₁ m hm) subset_rfl)
  have hheatA : ∀ m, N₁ ≤ m → ∀ j, ∀ t ∈ Icc ((h.pastLimitRow Y hent (φ m)).T + a)
      (h.pastLimitRow Y hent (φ m)).T, ∀ x,
      HasDerivWithinAt (fun t => centredPoleCoordsGen B y sq p (φ m) j t x)
        (sliceLaplacian (h.pastLimitRow Y hent (φ m)).S.base.metric t
          (centredPoleCoordsGen B y sq p (φ m) j t) x)
        (Icc ((h.pastLimitRow Y hent (φ m)).T + a) (h.pastLimitRow Y hent (φ m)).T) t :=
    fun m hm j t ht x => ((hsh (φ m)).2 j t (hN₁ m hm ht) x).mono (hN₁ m hm)
  -- the jet bounds, from the dimension-`n` window coordinate sup
  have hjet := fun j => limitRowHeatChartJet (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim a N ha0 hlt hS hI hIn hcompat Dg
    (fun m => centredPoleCoordsGen B y sq p (φ m) j)
    (eventually_atTop.2 ⟨N₁, fun m hm => hsmA m hm j⟩)
    (eventually_atTop.2 ⟨N₁, fun m hm => hheatA m hm j⟩)
    (fun S hSc hSs => centredWindowChartCoordSupGen hdim hn A X y sq p B δ D h Y hent φ R C
      hlim a N ha0 hS hI hIn hcompat Dg j S hSc hSs) c (s₀ - ε) (s₀ + ε) hab hsub hwin
  -- the space-time coordinate family
  let F : SpaceTimeCoordFamily (h.pastLimitRow Y hent) φ c.metric
      (centredPoleCoordsGen B y sq p) (s₀ - ε) (s₀ + ε) :=
    { domain := fun i => ((univ ×ˢ Ioo (s₀ - ε) (s₀ + ε)) ∩
        stChartWindowPoint c hab hsub ⁻¹' Dg.domain i) ∩ {_x | max N N₁ ≤ i}
      domain_open := fun i => ((isOpen_univ.prod isOpen_Ioo).inter
        ((Dg.domain_open i).preimage hGc)).inter isOpen_const
      exhausts := fun K hK hKw => by
        have hKs : stChartWindowPoint c hab hsub '' K ⊆
            limitRowStar (h.pastLimitRow Y hent) φ R C N a hI hIn hcompat := by
          rintro _ ⟨x, -, rfl⟩
          exact hstar x.1 x.2
        filter_upwards [Dg.exhausts _ (hK.image hGc) hKs, eventually_ge_atTop (max N N₁)]
          with i hi hiN
        exact fun x hx => ⟨⟨hKw hx, hi (mem_image_of_mem _ hx)⟩, hiN⟩
      map := fun i x => Dg.map i (stChartWindowPoint c hab hsub x)
      slice := fun t ht => stSliceOfMaps Dg.toLimitRowSpacetimeMapsAlong' c t
        (stChartWindowTime c hab hsub t)
        (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self ht))
        (fun q => hstar q t)
      slice_chart := fun _ _ _ _ => rfl
      coord_smooth := fun i j => by
        rintro x ⟨⟨⟨-, hxs⟩, hxD⟩, hiN⟩
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hiN' : max N N₁ ≤ i := hiN
        have hch := chart_mem_atlas (EuclideanSpace ℝ (Fin c.dim)) x.1
        refine contMDiffAt_of_contDiffAt_chart_prod hch (mem_chart_source _ x.1) ?_
        have hmem : ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1 x.1, x.2) :
            EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈
            (chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1).target ×ˢ Ioo (s₀ - ε) (s₀ + ε) :=
          ⟨mem_chart_target _ _, hxs⟩
        have hD : stChartWindowPoint c hab hsub
            ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1).symm
              (chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1 x.1), x.2) ∈ Dg.domain i := by
          rw [(chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1).left_inv (mem_chart_source _ x.1)]
          exact hxD
        exact lrhcg_read_contDiffAt Dg c hab hsub hwin hch i
          (hst i ((le_max_left _ _).trans hiN')) _
          (hsmA i ((le_max_right _ _).trans hiN') j) hmem hD
      coord_bounded := fun j ch hch K hK hKU r => by
        obtain ⟨Cb, hCb⟩ := hjet j ch hch K hK hKU r
        exact ⟨Cb, hCb.mono fun m hm x hx => (hm x hx).2⟩ }
  -- the joint limit along `κ`
  obtain ⟨κ'', hκ'', Ψ, hsm, hcl⟩ := spaceTimeCoordLimit_of_joint spaceTimeCoordJointLimit Y
    (h.pastLimitRow Y hent) φ c.dim c.Carrier c.metric (n - 2) _ _ _ F κ hκ
  refine ⟨ε, hε, hsub.trans interior_subset, hwin', Ψ, hsm, ?_,
    fun t ht => ⟨F.slice t ht, κ ∘ κ'', hκ.comp hκ'', hcl t ht⟩⟩
  -- the tie pins `y∞ ∘ c` to `Ψ`
  intro t ht htε l q
  have hti : t ∈ interior c.times := hsub (Ioo_subset_Icc_self htε)
  have hta : a < t := (hwin' (Ioo_subset_Icc_self htε)).1
  have ht0 : t < 0 := (hwin (Ioo_subset_Icc_self htε)).2
  obtain ⟨x, hxdef⟩ : ∃ x, c.toSpaceTime (q, ⟨t, ht⟩) = x := ⟨_, rfl⟩
  rw [hxdef]
  have hxt : (x.time : ℝ) = t := by
    rw [← hxdef, RegularChart.toSpaceTime_time]
  have hxreg : x ∈ R.flow.regularPart :=
    hxdef ▸ regularChart_toSpaceTime_mem_regularPart c q hti ht
  have hτ : stChartWindowTime c hab hsub t = ⟨t, ht⟩ :=
    Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self htε))
  have hPx : stChartWindowPoint c hab hsub (q, t) = x := by
    rw [← hxdef]
    change c.toSpaceTime (q, stChartWindowTime c hab hsub t) = _
    rw [hτ]
  have hxstar := hstar q t
  rw [hPx] at hxstar
  -- the reach along `κ ∘ κ'' ∘ (· + N)`
  have hθ : StrictMono fun m => κ'' (m + N) := fun m₁ m₂ hm => hκ'' (by omega)
  have hge : ∀ m, N ≤ κ (κ'' (m + N)) := fun m => by
    have h1 := hκ.id_le (κ'' (m + N))
    have h2 := hκ''.id_le (m + N)
    simp only [id] at h1 h2
    omega
  have hsk : ∀ k, N ≤ k → max t (h.pastLimitRow Y hent (φ k)).shiftStart = t :=
    fun k hk => max_eq_left ((hst k hk).le.trans hta.le)
  have hskt : Tendsto (fun k => max t (h.pastLimitRow Y hent (φ k)).shiftStart) atTop
      (𝓝 (x.time : ℝ)) := by
    rw [hxt]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk => (hsk k hk).symm⟩)
  have hskI : ∀ k, max t (h.pastLimitRow Y hent (φ (id k))).shiftStart ∈
      Ico (h.pastLimitRow Y hent (φ (id k))).shiftStart 0 :=
    fun k => ⟨le_max_right _ _, max_lt ht0 (h.pastLimitRow Y hent (φ k)).shiftStart_lt⟩
  obtain ⟨xs, hxs, hc⟩ := (Dg.point_tendsto x hxstar _ hskt hskI).comp' (hκ.comp hθ)
  have hconv : CentredLimitPointsConverge C (fun m => κ (κ'' (m + N))) (fun _ => t)
      (fun m => Dg.map (κ (κ'' (m + N))) x) x :=
    ⟨xs, fun m => ⟨(hxs m).1.trans (hsk _ (hge m)), (hxs m).2⟩, hc⟩
  have htx := htie _ hθ x hxreg (by rw [hxt]; exact hwin' (Ioo_subset_Icc_self htε))
  rw [hxt] at htx
  have h1 := htx (fun m => Dg.map (κ (κ'' (m + N))) x) hconv l
  have h3 : Tendsto (fun m => centredPoleCoordsGen B y sq p
      (φ (κ (κ'' (m + N)))) l ((h.pastLimitRow Y hent (φ (κ (κ'' (m + N))))).T + t)
      (Dg.map (κ (κ'' (m + N))) x)) atTop (𝓝 (Ψ l q t)) := by
    have h2 := ((hcl t htε).tendsto_at l q).comp (tendsto_add_atTop_nat N)
    rw [← hPx]
    exact h2
  exact tendsto_nhds_unique h1 h3

/-- **(W-Gen) over (B′-Gen) alone**: `centredPastWindowTiedLimitGen'_of_children` with (L-Gen)
`centredPastWindowLocalLimitGen` and (H-Gen) `centredPastWindowLimitHeatGen` proved. -/
theorem centredPastWindowTiedLimitGen'_of_coordBound {n : ℕ}
    (hB : CentredPastWindowCoordBoundStatementGen'.{u} E n) :
    CentredPastWindowTiedLimitStatementGen.{u} E n :=
  centredPastWindowTiedLimitGen'_of_children hB centredPastWindowLocalLimitGen
    centredPastWindowLimitHeatGen

end RicciFlow.Bamler.Structure
