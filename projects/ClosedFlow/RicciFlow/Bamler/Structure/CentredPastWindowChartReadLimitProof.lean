/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLimitHeatProof

/-! # Child (H1) of (H) over the window coordinate sup bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (i), lines 7127–7131;
Bamler II, arXiv:2008.09298v2, Theorem 9.31.

`centredPastWindowChartReadLimit_of_coordSup` proves (H1)
`CentredPastWindowChartReadLimitStatement` (`CentredPastWindowLimitHeatChildren.lean`) over
`CentredWindowChartCoordSupStatement` (`CentredPastWindowLocalLimitChildren.lean`), as in
`centredPastWindowLocalLimit_of_coordSup`: the space-time coordinate family over `c` on
`(a', b')` with the moving-chart reads of the given `Dg`, jet bounds from `limitRowHeatChartJet`,
the joint limit `spaceTimeCoordJointLimit` along `κ`, and the ties pinning the joint limit to
`Ψ` on `univ × (a', b')`. `centredPastWindowLimitHeat_of_coordSup` then gives (H) over the sup
bound and (H2).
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

/-- `C^∞` convergence on the compacta of `U` gives pointwise convergence on `U`. -/
theorem mapCInf_tendsto_at {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} {Φ : ℕ → V → W} {Φinf : V → W}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) {x : V} (hx : x ∈ U) :
    Tendsto (fun n => Φ n x) atTop (𝓝 (Φinf x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := h {x} isCompact_singleton (singleton_subset_iff.2 hx) 0 (ε / 2)
    (by positivity)
  refine ⟨k0, fun n hn => ?_⟩
  have hb := hk0 n hn 0 le_rfl x (mem_singleton x)
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hb
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hb (half_lt_self hε)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(H1) over the window coordinate sup bound.** See the module docstring. -/
theorem centredPastWindowChartReadLimit_of_coordSup
    (hsup : CentredWindowChartCoordSupStatement.{u} E) :
    CentredPastWindowChartReadLimitStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ yinf htie c s₀ ε hε hsubc
    hsubw Ψ hsm hagree M hlt hS hI hIn hcompat Dg a' b' hab hsub hab' ch hch l
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hs₀w : s₀ ∈ Ioo a (-1 / 2) := hsubw ⟨by linarith, by linarith⟩
  have ha0 : a < 0 := by linarith [hs₀w.1, hs₀w.2]
  have hwin' : Icc a' b' ⊆ Ioo a (-1 / 2) := fun t ht => hsubw (Ioo_subset_Icc_self (hab' ht))
  have hwin : Icc a' b' ⊆ Ioo a 0 := fun t ht => ⟨(hwin' ht).1, by linarith [(hwin' ht).2]⟩
  have hst : ∀ i, M ≤ i → (h.limitRow Y hent (φ i)).shiftStart < a := fun i hi => by
    have h' := hlt (i - M)
    rwa [Nat.sub_add_cancel hi] at h'
  have hstar : ∀ (q : c.Carrier) (s : ℝ), stChartWindowPoint c hab hsub (q, s) ∈
      limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat :=
    fun q s => lrhcg_mem_star htol hlim hS c hab hsub hwin q s
  have hGc := continuous_stChartWindowPoint c hab hsub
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
  -- the jet bounds
  have hjet := fun j => limitRowHeatChartJet (E := E) Y (h.limitRow Y hent) htol φ R C hlim a M
    ha0 hlt hS hI hIn hcompat Dg
    (fun m => centredPoleCoords B y (fun i => (z i).time) p (φ m) j)
    (eventually_atTop.2 ⟨N₁, fun m hm => hsmA m hm j⟩)
    (eventually_atTop.2 ⟨N₁, fun m hm => hheatA m hm j⟩)
    (fun S hSc hSs => hsup hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a M ha0 hS hI hIn
      hcompat Dg j S hSc hSs) c a' b' hab hsub hwin
  -- the space-time coordinate family
  let F : SpaceTimeCoordFamily (h.limitRow Y hent) φ c.metric
      (centredPoleCoords B y (fun i => (z i).time) p) a' b' :=
    { domain := fun i => ((univ ×ˢ Ioo a' b') ∩
        stChartWindowPoint c hab hsub ⁻¹' Dg.domain i) ∩ {_x | max M N₁ ≤ i}
      domain_open := fun i => ((isOpen_univ.prod isOpen_Ioo).inter
        ((Dg.domain_open i).preimage hGc)).inter isOpen_const
      exhausts := fun K hK hKw => by
        have hKs : stChartWindowPoint c hab hsub '' K ⊆
            limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat := by
          rintro _ ⟨x, -, rfl⟩
          exact hstar x.1 x.2
        filter_upwards [Dg.exhausts _ (hK.image hGc) hKs, eventually_ge_atTop (max M N₁)]
          with i hi hiN
        exact fun x hx => ⟨⟨hKw hx, hi (mem_image_of_mem _ hx)⟩, hiN⟩
      map := fun i x => Dg.map i (stChartWindowPoint c hab hsub x)
      slice := fun s hs => stSliceOfMaps Dg.toLimitRowSpacetimeMapsAlong' c s
        (stChartWindowTime c hab hsub s)
        (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hs))
        (fun q => hstar q s)
      slice_chart := fun _ _ _ _ => rfl
      coord_smooth := fun i j => by
        rintro x ⟨⟨⟨-, hxs⟩, hxD⟩, hiN⟩
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hiN' : max M N₁ ≤ i := hiN
        have hch' := chart_mem_atlas (EuclideanSpace ℝ (Fin c.dim)) x.1
        refine contMDiffAt_of_contDiffAt_chart_prod hch' (mem_chart_source _ x.1) ?_
        have hmem : ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1 x.1, x.2) :
            EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈
            (chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1).target ×ˢ Ioo a' b' :=
          ⟨mem_chart_target _ _, hxs⟩
        have hD : stChartWindowPoint c hab hsub
            ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1).symm
              (chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1 x.1), x.2) ∈ Dg.domain i := by
          rw [(chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1).left_inv (mem_chart_source _ x.1)]
          exact hxD
        exact lrhcg_read_contDiffAt Dg c hab hsub hwin hch' i
          (hst i ((le_max_left _ _).trans hiN')) _
          (hsmA i ((le_max_right _ _).trans hiN') j) hmem hD
      coord_bounded := fun j ch' hch' K hK hKU r => by
        obtain ⟨Cb, hCb⟩ := hjet j ch' hch' K hK hKU r
        exact ⟨Cb, hCb.mono fun m hm x hx => (hm x hx).2⟩ }
  -- the joint limit along `κ`
  obtain ⟨κ'', hκ'', Ψ', -, hconv⟩ := spaceTimeCoordJointLimit Y (h.limitRow Y hent) φ c.dim
    c.Carrier c.metric 2 _ _ _ F κ hκ
  refine ⟨κ'', hκ'', ?_⟩
  -- the tie pins `Ψ' = Ψ` on the window
  have hpin : ∀ (q : c.Carrier) (s : ℝ), s ∈ Ioo a' b' → Ψ' l q s = Ψ l q s := by
    intro q s hsI
    have hsIcc : s ∈ Icc a' b' := Ioo_subset_Icc_self hsI
    have hsi : s ∈ interior c.times := hsub hsIcc
    have hs : s ∈ c.times := interior_subset hsi
    have hsa : a < s := (hwin' hsIcc).1
    obtain ⟨x, hxdef⟩ : ∃ x, c.toSpaceTime (q, ⟨s, hs⟩) = x := ⟨_, rfl⟩
    have hxt : (x.time : ℝ) = s := by
      rw [← hxdef, RegularChart.toSpaceTime_time]
    have hxreg : x ∈ R.flow.regularPart :=
      hxdef ▸ regularChart_toSpaceTime_mem_regularPart c q hsi hs
    have hτ : stChartWindowTime c hab hsub s = ⟨s, hs⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hsIcc)
    have hPx : stChartWindowPoint c hab hsub (q, s) = x := by
      rw [← hxdef]
      change c.toSpaceTime (q, stChartWindowTime c hab hsub s) = _
      rw [hτ]
    have hxstar := hstar q s
    rw [hPx] at hxstar
    have hθ : StrictMono fun n => κ'' (n + M) := fun m n hmn => hκ'' (by omega)
    have hge : ∀ n, M ≤ κ (κ'' (n + M)) := fun n => by
      have h1 := hκ.id_le (κ'' (n + M))
      have h2 := hκ''.id_le (n + M)
      simp only [id] at h1 h2
      omega
    have hsk : ∀ k, M ≤ k → max s (h.limitRow Y hent (φ k)).shiftStart = s :=
      fun k hk => max_eq_left ((hst k hk).le.trans hsa.le)
    have hskt : Tendsto (fun k => max s (h.limitRow Y hent (φ k)).shiftStart) atTop
        (𝓝 (x.time : ℝ)) := by
      rw [hxt]
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun k hk => (hsk k hk).symm⟩)
    have hskI : ∀ k, max s (h.limitRow Y hent (φ (id k))).shiftStart ∈
        Ico (h.limitRow Y hent (φ (id k))).shiftStart 0 :=
      fun k => ⟨le_max_right _ _, max_lt (hwin hsIcc).2 (h.limitRow Y hent (φ k)).shiftStart_lt⟩
    obtain ⟨xs, hxs, hc⟩ := (Dg.point_tendsto x hxstar _ hskt hskI).comp' (hκ.comp hθ)
    have hconvx : CentredLimitPointsConverge C (fun n => κ (κ'' (n + M))) (fun _ => s)
        (fun n => Dg.map (κ (κ'' (n + M))) x) x :=
      ⟨xs, fun n => ⟨(hxs n).1.trans (hsk _ (hge n)), (hxs n).2⟩, hc⟩
    have ht := htie _ hθ x hxreg (by rw [hxt]; exact hwin' hsIcc)
    rw [hxt] at ht
    have h1 := ht (fun n => Dg.map (κ (κ'' (n + M))) x) hconvx l
    -- the joint limit at `(ch₀ q, s)`
    set ch₀ := chartAt (EuclideanSpace ℝ (Fin c.dim)) q
    have hpt : ((ch₀ q, s) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈ ch₀.target ×ˢ Ioo a' b' :=
      ⟨mem_chart_target _ q, hsI⟩
    have h2 := (mapCInf_tendsto_at (hconv l ch₀ (chart_mem_atlas _ q)) hpt).comp
      (tendsto_add_atTop_nat M)
    have hq₀ : ch₀.symm (ch₀ q) = q := ch₀.left_inv (mem_chart_source _ q)
    simp only [Function.comp_def, hq₀] at h2
    have h3 : Tendsto (fun n => centredPoleCoords B y (fun i => (z i).time) p
        (φ (κ (κ'' (n + M)))) l ((h.limitRow Y hent (φ (κ (κ'' (n + M))))).T + s)
        (Dg.map (κ (κ'' (n + M))) x)) atTop (𝓝 (Ψ' l q s)) := by
      rw [← hPx]
      exact h2
    have hye := tendsto_nhds_unique h1 h3
    rw [← hye, ← hxdef]
    exact hagree s hs (hab' hsIcc) l q
  -- the convergence to `Ψ' ∘ (ch⁻¹ × id)` is convergence to `Ψ ∘ (ch⁻¹ × id)`
  have hUo : IsOpen (ch.target ×ˢ Ioo a' b') := ch.open_target.prod isOpen_Ioo
  refine (hconv l ch hch).congr_eventually_germ
    (fun K _ _ => Eventually.of_forall fun _ _ _ => EventuallyEq.rfl) fun x' hx' => ?_
  filter_upwards [hUo.mem_nhds hx'] with x'' hx''
  exact (hpin _ _ hx''.2).symm

/-- **(H) over the window coordinate sup bound and (H2).** -/
theorem centredPastWindowLimitHeat_of_coordSup
    (hsup : CentredWindowChartCoordSupStatement.{u} E)
    (hC : LimitRowChartCoeffTendstoStatement.{u} E) :
    CentredPastWindowLimitHeatStatement.{u} E :=
  centredPastWindowLimitHeat_of_children (centredPastWindowChartReadLimit_of_coordSup hsup) hC

end RicciFlow.Bamler.Structure
