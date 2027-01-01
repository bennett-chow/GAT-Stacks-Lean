/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildren
import RicciFlow.Bamler.Structure.CentredPastWindowLocalLimitChildren
import RicciFlow.Bamler.Structure.LimitRowHeatChartJetProof
import RicciFlow.Bamler.Structure.SpaceTimeCoordJointLimitProof

/-! # Child (L) of (W): a tied function is locally a smooth coordinate limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (i), lines 7127–7131;
Bamler II, arXiv:2008.09298v2, Theorem 9.31.

`centredPastWindowLocalLimit_of_coordSup` proves the frozen (L)
`CentredPastWindowLocalLimitStatement` (`CentredPastWindowTiedLimitChildren.lean`) over the one
child `CentredWindowChartCoordSupStatement` (`CentredPastWindowLocalLimitChildren.lean`), the
`C⁰` bound of the centred coordinates on compacta of `ℛ*` on the window `(a, 0)`:

* the glued maps `Dg` of Theorem 9.31 along the whole sequence on the window `(a, 0)`
  (`limitRowSpacetimeWholeSequence'`), as in `centredLimitSpaceTimeChartFamily_of_children`;
* `ε` with `[s₀ - ε, s₀ + ε] ⊆ interior c.times ∩ (a, -1/2)`, and the space-time coordinate
  family `F.map i (q, s) = Dg.map i (c(q, π s))` on `(s₀ - ε, s₀ + ε)`, its slices
  `stSliceOfMaps`, smoothness from `lrhcg_read_contDiffAt`, jet bounds from the proved generic
  `limitRowHeatChartJet` with the `C⁰` child;
* the proved joint limit (`spaceTimeCoordLimit_of_joint spaceTimeCoordJointLimit`) along `κ`
  gives `κ''` and `Ψ` with slice coordinate limits;
* `Dg.point_tendsto` makes `Dg.map (c(q, s)) → c(q, s)` within `C`, so the tie along
  `κ ∘ κ'' ∘ (· + N)` pins `y∞(c(q, s)) = Ψ(q, s)`.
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

/-- **(L) over the window coordinate sup bound.** See the module docstring. -/
theorem centredPastWindowLocalLimit_of_coordSup
    (hsup : CentredWindowChartCoordSupStatement.{u} E) :
    CentredPastWindowLocalLimitStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a κ hκ yinf htie c s₀ hs₀ hs₀w
  have htol := h.limitRow_tolerance_tendsto Y hent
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
  have hstar : ∀ (q : c.Carrier) (s : ℝ), stChartWindowPoint c hab hsub (q, s) ∈
      limitRowStar (h.limitRow Y hent) φ R C N a hI hIn hcompat :=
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
  have hjet := fun j => limitRowHeatChartJet (E := E) Y (h.limitRow Y hent) htol φ R C hlim a N
    ha0 hlt hS hI hIn hcompat Dg
    (fun m => centredPoleCoords B y (fun i => (z i).time) p (φ m) j)
    (eventually_atTop.2 ⟨N₁, fun m hm => hsmA m hm j⟩)
    (eventually_atTop.2 ⟨N₁, fun m hm => hheatA m hm j⟩)
    (fun S hSc hSs => hsup hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim a N ha0 hS hI hIn
      hcompat Dg j S hSc hSs) c (s₀ - ε) (s₀ + ε) hab hsub hwin
  -- the space-time coordinate family
  let F : SpaceTimeCoordFamily (h.limitRow Y hent) φ c.metric
      (centredPoleCoords B y (fun i => (z i).time) p) (s₀ - ε) (s₀ + ε) :=
    { domain := fun i => ((univ ×ˢ Ioo (s₀ - ε) (s₀ + ε)) ∩
        stChartWindowPoint c hab hsub ⁻¹' Dg.domain i) ∩ {_x | max N N₁ ≤ i}
      domain_open := fun i => ((isOpen_univ.prod isOpen_Ioo).inter
        ((Dg.domain_open i).preimage hGc)).inter isOpen_const
      exhausts := fun K hK hKw => by
        have hKs : stChartWindowPoint c hab hsub '' K ⊆
            limitRowStar (h.limitRow Y hent) φ R C N a hI hIn hcompat := by
          rintro _ ⟨x, -, rfl⟩
          exact hstar x.1 x.2
        filter_upwards [Dg.exhausts _ (hK.image hGc) hKs, eventually_ge_atTop (max N N₁)]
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
    (h.limitRow Y hent) φ c.dim c.Carrier c.metric 2 _ _ _ F κ hκ
  refine ⟨ε, hε, hsub.trans interior_subset, hwin', Ψ, hsm, ?_,
    fun s hs => ⟨F.slice s hs, κ ∘ κ'', hκ.comp hκ'', hcl s hs⟩⟩
  -- the tie pins `y∞ ∘ c` to `Ψ`
  intro s hs hsε l q
  have hsi : s ∈ interior c.times := hsub (Ioo_subset_Icc_self hsε)
  have hsa : a < s := (hwin' (Ioo_subset_Icc_self hsε)).1
  have hs0 : s < 0 := (hwin (Ioo_subset_Icc_self hsε)).2
  obtain ⟨x, hxdef⟩ : ∃ x, c.toSpaceTime (q, ⟨s, hs⟩) = x := ⟨_, rfl⟩
  rw [hxdef]
  have hxt : (x.time : ℝ) = s := by
    rw [← hxdef, RegularChart.toSpaceTime_time]
  have hxreg : x ∈ R.flow.regularPart :=
    hxdef ▸ regularChart_toSpaceTime_mem_regularPart c q hsi hs
  have hτ : stChartWindowTime c hab hsub s = ⟨s, hs⟩ :=
    Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hsε))
  have hPx : stChartWindowPoint c hab hsub (q, s) = x := by
    rw [← hxdef]
    change c.toSpaceTime (q, stChartWindowTime c hab hsub s) = _
    rw [hτ]
  have hxstar := hstar q s
  rw [hPx] at hxstar
  -- the reach along `κ ∘ κ'' ∘ (· + N)`
  have hθ : StrictMono fun n => κ'' (n + N) := fun m n hmn => hκ'' (by omega)
  have hge : ∀ n, N ≤ κ (κ'' (n + N)) := fun n => by
    have h1 := hκ.id_le (κ'' (n + N))
    have h2 := hκ''.id_le (n + N)
    simp only [id] at h1 h2
    omega
  have hsk : ∀ k, N ≤ k → max s (h.limitRow Y hent (φ k)).shiftStart = s :=
    fun k hk => max_eq_left ((hst k hk).le.trans hsa.le)
  have hskt : Tendsto (fun k => max s (h.limitRow Y hent (φ k)).shiftStart) atTop
      (𝓝 (x.time : ℝ)) := by
    rw [hxt]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk => (hsk k hk).symm⟩)
  have hskI : ∀ k, max s (h.limitRow Y hent (φ (id k))).shiftStart ∈
      Ico (h.limitRow Y hent (φ (id k))).shiftStart 0 :=
    fun k => ⟨le_max_right _ _, max_lt hs0 (h.limitRow Y hent (φ k)).shiftStart_lt⟩
  obtain ⟨xs, hxs, hc⟩ := (Dg.point_tendsto x hxstar _ hskt hskI).comp' (hκ.comp hθ)
  have hconv : CentredLimitPointsConverge C (fun n => κ (κ'' (n + N))) (fun _ => s)
      (fun n => Dg.map (κ (κ'' (n + N))) x) x :=
    ⟨xs, fun n => ⟨(hxs n).1.trans (hsk _ (hge n)), (hxs n).2⟩, hc⟩
  have ht := htie _ hθ x hxreg (by rw [hxt]; exact hwin' (Ioo_subset_Icc_self hsε))
  rw [hxt] at ht
  have h1 := ht (fun n => Dg.map (κ (κ'' (n + N))) x) hconv l
  have h3 : Tendsto (fun n => centredPoleCoords B y (fun i => (z i).time) p
      (φ (κ (κ'' (n + N)))) l ((h.limitRow Y hent (φ (κ (κ'' (n + N))))).T + s)
      (Dg.map (κ (κ'' (n + N))) x)) atTop (𝓝 (Ψ l q s)) := by
    have h2 := ((hcl s hsε).tendsto_at l q).comp (tendsto_add_atTop_nat N)
    rw [← hPx]
    exact h2
  exact tendsto_nhds_unique h1 h3

end RicciFlow.Bamler.Structure
