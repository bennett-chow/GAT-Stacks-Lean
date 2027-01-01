/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitGenPort
import RicciFlow.Bamler.Structure.CentredWindowRowPoleKernelBoundGenProof

/-! # (H-Gen) the tied window limit solves the heat equation of the chart, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (i), (iii),
`eq_y_infty_identities` ("`∂_t y∞ = Δ y∞`"), lines 7127–7131; Bamler II, arXiv:2008.09298v2,
Theorem 9.31.

`centredPastWindowLimitHeatGen` proves the frozen (H-Gen)
`CentredPastWindowLimitHeatStatementGen` (`CentredPastWindowTiedLimitGenPort.lean:174`), as the
port of the proved `n = 4` tree
`centredPastWindowLimitHeat_of_coordSup' centredWindowChartCoordSup`:

* (H1-Gen) `CentredPastWindowChartReadLimitStatementGen` (port of
  `CentredPastWindowChartReadLimitStatement`): the moving-chart reads of the normalized
  coordinates converge in `C^∞` to the pinned `Ψ`; proved here
  (`centredPastWindowChartReadLimitGen`, port of `centredPastWindowChartReadLimit_of_coordSup`)
  over the dimension-`n` window coordinate sup `centredWindowChartCoordSupGen` (J205);
* (H2) `limitRowChartCoeffTendsto` (bare `LimitRow`): **reused unchanged**;
* the closer `centredPastWindowLimitHeatGen_of_children` (port of
  `centredPastWindowLimitHeat_of_children`): the drift equation of the reads passes to the
  limit (`driftEqn_limit`) and is the chart Laplacian of `g'_σ`
  (`regularChart_sliceLaplacian_eq_drift`).

Port dictionary: `h.limitRow ↦ h.pastLimitRow Y hent`, `(z i).time ↦ s i` (row time
`sᵢ + 1/2`), `centredPoleCoords B y (fun i => (z i).time) p ↦ centredPoleCoordsGen B y s p`,
`CentredLimitPointTieAt ↦ CentredLimitPointTieAtGen`, `Fin 2 ↦ Fin (n - 2)`,
`h.tendsto, h.pos ↦ h.tol_tendsto, h.tol_pos`. `n = 2`: `Fin 0`, vacuous.

No `hstar`, B1, `NashRowOriginalRadius*`, SC, FX, WC1, WC2, PW-*, K′, D, D-K, K1, `hBoot`,
`NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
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

/-- **(H1-Gen): the moving-chart reads converge to the pinned limit, in dimension `n`**
(Bamler III Theorem 15.50 (i), lines 7127–7131; Bamler II Theorem 9.31; port of
`CentredPastWindowChartReadLimitStatement`, `CentredPastWindowLimitHeatChildren.lean`). In the
setting of (H-Gen), for glued maps `Dg` along the whole sequence on the window `(a, 0)`, every
`[a', b'] ⊆ (s₀ - ε, s₀ + ε)` inside the interior of the chart times, every atlas chart `ch` and
every coordinate `l`: along a subsequence `κ ∘ κ''` the reads
`(x₁, σ) ↦ uᵢ(Tᵢ + σ, Dg.map i (c(ch⁻¹ x₁, σ)))` converge in `C^∞` on the compacta of
`ch.target × (a', b')` to `Ψ(ch⁻¹ x₁, σ)`. -/
def CentredPastWindowChartReadLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∀ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAtGen C (fun m => κ (θ m)) (x.time : ℝ) (fun l => yinf l x) x) →
    ∀ (c : R.flow.RegularChart) (s₀ ε : ℝ), 0 < ε → Icc (s₀ - ε) (s₀ + ε) ⊆ c.times →
      Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) → ∀ Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ,
      (∀ l, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ l))
        (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) →
      (∀ (σ : ℝ) (hσ : σ ∈ c.times), σ ∈ Ioo (s₀ - ε) (s₀ + ε) → ∀ l q,
        yinf l (c.toSpaceTime (q, ⟨σ, hσ⟩)) = Ψ l q σ) →
    ∀ (M : ℕ), (∀ k, (h.pastLimitRow Y hent (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat id)
      (a' b' : ℝ) (hab : a' ≤ b') (hsub : Icc a' b' ⊆ interior c.times),
    Icc a' b' ⊆ Ioo (s₀ - ε) (s₀ + ε) →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ l : Fin (n - 2),
    ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧
      MapCInfConvergenceOnCompacts (ch.target ×ˢ Ioo a' b')
        (fun m (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
          centredPoleCoordsGen B y s p (φ (κ (κ'' m))) l
            ((h.pastLimitRow Y hent (φ (κ (κ'' m)))).T + x.2)
            (Dg.map (κ (κ'' m)) (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))
        (fun x => Ψ l (ch.symm x.1) x.2)

/-- **(H1-Gen), with no open children** (port of `centredPastWindowChartReadLimit_of_coordSup`
over the dimension-`n` window coordinate sup `centredWindowChartCoordSupGen`). -/
theorem centredPastWindowChartReadLimitGen {n : ℕ} :
    CentredPastWindowChartReadLimitStatementGen.{u} E n := by
  intro _ hdim hn A X y sq p B δ D h Y hent φ R C hlim a κ hκ yinf htie c s₀ ε hε hsubc
    hsubw Ψ hsm hagree M hlt hS hI hIn hcompat Dg a' b' hab hsub hab' ch hch l
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hs₀w : s₀ ∈ Ioo a (-1 / 2) := hsubw ⟨by linarith, by linarith⟩
  have ha0 : a < 0 := by linarith [hs₀w.1, hs₀w.2]
  have hwin' : Icc a' b' ⊆ Ioo a (-1 / 2) := fun t ht => hsubw (Ioo_subset_Icc_self (hab' ht))
  have hwin : Icc a' b' ⊆ Ioo a 0 := fun t ht => ⟨(hwin' ht).1, by linarith [(hwin' ht).2]⟩
  have hst : ∀ i, M ≤ i → (h.pastLimitRow Y hent (φ i)).shiftStart < a := fun i hi => by
    have h' := hlt (i - M)
    rwa [Nat.sub_add_cancel hi] at h'
  have hstar : ∀ (q : c.Carrier) (s : ℝ), stChartWindowPoint c hab hsub (q, s) ∈
      limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat :=
    fun q s => lrhcg_mem_star htol hlim hS c hab hsub hwin q s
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
  have hheatA : ∀ m, N₁ ≤ m → ∀ j, ∀ s ∈ Icc ((h.pastLimitRow Y hent (φ m)).T + a)
      (h.pastLimitRow Y hent (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => centredPoleCoordsGen B y sq p (φ m) j s x)
        (sliceLaplacian (h.pastLimitRow Y hent (φ m)).S.base.metric s
          (centredPoleCoordsGen B y sq p (φ m) j s) x)
        (Icc ((h.pastLimitRow Y hent (φ m)).T + a) (h.pastLimitRow Y hent (φ m)).T) s :=
    fun m hm j s hs x => ((hsh (φ m)).2 j s (hN₁ m hm hs) x).mono (hN₁ m hm)
  -- the jet bounds, from the dimension-`n` window coordinate sup
  have hjet := fun j => limitRowHeatChartJet (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim a M ha0 hlt hS hI hIn hcompat Dg
    (fun m => centredPoleCoordsGen B y sq p (φ m) j)
    (eventually_atTop.2 ⟨N₁, fun m hm => hsmA m hm j⟩)
    (eventually_atTop.2 ⟨N₁, fun m hm => hheatA m hm j⟩)
    (fun S hSc hSs => centredWindowChartCoordSupGen hdim hn A X y sq p B δ D h Y hent φ R C
      hlim a M ha0 hS hI hIn hcompat Dg j S hSc hSs) c a' b' hab hsub hwin
  -- the space-time coordinate family
  let F : SpaceTimeCoordFamily (h.pastLimitRow Y hent) φ c.metric
      (centredPoleCoordsGen B y sq p) a' b' :=
    { domain := fun i => ((univ ×ˢ Ioo a' b') ∩
        stChartWindowPoint c hab hsub ⁻¹' Dg.domain i) ∩ {_x | max M N₁ ≤ i}
      domain_open := fun i => ((isOpen_univ.prod isOpen_Ioo).inter
        ((Dg.domain_open i).preimage hGc)).inter isOpen_const
      exhausts := fun K hK hKw => by
        have hKs : stChartWindowPoint c hab hsub '' K ⊆
            limitRowStar (h.pastLimitRow Y hent) φ R C M a hI hIn hcompat := by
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
  obtain ⟨κ'', hκ'', Ψ', -, hconv⟩ := spaceTimeCoordJointLimit Y (h.pastLimitRow Y hent) φ
    c.dim c.Carrier c.metric (n - 2) _ _ _ F κ hκ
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
    have hθ : StrictMono fun m => κ'' (m + M) := fun m₁ m₂ hm => hκ'' (by omega)
    have hge : ∀ m, M ≤ κ (κ'' (m + M)) := fun m => by
      have h1 := hκ.id_le (κ'' (m + M))
      have h2 := hκ''.id_le (m + M)
      simp only [id] at h1 h2
      omega
    have hsk : ∀ k, M ≤ k → max s (h.pastLimitRow Y hent (φ k)).shiftStart = s :=
      fun k hk => max_eq_left ((hst k hk).le.trans hsa.le)
    have hskt : Tendsto (fun k => max s (h.pastLimitRow Y hent (φ k)).shiftStart) atTop
        (𝓝 (x.time : ℝ)) := by
      rw [hxt]
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun k hk => (hsk k hk).symm⟩)
    have hskI : ∀ k, max s (h.pastLimitRow Y hent (φ (id k))).shiftStart ∈
        Ico (h.pastLimitRow Y hent (φ (id k))).shiftStart 0 :=
      fun k => ⟨le_max_right _ _,
        max_lt (hwin hsIcc).2 (h.pastLimitRow Y hent (φ k)).shiftStart_lt⟩
    obtain ⟨xs, hxs, hc⟩ := (Dg.point_tendsto x hxstar _ hskt hskI).comp' (hκ.comp hθ)
    have hconvx : CentredLimitPointsConverge C (fun m => κ (κ'' (m + M))) (fun _ => s)
        (fun m => Dg.map (κ (κ'' (m + M))) x) x :=
      ⟨xs, fun m => ⟨(hxs m).1.trans (hsk _ (hge m)), (hxs m).2⟩, hc⟩
    have ht := htie _ hθ x hxreg (by rw [hxt]; exact hwin' hsIcc)
    rw [hxt] at ht
    have h1 := ht (fun m => Dg.map (κ (κ'' (m + M))) x) hconvx l
    -- the joint limit at `(ch₀ q, s)`
    set ch₀ := chartAt (EuclideanSpace ℝ (Fin c.dim)) q
    have hpt : ((ch₀ q, s) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈ ch₀.target ×ˢ Ioo a' b' :=
      ⟨mem_chart_target _ q, hsI⟩
    have h2 := (mapCInf_tendsto_at (hconv l ch₀ (chart_mem_atlas _ q)) hpt).comp
      (tendsto_add_atTop_nat M)
    have hq₀ : ch₀.symm (ch₀ q) = q := ch₀.left_inv (mem_chart_source _ q)
    simp only [Function.comp_def, hq₀] at h2
    have h3 : Tendsto (fun m => centredPoleCoordsGen B y sq p
        (φ (κ (κ'' (m + M)))) l ((h.pastLimitRow Y hent (φ (κ (κ'' (m + M))))).T + s)
        (Dg.map (κ (κ'' (m + M))) x)) atTop (𝓝 (Ψ' l q s)) := by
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

/-- **(H-Gen) over (H1-Gen)** (port of `centredPastWindowLimitHeat_of_children`, with (H2) the
proved generic `limitRowChartCoeffTendsto`). See the module docstring. -/
theorem centredPastWindowLimitHeatGen_of_children {n : ℕ}
    (hR : CentredPastWindowChartReadLimitStatementGen.{u} E n) :
    CentredPastWindowLimitHeatStatementGen.{u} E n := by
  intro _ hdim hn A X y sq p B δ D h Y hent φ R C hlim a κ hκ yinf htie c s₀ ε hε hsubc
    hsubw Ψ hsm hagree s hs l q
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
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
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim a N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim a N hlt
        hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx t ht htm =>
        hpt x (D'.star_subset_regular hx) hx.1 t ht htm⟩⟩⟩
  have hst : ∀ i, N ≤ i → (h.pastLimitRow Y hent (φ i)).shiftStart < a := fun i hi => by
    have h' := hlt (i - N)
    rwa [Nat.sub_add_cancel hi] at h'
  -- the small window `[s - r, s + r] ∋ s`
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
  -- the chart at `q`
  obtain ⟨ch, hch, hq⟩ : ∃ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, q ∈ ch.source :=
    ⟨chartAt _ q, chart_mem_atlas _ q, mem_chart_source _ q⟩
  have hx : ((ch q, s) : EuclideanSpace ℝ (Fin c.dim) × ℝ) ∈ ch.target ×ˢ Ioo (s - r) (s + r) :=
    ⟨ch.map_source hq, hsI⟩
  -- the children
  obtain ⟨κ'', hκ'', hconv⟩ := hR hdim hn A X y sq p B δ D h Y hent φ R C hlim a κ hκ
    yinf htie c s₀ ε hε hsubc hsubw Ψ hsm hagree N hlt hS hI hIn hcompat Dg (s - r) (s + r)
    hab hsub hab' ch hch l
  have hcoef := limitRowChartCoeffTendsto Y (h.pastLimitRow Y hent) htol φ R C hlim a N hS hI
    hIn hcompat Dg c (s - r) (s + r) hsub hwin ch hch (ch q, s) hx
  have hκκ : Tendsto (fun m => κ (κ'' m)) atTop atTop := (hκ.comp hκ'').tendsto_atTop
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
      (ccpMetric (h.pastLimitRow Y hent) φ Dg.map c ch i (ch q, s)).det ≠ 0 := by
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
    (Ac := fun m => ccpA (h.pastLimitRow Y hent) φ Dg.map c ch (κ (κ'' m)))
    (bc := fun m => ccpB (h.pastLimitRow Y hent) φ Dg.map c ch (κ (κ'' m)))
    (A := fun k l' => (regularChartMetricJet c ch (ch q, s)).1⁻¹ k l')
    (b := regularChartDrift c ch (ch q, s))
    hconv hx (hgat _ hxU) ((hκκ.eventually hgood).mono fun m hm =>
      ⟨lrhcg_read_contDiffAt Dg c hab hsub hwin hch (κ (κ'' m)) (hst _ hm.1)
        (centredPoleCoordsGen B y sq p (φ (κ (κ'' m))) l)
        (hsmA _ hm.2.1 l) hx hm.2.2.1,
       lrhcg_heatDrift Dg c hab hsub hwin hch (κ (κ'' m)) (hst _ hm.1)
        (centredPoleCoordsGen B y sq p (φ (κ (κ'' m))) l)
        (hsmA _ hm.2.1 l) (hheatA _ hm.2.1 l) hx hm.2.2.1 hm.2.2.2⟩)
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

/-- **(H-Gen) `CentredPastWindowLimitHeatStatementGen`, with no open children.** -/
theorem centredPastWindowLimitHeatGen {n : ℕ} : CentredPastWindowLimitHeatStatementGen.{u} E n :=
  centredPastWindowLimitHeatGen_of_children centredPastWindowChartReadLimitGen

end RicciFlow.Bamler.Structure
