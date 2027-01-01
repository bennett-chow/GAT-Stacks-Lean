/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWAFrontier
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureSingularRowProof

/-! # hDevWA through Capture′: the singular-row leaf removed (job J418)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7183–7298, Claim `Cl_x_pp_no_expansion` (line 7290).

The frozen capture child `WeakBckwdsDevNoExpansionCaptureStatement` is closed over (b1) and the
singular-row child (bJ), and (bJ) is a time-domain junk case (J414,
`WeakBckwdsDevNoExpansionCaptureSingularRowProof.lean`). Its sibling
`WeakBckwdsDevNoExpansionCaptureStatement'` adds `∀ i, t (L.subsequence i) ∈ carrier` and is
proved over (b1) alone (`weakBckwdsDevNoExpansionCapture'_of_bounds`).

**Where capture is applied.** Every consumer reaches capture through
`weakBckwdsDevNoExpansion'_of_children`, at the cone limit `L` produced by child (0′)
(`weakBckwdsDevPointedLimit'`). That `L` has subsequence `C.subsequence i + N` with
`Dⱼ ≥ 5` for `j ≥ N`, so its slices lie in the time domains
(`WeakBckwdsRowHyps.slice_mem_carrier`). Child (0″) records this
(`weakBckwdsDevPointedLimit''`, the proof of (0′) with one more conjunct); child (2″) takes
it as a hypothesis and uses Capture′.

The add-only sibling closers, from the bottom up, each the original with (bJ) dropped and
Capture replaced by Capture′ or (b1):
`weakBckwdsFlatDevelopmentWA_of_children_of_capture'`, `…_of_open_of_capture'`,
`…_of_open'_of_capture'`, `…_of_openLeaves_of_capture'`, `…_of_remainingLeaves_of_capture'`,
`…_of_sweep_of_capture'`, `…_of_sweepSlab_of_capture'`, `…_of_frontier_of_capture'` and
`weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture'`, the hDevWA closer over the leaves of
`weakBckwdsFlatDevelopmentWA_of_frontier'` without `hCapRow`. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Child (0″): the producer's slices lie in the time domains -/

/-- **Child (0″): a row-maximal cone limit with dense cone image whose slices lie in the time
domains** (Bamler III, lines 7186–7204). As `WeakBckwdsDevPointedLimitStatement'`, and
`tᵢ ∈ (X i).domain.carrier` along `L`'s subsequence. -/
def WeakBckwdsDevPointedLimitStatement'' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  WorkingAssumptionStatement.{u} E 2 →
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal ∧
    Dense (L.cone '' {p | 0 < p.2.1}) ∧
    ∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier

/-- **Child (0″), proved.** The proof of `weakBckwdsDevPointedLimit'`: the subsequence starts
past the rows with `Dᵢ < 5`, so `Dᵢ ≥ 2` along it and `WeakBckwdsRowHyps.slice_mem_carrier`
applies. -/
theorem weakBckwdsDevPointedLimit'' : WeakBckwdsDevPointedLimitStatement''.{u} E := by
  intro hWA n hdim h2 Y X D ε y U ψ hrows t hage
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hrows.window_tendsto.eventually_ge_atTop 5).and
    (hrows.tolerance_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  let δ : ℕ → ℝ := fun i => max (ε (i + N)) (D (i + N))⁻¹
  have hD5 : ∀ i, 5 ≤ D (i + N) := fun i => (hN (i + N) (by omega)).1
  have hq : ∀ i, ε (i + N) ≤ 1 / 4 := fun i => (hN (i + N) (by omega)).2
  have hDpos : ∀ i, 0 < D (i + N) := fun i => by linarith [hD5 i]
  have hδpos : ∀ i, 0 < δ i := fun i => lt_max_of_lt_left (hrows.tolerance_pos _)
  have hδε : ∀ i, ε (i + N) ≤ δ i := fun i => le_max_left _ _
  have hδD : ∀ i, (δ i)⁻¹ ≤ D (i + N) := fun i =>
    (inv_le_comm₀ (hδpos i) (hDpos i)).2 (le_max_right _ _)
  have hδq : ∀ i, δ i ≤ 1 / 4 := by
    intro i
    have h4 : (D (i + N))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hD5 i])
    exact max_le (hq i) (by linarith)
  have hδ1 : ∀ i, δ i < 1 := fun i => by linarith [hδq i]
  have hσ : Tendsto (fun i => i + N) atTop atTop := tendsto_add_atTop_nat N
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (hrows.tolerance_tendsto.comp hσ).max
      (tendsto_inv_atTop_zero.comp (hrows.window_tendsto.comp hσ))
    rw [max_self] at h
    exact h
  have hrows' : SplitStaticRows (n - 2) Y (fun i => X (i + N)) δ (fun i => y (i + N)) :=
    { tolerance_pos := hδpos
      tolerance_tendsto := hδlim
      tolerance_le := hδq
      kernel_start := fun i => by
        simp only [splittingStart, one_pow, mul_one]
        linarith [hδD i, hrows.kernel_start (i + N)]
      regular := fun i => hrows.regular _
      entropy := fun i => hrows.entropy _
      split := fun i => (hrows.split _).restrict_radius (hrows.tolerance_pos _) one_pos le_rfl
        (by simpa only [one_pow, mul_one] using hδε i)
      static := fun i => ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1
        (hrows.static _)).mono (hδε i) (hδ1 i) }
  obtain ⟨C, hC, hCd⟩ := rowMaximalConeLimitGen_two' hdim h2 hWA Y (fun i => X (i + N)) δ
    (fun i => y (i + N)) hrows' (fun i => (hrows.selfsimilar _).mono (hδε i) (hδ1 i))
    (fun i => t (i + N)) (fun i => hage _)
  exact ⟨{ C with
    subsequence := fun i => C.subsequence i + N
    strictMono := fun _ _ hab => Nat.add_lt_add_right (C.strictMono hab) N
    link_orientation := fun o => C.link_orientation fun i => o (i + N) }, hC, hCd,
    fun i => hrows.slice_mem_carrier hage (by linarith [hD5 (C.subsequence i)])⟩

/-! ## Child (2″): no expansion through Capture′ -/

/-- **Child (2″): Claim `Cl_x_pp_no_expansion` for limits with slices in the time domains**
(Bamler III, lines 7240–7290). As `WeakBckwdsDevNoExpansionStatement'`, with the hypothesis
`∀ i, t (L.subsequence i) ∈ carrier` (supplied by child (0″)). -/
def WeakBckwdsDevNoExpansionStatement'' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  Dense (L.cone '' {p | 0 < p.2.1}) →
  (∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
      x₀ ∈ L.sector θ₀ ∧ Tendsto z atTop (𝓝 x₀) ∧
      (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
        L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η

/-- **Child (2″) over Curv, Capture′ and FarLimit.** The proof of
`weakBckwdsDevNoExpansion'_of_children`, with Capture′ applied under the time-domain
hypothesis. -/
theorem weakBckwdsDevNoExpansion''_of_capture'
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement'.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E) :
    WeakBckwdsDevNoExpansionStatement''.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL hdense hdom
  obtain ⟨A₁, h₁⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL hdom
  obtain ⟨A₃, h₃⟩ := hd n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ (max A₂ A₃), fun A hA R x' hx' => ?_⟩
  have hA₁ : A₁ ≤ A := (le_max_left _ _).trans hA
  have hA₂ : A₂ ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA₃ : A₃ ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  obtain ⟨K, hKc, hKev⟩ := h₂ A hA₂ R x' hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKev
  choose w hwK hw using fun i : ℕ => hN (i + N) (Nat.le_add_left N i)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  obtain ⟨x₀, -, φ, hφ, hφlim⟩ := hKc.tendsto_subseq hwK
  let ξ : ℕ → ℕ := fun j => φ j + N
  have hξ : StrictMono ξ := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  have hch : ∀ᶠ j in atTop, (w ∘ φ) j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) ((w ∘ φ) j) = x' (L.subsequence (ξ j)) :=
    Eventually.of_forall fun j => hw (φ j)
  obtain ⟨p, hp, hpx⟩ := L.exists_cone_eq_of_mem_closure (hdense x₀)
    (h₃ A hA₃ R x' hx' ξ hξ (w ∘ φ) x₀ hφlim hch)
  refine ⟨ξ, hξ, p.1, x₀, w ∘ φ, ⟨p, ⟨mem_connectedComponent, hp⟩, hpx⟩, hφlim, hch, ?_⟩
  intro η hη
  exact hξ.tendsto_atTop.eventually (h₁ A hA₁ R x' hx' η hη)

/-! ## The closers through Capture′ -/

/-- **`WeakBckwdsFlatDevelopmentWAStatement` over (0″), (1), (2″), (3), (4), (5).** The proof
of `weakBckwdsFlatDevelopmentWA_of_children'`, passing the time-domain conjunct of (0″) to
(2″). -/
theorem weakBckwdsFlatDevelopmentWA_of_children_of_capture'
    (h0 : WeakBckwdsDevPointedLimitStatement''.{u} E)
    (h1 : WeakBckwdsDevFarPointStatement.{u} E)
    (h2 : WeakBckwdsDevNoExpansionStatement''.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u})
    (h5 : WeakBckwdsDevSectorOpenStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  intro hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨L, hL, hdense, hdom⟩ := h0 hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨A₀, hA₀⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL hdense hdom
  obtain ⟨R, hR⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht A₀
  classical
  let P : ∀ i, (X i).data.M → Prop := fun i q =>
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint q ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A₀ q ∧ ∀ j, y i j (X i).time q = 0
  let x' : ∀ i, (X i).data.M := fun i =>
    if h : ∃ q, P i q then h.choose else (X i).data.basepoint
  have hx' : ∀ᶠ i in atTop, P i (x' i) := by
    filter_upwards [hR] with i hi
    change P i (if h : ∃ q, P i q then h.choose else (X i).data.basepoint)
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hi h
  obtain ⟨ξ, hξ, θ₀, x₀, z, hsec, hz, hch, hcurv⟩ := hA₀ A₀ le_rfl R x' hx'
  have hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R :=
    hx'.mono fun _ h => h.1
  have hloc := h3 n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch
    hcurv
  obtain ⟨F, hF⟩ := h4 n L.Limit L.metric (L.sector θ₀) (h5 n h2n X y t L θ₀)
    (L.isPreconnected_sector θ₀) x₀ hsec hloc
  exact ⟨L, θ₀, F, hF⟩

/-- **`hDev` over its five open children, through Capture′** (sibling of
`weakBckwdsFlatDevelopmentWA_of_open`). -/
theorem weakBckwdsFlatDevelopmentWA_of_open_of_capture'
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement'.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u}) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_children_of_capture' weakBckwdsDevPointedLimit''
    weakBckwdsDevFarPoint (weakBckwdsDevNoExpansion''_of_capture' ha hb hd) h3 h4
    weakBckwdsDevSectorOpen

/-- **`hDev` over its four open children, through Capture′** (sibling of
`weakBckwdsFlatDevelopmentWA_of_open'`). -/
theorem weakBckwdsFlatDevelopmentWA_of_open'_of_capture'
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement'.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_open_of_capture' ha hb hd h3 weakBckwdsDevGlue

/-- **`hDevWA` over its open leaves, through Capture′** (sibling of
`weakBckwdsFlatDevelopmentWA_of_openLeaves`). -/
theorem weakBckwdsFlatDevelopmentWA_of_openLeaves_of_capture'
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement'.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E)
    (hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hSL : WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_open'_of_capture' ha hb hd
    (weakBckwdsDevChartsDevelop_of_openLeaves hK hT hX hKD hSL
      (weakBckwdsDevEvolvedCharts_of_varyingTarget weakBckwdsDevVaryingTargetTransfer))

/-- **`hDevWA` over its remaining open leaves without the singular-row leaf** (sibling of
`weakBckwdsFlatDevelopmentWA_of_remainingLeaves`, without `hCapRow`). Capture′ is
`weakBckwdsDevNoExpansionCapture'_of_bounds` over (b1), itself over Curv and the capture
potential. -/
theorem weakBckwdsFlatDevelopmentWA_of_remainingLeaves_of_capture'
    (hCurvPastRad : WeakBckwdsDevNoExpansionCurvPastRadiusStatement.{u} E)
    (hCurvPastPot : WeakBckwdsDevNoExpansionCurvPastPotentialStatement.{u} E)
    (hCurvBallIG : WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement.{u} E)
    (hCapPot : WeakBckwdsDevNoExpansionCapturePotentialStatement.{u} E)
    (hFarPot : WeakBckwdsDevNoExpansionFarPotentialLowerStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hKerBall : LimitRowKernelJetChartBallStatement.{u} E)
    (hHeatJet : LimitRowHeatJetOnCompactStatement.{u} E)
    (hLipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hLipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hLipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hMass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E)
    (hKDTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E)
    (hLapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  have ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E :=
    weakBckwdsDevNoExpansionCurv_of_children
      (weakBckwdsDevNoExpansionCurvPast_of_children hCurvPastRad hCurvPastPot)
      (weakBckwdsDevNoExpansionCurvBall_of_initialGeometry hCurvBallIG)
  have hC1 : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E :=
    weakBckwdsDevRowRadialLocalC1'_of_jet
      (weakBckwdsDevRowRadialLocalJetBound'_of_children limitRowBackwardBallChartCapture
        (limitRowKernelJetOnCompact_of_children hKerBall)
        (weakBckwdsDevRowCoordJetOnCompact'_of_children weakBckwdsDevCoordPStarRadius hHeatJet))
  have hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E :=
    weakBckwdsDevRowRadialKernelDefectSmallAtRegular'_of_sliceTime
      (weakBckwdsDevRowRadialKernelDefectSmallAtSlice'_of_leaves
        (weakBckwdsDevRowSliceScalarSmall'_of_local hLipScalar hMass
          weakBckwdsDevRowSliceScalarWindowL1Small')
        (weakBckwdsDevRowSliceTraceSmall'_of_local hLipTrace hMass
          weakBckwdsDevRowSliceTraceWindowL1Small')
        (weakBckwdsDevRowSliceBracketSmall'_of_local hLipBracket hMass
          weakBckwdsDevRowSliceBracketWindowL1Small'))
      hKDTime
  exact weakBckwdsFlatDevelopmentWA_of_openLeaves_of_capture' ha
    (weakBckwdsDevNoExpansionCapture'_of_bounds
      (weakBckwdsDevNoExpansionCaptureBounds_of_curv ha hCapPot))
    (weakBckwdsDevNoExpansionFarLimit_of_row
      (weakBckwdsDevNoExpansionFarRow_of_children hFarPot hFarCoord))
    thm1560KernelIdentity
    (weakBckwdsDevRowRadialLocalSeqTime'_of_C1 hC1)
    (weakBckwdsDevRowRadialLocalSeqSpace'_of_C1 hC1)
    hKD
    (weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_sliceTime
      weakBckwdsDevRowSplitTimeDerivSmallAtSlice' hLapTime)

/-- **hDevWA over its open leaves after the sweep, without `hCapRow`** (sibling of
`weakBckwdsFlatDevelopmentWA_of_sweep`). -/
theorem weakBckwdsFlatDevelopmentWA_of_sweep_of_capture'
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E)
    (hDrift : WeakBckwdsDevWideSlabCentreDriftStatement.{u} E)
    (hLoc : WeakBckwdsDevWideSlabCentreLocateStatement.{u} E)
    (hPWP : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarConc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hLipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hLipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hLipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hKDTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E)
    (hLapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  have hPWS := weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep hWC hDrift hLoc
  exact weakBckwdsFlatDevelopmentWA_of_remainingLeaves_of_capture'
    (weakBckwdsDevNoExpansionCurvPastRadius_of_slab hPWS)
    (weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential hPWP)
    (weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children hSC
      (weakBckwdsDevNoExpansionCurvPastWide_of_slab_widePotential hPWS hPWP))
    (weakBckwdsDevNoExpansionCapturePotential_of_widePotential hPWP)
    (weakBckwdsDevNoExpansionFarPotentialLower_of_concentration hFarConc) hFarCoord
    limitRowKernelJetChartBall limitRowHeatJetOnCompact hLipScalar hLipTrace hLipBracket
    (weakBckwdsDevRowSliceKernelMassFloor'_of_volume hVol) hKDTime hLapTime

/-- **hDevWA over the sweep leaves without `hLoc`, `hPWP` and `hCapRow`** (sibling of
`weakBckwdsFlatDevelopmentWA_of_sweepSlab`). -/
theorem weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E)
    (hDrift : WeakBckwdsDevWideSlabCentreDriftStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarConc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hLipScalar : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s))
    (hLipTrace : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s))
    (hLipBracket : WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s))
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hKDTime : WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E)
    (hLapTime : WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_sweep_of_capture' hWC hDrift weakBckwdsDevWideSlabCentreLocate
    (weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab
      (weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep hWC hDrift
        weakBckwdsDevWideSlabCentreLocate))
    hSC hFarConc hFarCoord hLipScalar hLipTrace hLipBracket hVol hKDTime hLapTime

end RicciFlow.Bamler.Structure

end

/-! ## The frontier closers without `hCapRow` -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **hDevWA over the open leaves of `weakBckwdsFlatDevelopmentWA_of_frontier` without
`hCapRow`.** The same glue, through `weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'`. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier_of_capture'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let sc := weakBckwdsDevStaticConeFarFlat_of_survival hB2 hreg hsv
    (weakBckwdsDevSlabFarLimitFlatSlice_of_children hb1 hb2) hB3c
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children hKPlo hKPup)
    (weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ)
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hRs hRt, hLap, hGrad, hPot⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 hVol weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

/-- **hDevWA over the open leaves of `weakBckwdsFlatDevelopmentWA_of_frontier'` without
`hCapRow`**: sixteen binders, (R-space) and (R-time) through the coordinate-ball child. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRball : LimitRowScalarJetChartBallStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier_of_capture' hB2 hreg hsv hb1 hb2 hB3c hKPlo hKPup
    hFCQ hSC hFarCoord hVol (limitRowScalarJetOnCompact_of_chartBall hRball).1
    (limitRowScalarJetOnCompact_of_chartBall hRball).2 hLap hGrad hPot

end RicciFlow.Bamler.Structure
