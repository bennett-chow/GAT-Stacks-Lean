/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLaplacianParamChildrenProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitRegularLevelRedesign

/-! # (P1-J-g) proved, and (Δ-param), (Δ-id-pt), (KJ-Δ′), hDevWA (J) unconditional (job J586)

Generic differential geometry; no Ricci flow input.

* (P1-J-g) `lrlriJetMetric : LrlriJetMetricStatement`. With `χ` the chart at `p = Ψ₁ z`,
  `ψ = χ⁻¹` and `φ_k = χ ∘ Ψ_k`, near `z` one has `Ψ_k^*g = (ψ^*g)(φ_k)(Dφ_k·, Dφ_k·)`
  (`lrpc_metric_chart`, from `pullbackMetricCoefficients_fderiv_of_eventuallyEq` at every point
  near `z`). The map `C(y, L) = (ψ^*g)(y).bilinearComp L L` is differentiable at
  `(φ₁ z, Dφ₁ z)` (`contDiffOn_pullback_metric_coefficients` on the open `χ.target`, and
  `bilinearComp = ((G.comp L).flip.comp L).flip`), so the value at `z` and the derivative at `z`
  depend only on the 2-jet of `φ_k` at `z` (`lrpc_fderiv_comp_jet`).
* Closers (one-line applications): (P1-J) `lrlriJetDetermine`, (P1) `lrlriParamJet`,
  (Δ-param) `lrlriParamLaplacian`, (Δ-id-pt) `limitRowLaplacianReadEqFormula`, (KJ-Δ′)
  `limitRowLaplacianChartAlgebra`, hDevWA (J) `weakBckwdsDevRowLocalJetBoundC3'`, the three
  hDevWA Lip leaves `weakBckwdsDevRowSliceLocalLip'`, and the hDevWA closers with the binder
  `hpt` discharged: `weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq'` (ten open
  binders) and `weakBckwdsFlatDevelopmentWA_of_regularBall''` (nine open binders).

No `hessTensorAt`, `Box216BridgeTransport`, CurvBall, SC/FX/WC/PW/K′/D/K1 hypothesis is used;
hDevWA itself is not assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (P1-J-g): the metric half of the jet determination -/

/-- Helper for (P1-J-g): with `φ = χ ∘ Ψ` and `ψ = χ⁻¹` (`χ` the chart at `p = Ψ z`), `φ` is
`C^∞` at `z` and `Ψ^*g =ᶠ (ψ^*g)(φ)(Dφ·, Dφ·)` near `z`. -/
theorem lrpc_metric_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → M} {z : EuclideanSpace ℝ (Fin d)} (p : M)
    (hΨ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ z) (hz : Ψ z = p) :
    ContDiffAt ℝ ∞ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) z ∧
      pullbackMetricCoefficients g Ψ =ᶠ[𝓝 z] fun x =>
        (pullbackMetricCoefficients g (extChartAt 𝓘(ℝ, E) p).symm
          (extChartAt 𝓘(ℝ, E) p (Ψ x))).bilinearComp
          (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) x)
          (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) x) := by
  have hmem : Ψ z ∈ (chartAt E p).source := by
    rw [hz]
    exact mem_chart_source E p
  have hφ : ContDiffAt ℝ ∞ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) z :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hmem).comp z hΨ)
  have hφz : extChartAt 𝓘(ℝ, E) p (Ψ z) ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hz]
    exact mem_extChartAt_target p
  have hTo : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hsrc : ∀ᶠ x in 𝓝 z, Ψ x ∈ (extChartAt 𝓘(ℝ, E) p).source :=
    hΨ.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' (by rw [hz]; exact mem_extChartAt_source p))
  have htgt : ∀ᶠ x in 𝓝 z, extChartAt 𝓘(ℝ, E) p (Ψ x) ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    hφ.continuousAt.preimage_mem_nhds (hTo.mem_nhds hφz)
  have hφ2 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) x :=
    ((show ContDiffAt ℝ 2 (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) z from
      hφ.of_le (by simp)).eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  refine ⟨hφ, ?_⟩
  filter_upwards [hsrc.eventually_nhds, htgt, hφ2] with x hx1 hx2 hx3
  have heq : (extChartAt 𝓘(ℝ, E) p).symm ∘ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) =ᶠ[𝓝 x] Ψ :=
    hx1.mono fun y hy => (extChartAt 𝓘(ℝ, E) p).left_inv hy
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (extChartAt 𝓘(ℝ, E) p (Ψ x)) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      (hTo.mem_nhds hx2)).mdifferentiableAt (by simp)
  ext v w
  rw [ContinuousLinearMap.bilinearComp_apply]
  exact (pullbackMetricCoefficients_fderiv_of_eventuallyEq g hx3 hψ heq v w).symm

/-- **(P1-J-g) proved**: the 2-jet of `χ ∘ Ψ` at `z` determines the pullback coefficients and
their first derivative at `z`. -/
theorem lrlriJetMetric.{v, w} : LrlriJetMetricStatement.{v, w} := by
  intro E _ _ _ M _ _ _ g d Ψ₁ Ψ₂ z h1 h2 h0 hd hdd
  obtain ⟨hφ1, hev1⟩ := lrpc_metric_chart g (Ψ₁ z) h1 rfl
  obtain ⟨hφ2, hev2⟩ := lrpc_metric_chart g (Ψ₁ z) h2 h0
  have hz : extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ z) = extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z) := by
    rw [h0]
  refine ⟨?_, ?_⟩
  · rw [hev1.eq_of_nhds, hev2.eq_of_nhds]
    simp only [hz, hd]
  · rw [hev1.fderiv_eq, hev2.fderiv_eq]
    have hTo : IsOpen (extChartAt 𝓘(ℝ, E) (Ψ₁ z)).target := isOpen_extChartAt_target (Ψ₁ z)
    have hG : DifferentiableAt ℝ
        (pullbackMetricCoefficients g (extChartAt 𝓘(ℝ, E) (Ψ₁ z)).symm)
        (extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z)) :=
      ((contDiffOn_pullback_metric_coefficients g hTo
        (contMDiffOn_extChartAt_symm (n := ∞) (Ψ₁ z))).contDiffAt
        (hTo.mem_nhds (mem_extChartAt_target (Ψ₁ z)))).differentiableAt (by simp)
    have hA := (DifferentiableAt.comp (f := Prod.fst)
      ((extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z),
        fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z) :
          E × (EuclideanSpace ℝ (Fin d) →L[ℝ] E)) hG differentiableAt_fst).clm_comp
      differentiableAt_snd
    have hB := ((ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin d)) E
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt).comp _ hA
    have hC' := ((ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
      ).comp _ (hB.clm_comp differentiableAt_snd)
    have hC : DifferentiableAt ℝ
        (fun q : E × (EuclideanSpace ℝ (Fin d) →L[ℝ] E) =>
          (pullbackMetricCoefficients g (extChartAt 𝓘(ℝ, E) (Ψ₁ z)).symm q.1).bilinearComp
            q.2 q.2)
        (extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z),
          fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z) :=
      hC'
    exact lrpc_fderiv_comp_jet (hφ1.differentiableAt (by simp)) (hφ2.differentiableAt (by simp))
      ((hφ1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
      ((hφ2.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)) hz hd hdd hC

/-! ## Unconditional closers -/

/-- **(P1-J) proved** ((P1-J-g) `lrlriJetMetric`, (P1-J-f) `lrlriJetFunction`). -/
theorem lrlriJetDetermine.{v, w} : LrlriJetDetermineStatement.{v, w} :=
  lrlriJetDetermine_of_metric lrlriJetMetric

/-- **(P1) proved** ((P1-T) `lrlriQuadTaylor`, (P1-J) `lrlriJetDetermine`). -/
theorem lrlriParamJet.{v, w} : LrlriParamJetStatement.{v, w} :=
  lrlriParamJet_of_determine lrlriJetDetermine

/-- **(Δ-param) proved**: the Laplacian through a parametrization with positive definite
pullback is the coordinate expression of `f ∘ Ψ`. -/
theorem lrlriParamLaplacian.{v, w} : LrlriParamLaplacianStatement.{v, w} :=
  lrlriParamLaplacian_of_jetMetric lrlriJetMetric

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(Δ-id-pt) proved**: the `Δf` read equals the chart formula. -/
theorem limitRowLaplacianReadEqFormula : LimitRowLaplacianReadEqFormulaStatement.{u} E :=
  limitRowLaplacianReadEqFormula_of_param lrlriParamLaplacian

/-- **(KJ-Δ′) proved.** -/
theorem limitRowLaplacianChartAlgebra : LimitRowLaplacianChartAlgebraStatement.{u} E :=
  limitRowLaplacianChartAlgebra_of_readEq limitRowLaplacianReadEqFormula

/-- **hDevWA (J) proved**: the shared jet child of the hDevWA Lip leaves. -/
theorem weakBckwdsDevRowLocalJetBoundC3' : WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_readEq limitRowLaplacianReadEqFormula

/-- **The three hDevWA Lip leaves proved** (over the proved (J)). -/
theorem weakBckwdsDevRowSliceLocalLip' :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceScalarDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceTraceDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceBracketDefect x s) :=
  weakBckwdsDevRowSliceLocalLip'_of_jet weakBckwdsDevRowLocalJetBoundC3'

/-- **hDevWA over (KP-lo′) with `hpt` discharged.** As
`weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq` with (Δ-id-pt) supplied by
`limitRowLaplacianReadEqFormula`. Ten open binders. -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier'_of_capture''_of_readEq hB2 hsv hb1 hb2 hB3c hKPlo'
    hKPup hFCQ hSC hFarCoord limitRowLaplacianReadEqFormula

/-- **hDevWA over (b-1′) with `hpt` discharged.** As `weakBckwdsFlatDevelopmentWA_of_regularBall'`
with (Δ-id-pt) supplied by `limitRowLaplacianReadEqFormula`. Nine open binders. -/
theorem weakBckwdsFlatDevelopmentWA_of_regularBall''
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_regularBall' hB2 hsv hFS hB3c hKPlo' hKPup hFCQ hSC hFarCoord
    limitRowLaplacianReadEqFormula

end RicciFlow.Bamler.Structure
