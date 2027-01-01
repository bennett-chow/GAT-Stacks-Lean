/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelDerivPointBoundProof
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing

/-! # (P1): the parametrised squared gradient norm is continuous

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (local bound of `|∇K|`). Proof of the generic child
`ParamGradNormSqContinuousStatement` (`Thm1550KernelDerivPointBoundProof.lean`).

Near `z₀ = (p₀, q₀)` read `G` in the product chart `e = φ × χ` at `z₀`:
`Ψ = G ∘ e⁻¹` is `C^∞` on the open target, so `z ↦ DΨ(e z)` is continuous on the chart source.
For `z` in the source, the partial derivative of `y ↦ G(φ⁻¹ y, z.2)` at `φ z.1` is
`DΨ(e z) ∘ inl`, and `inner_gradientFun_eq_chartGradientBilin_of_mem_source` writes
`|∇_p G(·, q)|²(p)` as `Σ_{ij} g^{ij}(p) ∂_jΨ ∂_iΨ`, with `g^{ij}` continuous on the chart
source (`chartInvGramMatrix_entry_contMDiffOn`). No Hausdorff assumption is needed.

Corollaries: (b-i-2-P) `Thm1550LineKernelDerivPointBoundStatement` outright, Theorem 15.50 (v)
over leaf 8 alone, and `CurvatureDecayGenLeaves` with `window`, `volDensity`, `kernelDeriv` and
`pairing` filled.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open Bamler
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The squared gradient norm in the first variable of a jointly smooth function is jointly
continuous** (general boundaryless models; no Hausdorff assumption). -/
theorem continuous_inner_gradientFun_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
    (g : SmoothRiemannianMetric I M) (G : M → P → ℝ)
    (hG : ContMDiff (I.prod I') 𝓘(ℝ, ℝ) ∞ (Function.uncurry G)) :
    Continuous fun z : M × P =>
      g.inner z.1 (gradientFun g (fun p => G p z.2) z.1)
        (gradientFun g (fun p => G p z.2) z.1) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  set e := extChartAt (I.prod I') z₀ with he
  set Ψ : E × E' → ℝ := Function.uncurry G ∘ e.symm with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ e.target :=
    (hG.comp_contMDiffOn (contMDiffOn_extChartAt_symm z₀)).contDiffOn
  have hO : IsOpen e.target := isOpen_extChartAt_target z₀
  have hD : ContinuousOn (fun z => fderiv ℝ Ψ (e z)) e.source :=
    (hΨs.continuousOn_fderiv_of_isOpen hO (by simp)).comp (continuousOn_extChartAt z₀)
      fun _ hz => e.map_source hz
  have hsrc : ∀ z ∈ e.source,
      z.1 ∈ (chartAt H z₀.1).source ∧ z.2 ∈ (chartAt H' z₀.2).source := by
    intro z hz
    simpa only [he, extChartAt_prod, PartialEquiv.prod_source, extChartAt_source,
      mem_prod] using hz
  have hez : ∀ z : M × P, e z = (extChartAt I z₀.1 z.1, extChartAt I' z₀.2 z.2) := by
    intro z
    simp only [he, extChartAt_prod, PartialEquiv.prod_coe]
  have hpart : ∀ z ∈ e.source,
      fderiv ℝ (scalarOnE (I := I) z₀.1 (fun p => G p z.2)) (extChartAt I z₀.1 z.1) =
        (fderiv ℝ Ψ (e z)).comp (ContinuousLinearMap.inl ℝ E E') := by
    intro z hz
    have hfun : scalarOnE (I := I) z₀.1 (fun p => G p z.2) =
        fun y => Ψ (y, extChartAt I' z₀.2 z.2) := by
      funext y
      have h2 : (extChartAt I' z₀.2).symm (extChartAt I' z₀.2 z.2) = z.2 :=
        (extChartAt I' z₀.2).left_inv (by rw [extChartAt_source]; exact (hsrc z hz).2)
      simp only [scalarOnE_def, hΨ, he, Function.comp_apply, extChartAt_prod,
        PartialEquiv.prod_symm, PartialEquiv.prod_coe, Function.uncurry_apply_pair, h2]
    have hdiff : DifferentiableAt ℝ Ψ (e z) :=
      (hΨs.contDiffAt (hO.mem_nhds (e.map_source hz))).differentiableAt (by simp)
    rw [hfun]
    rw [hez] at hdiff ⊢
    exact (hdiff.hasFDerivAt.comp (extChartAt I z₀.1 z.1)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (extChartAt I z₀.1 z.1)
        (extChartAt I' z₀.2 z.2))).fderiv
  have hinv : ∀ i j, ContinuousOn (fun z : M × P => chartInvGramMatrix g z₀.1 z.1 i j)
      e.source := by
    intro i j
    have hc : ContinuousOn (fun x : M => chartInvGramMatrix g z₀.1 x i j)
        (chartAt H z₀.1).source := by
      simpa only [trivializationAt_baseSet_eq_chartAt_source] using
        (chartInvGramMatrix_entry_contMDiffOn g z₀.1 i j).continuousOn
    exact hc.comp continuous_fst.continuousOn fun z hz => (hsrc z hz).1
  have hcont : ContinuousOn (fun z : M × P => ∑ i, ∑ j, chartInvGramMatrix g z₀.1 z.1 i j *
      fderiv ℝ Ψ (e z) (ContinuousLinearMap.inl ℝ E E' (chartModelBasis E j)) *
      fderiv ℝ Ψ (e z) (ContinuousLinearMap.inl ℝ E E' (chartModelBasis E i))) e.source :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hinv i j).mul (hD.clm_apply continuousOn_const)).mul (hD.clm_apply continuousOn_const)
  have hnhds : e.source ∈ 𝓝 z₀ := extChartAt_source_mem_nhds z₀
  refine (hcont.continuousAt hnhds).congr ?_
  filter_upwards [hnhds] with z hz
  rw [inner_gradientFun_eq_chartGradientBilin_of_mem_source g z₀.1 _ _ (hsrc z hz).1,
    chartGradientBilin_apply, hpart z hz]
  simp only [ContinuousLinearMap.comp_apply]

/-- **(P1) `ParamGradNormSqContinuousStatement`, proved.** -/
theorem paramGradNormSqContinuous : ParamGradNormSqContinuousStatement.{u} := by
  intro d d' N P _ _ _ _ _ _ g G hG
  exact continuous_inner_gradientFun_param g G hG

/-- **(b-i-2-P) `Thm1550LineKernelDerivPointBoundStatement`, proved.** -/
theorem thm1550LineKernelDerivPointBound : Thm1550LineKernelDerivPointBoundStatement.{u} :=
  thm1550LineKernelDerivPointBound_of_gradNorm paramGradNormSqContinuous

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over leaf 8 alone.** -/
theorem thm1550Completeness_of_greenZero {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hgz : Thm1550SliceGreenZeroStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenZero_gradNorm paramGradNormSqContinuous hgz

/-- **`CurvatureDecayGenLeaves` with `window`, `volDensity`, `kernelDeriv` and `pairing`
filled** (no (P1) hypothesis). -/
theorem curvatureDecayGenLeaves_of_remaining {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (baseChange : CentredPastBaseChangeTransportStatementGen'.{u} E n)
    (compact : LimitRowThm1550SubseqCompactnessStatement.{u} E (n - 2))
    (hessDimOne : UnitGradientHessianDimOneStatement.{u})
    (timeInv : Thm1550TimeInvariantStatement.{u} E (n - 2))
    (greenZero : Thm1550SliceGreenZeroStatement.{u})
    (linkLip : CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n)
    (linkPort : CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n)
    (fiberClosed : CentredLimitWindowFiberClosedStatementGen.{u} E n)
    (levelSurvival : CentredLimitWindowLevelSurvivalStatementGen.{u} E n)
    (fiberCompact : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CurvatureDecayGenLeaves.{u} E n :=
  curvatureDecayGenLeaves_of_gradNorm paramGradNormSqContinuous baseChange compact hessDimOne
    timeInv greenZero linkLip linkPort fiberClosed levelSurvival fiberCompact

end RicciFlow.Bamler.Structure
