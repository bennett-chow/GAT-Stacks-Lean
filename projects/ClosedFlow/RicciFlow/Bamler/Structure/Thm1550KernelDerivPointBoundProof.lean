/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenLeavesProof
import RicciFlow.Bamler.Structure.SpacetimeLipschitzSmoothingProof
import RicciFlow.Bamler.Structure.CentredPastWindowCoordBoundGenPort

/-! # Theorem 15.50 (v): the pointwise kernel-derivative bound (b-i-2-P)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (differentiation under the integral sign). Proof of the frozen child
`Thm1550LineKernelDerivPointBoundStatement` (`Thm1550LineSliceDiffUnderLeavesProof.lean`) over
one generic child:

* (P1) `ParamGradNormSqContinuousStatement`: for `G` jointly smooth on `N × P` and a smooth
  metric `g` on `N`, `(p, q) ↦ |∇_p G(·, q)|²_g(p)` is continuous.

The glue `thm1550LineKernelDerivPointBound_of_gradNorm`: take a regular chart `c₀` through `x₀`
(at time `u`, an open chart time) and a regular chart `ψ` through `x_s = (t, γ s)`. With
`G(p, q) = K(ψ(q, t); c₀(p, u))` (jointly smooth, `contMDiffOn_regularPartHeatKernel_chartProd`),
(P1) gives open `U ∋ p₀`, `V ∋ q₀` with `|∇_p G(·, q)|²(p) < C₀` on `U × V`. Since `ψ_t` is an
open embedding and `γ` is continuous, `γ s' ∈ ψ_t(V)` for `s'` near `s`. On
`W = c₀(U × I')`, `Elc1550KernelLineDeriv` gives `∂_s K(x_{s'}; c₀(p, u)) =
-⟨∇_p G(·, q), ∇y∞_l⟩(p)`, and Cauchy–Schwarz with `|∇y∞_l| = 1` (`Thm1550Gram`) bounds it.

Corollaries: Theorem 15.50 (v) over leaf 8 and (P1), and `CurvatureDecayGenLeaves` with the
`window`, `volDensity`, `kernelDeriv` and `pairing` fields filled.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The generic child (P1) -/

/-- **Child (P1): the squared gradient norm of a jointly smooth function, taken in the first
variable, is jointly continuous.** For manifolds `N`, `P` modelled on `ℝ^d`, `ℝ^{d'}`, a smooth
metric `g` on `N` and `G : N × P → ℝ` smooth, `(p, q) ↦ ⟨∇_p G(·, q), ∇_p G(·, q)⟩_g(p)` is
continuous.

TeX: used in the proof of Theorem 15.50 (v), lines 5398–5430 (local bound of `|∇K|`).

*Why true.* Near `(p₀, q₀)`, read `G` in the product chart `φ × χ` at `(p₀, q₀)`:
`Ψ(e, w) = G(φ⁻¹ e, χ⁻¹ w)` is `C^∞` on an open set, so `(e, w) ↦ ∂_e Ψ(e, w)` is continuous.
By `inner_gradientFun_eq_chartGradientBilin_of_mem_source` (base point `p₀`), for `p` in the
chart source, `|∇_p G(·, q)|²(p) = Σ_{ij} g^{ij}(p) ∂_iΨ ∂_jΨ (φ p, χ q)`, and the inverse Gram
entries `g^{ij}` are continuous on the chart source (`chartInvGramMatrix_entry_contMDiffOn`).

*Size.* 100–150 lines (product chart reading of a `ContMDiff` map, partial derivative as
`fderiv Ψ ∘ inl`). -/
def ParamGradNormSqContinuousStatement : Prop :=
  ∀ {d d' : ℕ} {N P : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin d')) P]
    [IsManifold (𝓡 d') ∞ P] (g : SmoothRiemannianMetric (𝓡 d) N) (G : N → P → ℝ),
    ContMDiff ((𝓡 d).prod (𝓡 d')) 𝓘(ℝ, ℝ) ∞ (Function.uncurry G) →
    Continuous fun z : N × P =>
      g.inner z.1 (gradientFun g (fun p => G p z.2) z.1) (gradientFun g (fun p => G p z.2) z.1)

/-! ## (b-i-2-P) over (P1) -/

/-- **`Thm1550LineKernelDerivPointBoundStatement` over (P1).** -/
theorem thm1550LineKernelDerivPointBound_of_gradNorm
    (hP : ParamGradNormSqContinuousStatement.{u}) :
    Thm1550LineKernelDerivPointBoundStatement.{u} := by
  intro I F hI hIl a k yinf hG t l α β γ hT ht0 hreg hγ hD u hu hau hut x₀ hx₀ hx₀t s hs
  obtain ⟨T, hTI, htT⟩ := hT
  -- the regular chart `c₀` through `x₀`
  obtain ⟨c₀, hc₀, ⟨p₀, σ₀⟩, hp₀⟩ := hx₀
  have hσ₀ : (σ₀ : ℝ) = u := (congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hp₀).trans hx₀t
  have h₀ : u ∈ c₀.times := hσ₀ ▸ σ₀.2
  rw [hx₀t] at hc₀
  have hO₀ : u ∈ c₀.openTimes := ⟨h₀, hc₀⟩
  have hslice : ∀ p, c₀.toSpaceTime (p, ⟨u, h₀⟩) ∈ thm1550Reg F a := fun p =>
    ⟨⟨c₀, hc₀, _, rfl⟩, hau, hut.trans ht0⟩
  -- the regular chart `ψ` through `x_s`
  obtain ⟨ψ, hψ, ⟨q₀, τ₀⟩, hq₀⟩ := hreg s (Ioo_subset_Icc_self hs)
  have hτ₀ : (τ₀ : ℝ) = t := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hq₀
  have hψt : (t : ℝ) ∈ ψ.times := hτ₀ ▸ τ₀.2
  have hO₁ : (t : ℝ) ∈ ψ.openTimes := ⟨hψt, hψ⟩
  have hq₀' : ψ.slice ⟨t, hψt⟩ q₀ = γ s :=
    (ψ.eq_slice_of_toSpaceTime_eq (t := ⟨t, hψt⟩) (y := γ s) hq₀).2
  -- the kernel on the product of the two chart slices
  set G : c₀.Carrier → ψ.Carrier → ℝ := fun p q => F.regularPartHeatKernel
    (ψ.toSpaceTime (q, ⟨t, hψt⟩)) (c₀.toSpaceTime (p, ⟨u, h₀⟩)) with hGdef
  have hGs : ContMDiff ((𝓡 c₀.dim).prod (𝓡 ψ.dim)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry G) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl ψ c₀ hTI
    have hι : ContMDiff ((𝓡 c₀.dim).prod (𝓡 ψ.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun z : c₀.Carrier × ψ.Carrier => (((t : ℝ), z.2), (u, z.1))) :=
      (contMDiff_const.prodMk contMDiff_snd).prodMk (contMDiff_const.prodMk contMDiff_fst)
    refine ContMDiff.congr (hj.comp_contMDiff hι fun _ => ⟨hO₁, hO₀, hut, htT⟩) fun z => ?_
    simp only [Function.comp_apply, hGdef, ψ.chartValue_of_mem _ hψt,
      c₀.chartValue_of_mem _ h₀]
    rfl
  -- a neighbourhood `U × V` of `(p₀, q₀)` on which `|∇_p G(·, q)|² < C₀`
  set g := c₀.metric u with hg
  have hH := hP g G hGs
  set C₀ : ℝ := g.inner p₀ (gradientFun g (fun p => G p q₀) p₀)
    (gradientFun g (fun p => G p q₀) p₀) + 1 with hC₀
  have hopen : IsOpen {z : c₀.Carrier × ψ.Carrier |
      g.inner z.1 (gradientFun g (fun p => G p z.2) z.1)
        (gradientFun g (fun p => G p z.2) z.1) < C₀} :=
    isOpen_lt hH continuous_const
  obtain ⟨U, V, hUo, hVo, hp₀U, hq₀V, hUV⟩ :=
    isOpen_prod_iff.1 hopen p₀ q₀ (show g.inner p₀ (gradientFun g (fun p => G p q₀) p₀)
      (gradientFun g (fun p => G p q₀) p₀) < C₀ by rw [hC₀]; exact lt_add_one _)
  refine ⟨c₀.toSpaceTime '' (U ×ˢ univ), ?_, C₀ + 1, ?_⟩
  · refine (c₀.isOpenEmbedding_toSpaceTime.isOpenMap _ (hUo.prod isOpen_univ)).mem_nhds ?_
    exact ⟨(p₀, σ₀), ⟨hp₀U, mem_univ _⟩, hp₀⟩
  -- `γ s' ∈ ψ_t(V)` for `s'` near `s`
  have hacc : IsLeftAccumulationTime I ((⟨t, hψt⟩ : ψ.times) : ℝ) :=
    isLeftAccumulationTime_of_leftOpen hI hIl t.2
  have hVimg : IsOpen (ψ.slice ⟨t, hψt⟩ '' V) :=
    (ψ.isOpenEmbedding_slice_of_leftAccumulation ⟨t, hψt⟩ hacc).isOpenMap _ hVo
  have hγc : ContinuousAt γ s := hγ.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hev : γ ⁻¹' (ψ.slice ⟨t, hψt⟩ '' V) ∈ 𝓝 s :=
    hγc.preimage_mem_nhds (hVimg.mem_nhds ⟨q₀, hq₀V, hq₀'⟩)
  filter_upwards [hev, Ioo_mem_nhds hs.1 hs.2] with s' hs'V hs'
  intro y hy
  obtain ⟨⟨p, σ⟩, ⟨hpU, -⟩, hpy⟩ := hy
  obtain ⟨-, rfl⟩ := c₀.eq_slice_of_toSpaceTime_eq (t := ⟨u, h₀⟩) (y := y) hpy
  obtain ⟨q, hqV, hqγ⟩ := hs'V
  have hd := hD c₀ u h₀ hut hslice p s' hs'
  refine (congrArg abs hd.deriv).trans_le ?_
  have hfun : (fun p' => F.regularPartHeatKernel ⟨t, γ s'⟩ (c₀.toSpaceTime (p', ⟨u, h₀⟩))) =
      fun p' => G p' q := by
    funext p'
    rw [hGdef]
    dsimp only
    rw [← hqγ]
    rfl
  rw [hfun]
  have hA : g.inner p (gradientFun g (fun p' => G p' q) p)
      (gradientFun g (fun p' => G p' q) p) < C₀ := hUV (mk_mem_prod hpU hqV)
  have hB : g.inner p (gradientFun g (fun p' => yinf l (c₀.toSpaceTime (p', ⟨u, h₀⟩))) p)
      (gradientFun g (fun p' => yinf l (c₀.toSpaceTime (p', ⟨u, h₀⟩))) p) = 1 := by
    have := hG c₀ u h₀ hslice l l p
    split_ifs at this with hll
    · exact this
    · exact absurd rfl hll
  have hcs := metric_inner_sq_le g p (gradientFun g (fun p' => G p' q) p)
    (gradientFun g (fun p' => yinf l (c₀.toSpaceTime (p', ⟨u, h₀⟩))) p)
  rw [hB, mul_one] at hcs
  set v := g.inner p (gradientFun g (fun p' => G p' q) p)
    (gradientFun g (fun p' => yinf l (c₀.toSpaceTime (p', ⟨u, h₀⟩))) p)
  rw [abs_neg]
  nlinarith [sq_abs v, abs_nonneg v, sq_nonneg (|v| - 1 / 2)]

/-! ## Corollaries -/

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over leaf 8 and (P1).** -/
theorem thm1550Completeness_of_greenZero_gradNorm {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hP : ParamGradNormSqContinuousStatement.{u})
    (hgz : Thm1550SliceGreenZeroStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenZero_pointBound (thm1550LineKernelDerivPointBound_of_gradNorm hP)
    hgz

/-- **`CurvatureDecayGenLeaves` with the proved fields filled**: `window`
(`centredPastWindowTiedLimitGen`), `volDensity` (`regularSliceVolumeDensity`), `pairing`
(`thm1550SlicePairingContinuous`) and `kernelDeriv` (over (P1)). -/
theorem curvatureDecayGenLeaves_of_gradNorm {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hP : ParamGradNormSqContinuousStatement.{u})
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
    CurvatureDecayGenLeaves.{u} E n where
  window := centredPastWindowTiedLimitGen
  baseChange := baseChange
  compact := compact
  hessDimOne := hessDimOne
  timeInv := timeInv
  volDensity := regularSliceVolumeDensity
  kernelDeriv :=
    thm1550LineKernelDerivLocalBound_of_point (thm1550LineKernelDerivPointBound_of_gradNorm hP)
  greenZero := greenZero
  pairing := thm1550SlicePairingContinuous
  linkLip := linkLip
  linkPort := linkPort
  fiberClosed := fiberClosed
  levelSurvival := levelSurvival
  fiberCompact := fiberCompact

end RicciFlow.Bamler.Structure
