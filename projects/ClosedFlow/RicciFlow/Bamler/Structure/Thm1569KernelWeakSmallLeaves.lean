/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelWeakLeaves
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectTrace
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # Theorem 15.69, (15.71): the small leaves of (K-W-a) and (K-W-R)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), display l.5710–5722 (J723).

J712 (`Thm1569KernelWeakLeaves`) closed (K-W-a) and (K-W-R) over three children. Here:

* `sliceDriftGreen : SliceDriftGreenStatement` (generic): Green's second identity
  `∫ v Δk = ∫ Δv k` and Green's first identity for `w = v k` against `f`,
  `∫ ⟨∇(vk), ∇f⟩ = -∫ v k Δf`, with `∇(vk) = v ∇k + k ∇v`.
* `thm1569PotentialTrace : Thm1569PotentialTraceStatement E`: the trace of (15.70)
  (`ricciHessian_shift_trace_eq`), with `dim c = dim E` from `limitRowSliceEngine`.
* `thm1569KernelWeakRight : Thm1569KernelWeakRightStatement E`, (K-W-R) closed.
* `thm1569ReproducedGradient : Thm1569ReproducedGradientStatement` (generic): in the extended
  chart of `c₁` at `p₁` the first-variable differential of the jointly smooth kernel passes under
  `∫ v · dg_{s₀}` (`hasFDerivAt_integral_smul_compact_support`); evaluation at `X` commutes with
  the integral.
* `thm1569KernelWeakLeftUnderIntegral : Thm1569KernelWeakLeftUnderIntegralStatement E`, (K-W-a)
  closed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Integration.ByParts DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- The metric pairing of the gradients of two smooth functions is continuous. -/
theorem continuous_inner_gradientFun_of_contMDiff {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) {f h : M → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ h) :
    Continuous fun q => g.inner q (gradientFun g f q) (gradientFun g h q) := by
  have hP := contMDiffOn_inner_gradient_prod_of_isOpen (IP := 𝓘(ℝ, ℝ)) (P := ℝ) g
    (f := fun _ => f) (h := fun _ => h) isOpen_univ
    (hf.comp contMDiff_snd).contMDiffOn (hh.comp contMDiff_snd).contMDiffOn
  exact (contMDiffOn_univ.1 hP).continuous.comp (continuous_const.prodMk continuous_id :
    Continuous fun q : M => ((0 : ℝ), q))

/-- **(K-W-R3) `SliceDriftGreenStatement`, proved** (generic): on a chart slice, for smooth `f`,
`k` and a compactly supported smooth `v`,
`∫ v (Δk + ∇f·∇k + Δf k) dg_s = ∫ (Δv - ∇f·∇v) k dg_s`. -/
theorem sliceDriftGreen : SliceDriftGreenStatement.{u} := by
  intro I F c s f k v hf hk hv hvc
  have : BorelSpace c.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  simp only [sliceLaplacian]
  set μ := riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) with hμ
  have hL : ∀ {a : c.Carrier → ℝ}, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ a →
      Continuous (laplacian (LeviCivita (c.metric s)) (c.metric s) a) := fun ha =>
    (contMDiff_laplacian_leviCivita (c.metric s) ha).continuous
  have hP : ∀ {a b : c.Carrier → ℝ}, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ a →
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ b → Continuous fun q => (c.metric s).inner q
        (gradientFun (c.metric s) a q) (gradientFun (c.metric s) b q) := fun ha hb =>
    continuous_inner_gradientFun_of_contMDiff (c.metric s) ha hb
  have hz : ∀ q, q ∉ tsupport v →
      laplacian (LeviCivita (c.metric s)) (c.metric s) v q = 0 ∧
        gradientFun (c.metric s) v q = 0 := fun q hq =>
    laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (c.metric s)) (c.metric s)
      (notMem_tsupport_iff_eventuallyEq.mp hq)
  have hcs : ∀ {a : c.Carrier → ℝ}, (∀ q, q ∉ tsupport v → a q = 0) → HasCompactSupport a := by
    intro a ha
    apply hvc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport v)
    intro q hq
    by_contra hqv
    exact hq (ha q hqv)
  -- the five integrands
  have iA : Integrable (fun p => v p * laplacian (LeviCivita (c.metric s)) (c.metric s) k p) μ :=
    (hv.continuous.mul (hL hk)).integrable_of_hasCompactSupport hvc.mul_right
  have iB : Integrable (fun p => v p * (c.metric s).inner p
      (gradientFun (c.metric s) f p) (gradientFun (c.metric s) k p)) μ :=
    (hv.continuous.mul (hP hf hk)).integrable_of_hasCompactSupport hvc.mul_right
  have iC : Integrable (fun p => v p *
      (laplacian (LeviCivita (c.metric s)) (c.metric s) f p * k p)) μ :=
    (hv.continuous.mul ((hL hf).mul hk.continuous)).integrable_of_hasCompactSupport
      hvc.mul_right
  have iD : Integrable (fun p => laplacian (LeviCivita (c.metric s)) (c.metric s) v p * k p) μ :=
    ((hL hv).mul hk.continuous).integrable_of_hasCompactSupport
      (hcs fun q hq => by simp only [Pi.mul_apply, (hz q hq).1, zero_mul])
  have iG : Integrable (fun p => (c.metric s).inner p
      (gradientFun (c.metric s) f p) (gradientFun (c.metric s) v p) * k p) μ :=
    ((hP hf hv).mul hk.continuous).integrable_of_hasCompactSupport
      (hcs fun q hq => by simp only [Pi.mul_apply, (hz q hq).2, map_zero, zero_mul])
  -- Green's second identity: `∫ v Δk = ∫ Δv k`
  have hsec : ∫ p, v p * laplacian (LeviCivita (c.metric s)) (c.metric s) k p ∂μ =
      ∫ p, laplacian (LeviCivita (c.metric s)) (c.metric s) v p * k p ∂μ := by
    have h2 := green_second_identity_of_hasCompactSupport (c.metric s) hv hk (Or.inl hvc)
    simp_rw [← laplacian_levi_eq (c.metric s) hk, ← laplacian_levi_eq (c.metric s) hv] at h2
    have iD' : Integrable (fun p => k p *
        laplacian (LeviCivita (c.metric s)) (c.metric s) v p) μ :=
      iD.congr (Eventually.of_forall fun p => by simp only [mul_comm])
    rw [integral_sub iA iD', sub_eq_zero] at h2
    rw [h2]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [mul_comm])
  -- Green's first identity for `w = v k` against `f`
  have hfirst := integral_gradient_pairing_eq_neg_laplacian_of_compact_left (c.metric s)
    (hv.mul hk) hf hvc.mul_right
  have hpt : ∀ p, (c.metric s).inner p (gradientFun (c.metric s) (v * k) p)
      (gradientFun (c.metric s) f p) =
      v p * (c.metric s).inner p (gradientFun (c.metric s) f p)
          (gradientFun (c.metric s) k p) +
        (c.metric s).inner p (gradientFun (c.metric s) f p)
          (gradientFun (c.metric s) v p) * k p := by
    intro p
    have hm := gradientFun_mul (c.metric s) (x := p) (hv.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp))
    change gradientFun (c.metric s) (fun y => v y * k y) p = _ at hm
    change (c.metric s).inner p (gradientFun (c.metric s) (fun y => v y * k y) p) _ = _
    rw [hm, map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      (c.metric s).symm p (gradientFun (c.metric s) k p),
      (c.metric s).symm p (gradientFun (c.metric s) v p)]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add iB iG] at hfirst
  have hC : ∫ p, (v * k) p * laplacian (LeviCivita (c.metric s)) (c.metric s) f p ∂μ =
      ∫ p, v p * (laplacian (LeviCivita (c.metric s)) (c.metric s) f p * k p) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only [Pi.mul_apply]; ring)
  rw [hC] at hfirst
  have hL1 : ∫ p, v p * (laplacian (LeviCivita (c.metric s)) (c.metric s) k p +
      (c.metric s).inner p (gradientFun (c.metric s) f p) (gradientFun (c.metric s) k p) +
      laplacian (LeviCivita (c.metric s)) (c.metric s) f p * k p) ∂μ =
      (∫ p, v p * laplacian (LeviCivita (c.metric s)) (c.metric s) k p ∂μ) +
      (∫ p, v p * (c.metric s).inner p
        (gradientFun (c.metric s) f p) (gradientFun (c.metric s) k p) ∂μ) +
      ∫ p, v p * (laplacian (LeviCivita (c.metric s)) (c.metric s) f p * k p) ∂μ := by
    have iAB : Integrable (fun p => v p * laplacian (LeviCivita (c.metric s)) (c.metric s) k p +
        v p * (c.metric s).inner p
          (gradientFun (c.metric s) f p) (gradientFun (c.metric s) k p)) μ := iA.add iB
    rw [← integral_add iA iB, ← integral_add iAB iC]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  have hR1 : ∫ p, (laplacian (LeviCivita (c.metric s)) (c.metric s) v p -
      (c.metric s).inner p (gradientFun (c.metric s) f p) (gradientFun (c.metric s) v p)) *
        k p ∂μ =
      (∫ p, laplacian (LeviCivita (c.metric s)) (c.metric s) v p * k p ∂μ) -
      ∫ p, (c.metric s).inner p (gradientFun (c.metric s) f p)
        (gradientFun (c.metric s) v p) * k p ∂μ := by
    rw [← integral_sub iD iG]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  rw [hL1, hR1, hsec]
  linarith [hfirst]

/-- **(K-W-a2) `Thm1569ReproducedGradientStatement`, proved** (TeX l.5710–5711). In the extended
chart of `c₁` at `p₁`, `Φ(z, p) = K(c₁(φ⁻¹ z, s₁); c₀(p, s₀))` is smooth on `target × c₀`
(`contMDiffOn_regularPartHeatKernel_chartProd`), so the first-variable differential passes under
`∫ v(p) · dg_{s₀}(p)` (`hasFDerivAt_integral_smul_compact_support`) and is continuous in `p`
(`ContMDiffAt.fderiv_fst`); `⟨X, ∇h⟩ = dh(X)` is the chart derivative
(`mvfderiv_eq_fderiv_of_isInteriorPoint`), and evaluation at `X` commutes with the integral. -/
theorem thm1569ReproducedGradient : Thm1569ReproducedGradientStatement.{u} := by
  intro I F hI hIl c₁ c₀ s₁ s₀ T h₁ h₀ hT hs₁T h01 p₁ X v hv hvc
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₀.dim))
    c₀.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  let G : c₁.Carrier × c₀.Carrier → ℝ := fun q => F.regularPartHeatKernel
    (c₁.toSpaceTime (q.1, ⟨s₁, interior_subset h₁⟩))
    (c₀.toSpaceTime (q.2, ⟨s₀, interior_subset h₀⟩))
  have hG : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ G := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : c₁.Carrier × c₀.Carrier => ((s₁, q.1), (s₀, q.2))) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)
    refine ContMDiff.congr (hj.comp_contMDiff hι fun _ => ⟨hO₁, hO₀, h01, hs₁T⟩) fun q => ?_
    simp only [Function.comp_apply, G, c₁.chartValue_of_mem _ (interior_subset h₁),
      c₀.chartValue_of_mem _ (interior_subset h₀)]
  -- the kernel in the extended chart of `c₁` at `p₁`
  let e₁ := extChartAt (𝓡 c₁.dim) p₁ p₁
  let Φ : EuclideanSpace ℝ (Fin c₁.dim) × c₀.Carrier → ℝ :=
    fun q => G ((extChartAt (𝓡 c₁.dim) p₁).symm q.1, q.2)
  have hU : IsOpen (extChartAt (𝓡 c₁.dim) p₁).target := isOpen_extChartAt_target p₁
  have hΦ : ContMDiffOn ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ Φ
      ((extChartAt (𝓡 c₁.dim) p₁).target ×ˢ univ) := by
    have hm : ContMDiffOn ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) ∞
        (fun q : EuclideanSpace ℝ (Fin c₁.dim) × c₀.Carrier =>
          ((extChartAt (𝓡 c₁.dim) p₁).symm q.1, q.2))
        ((extChartAt (𝓡 c₁.dim) p₁).target ×ˢ univ) :=
      ((contMDiffOn_extChartAt_symm p₁).comp contMDiffOn_fst fun _ hq => hq.1).prodMk
        contMDiffOn_snd
    exact hG.comp_contMDiffOn hm
  have he₁ : e₁ ∈ (extChartAt (𝓡 c₁.dim) p₁).target := mem_extChartAt_target p₁
  have hopen : IsOpen ((extChartAt (𝓡 c₁.dim) p₁).target ×ˢ (univ : Set c₀.Carrier)) :=
    hU.prod isOpen_univ
  have hD : Continuous fun p : c₀.Carrier => fderiv ℝ (fun z => Φ (z, p)) e₁ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h := (hΦ.contMDiffAt (hopen.mem_nhds (mk_mem_prod he₁ (mem_univ p)))).fderiv_fst
      (m := ∞) (by simp)
    exact h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hint : Integrable (fun p => v p • fderiv ℝ (fun z => Φ (z, p)) e₁)
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    (hv.continuous.smul hD).integrable_of_hasCompactSupport hvc.smul_right
  have hd := RicciFlow.Analysis.Integration.hasFDerivAt_integral_smul_compact_support hU
    (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) Φ hΦ v hv.continuous hvc he₁
  -- `⟨X, ∇h⟩(p₁)` is the chart derivative of `h` applied to `X`
  have hchart : ∀ h : c₁.Carrier → ℝ, MDifferentiableAt (𝓡 c₁.dim) 𝓘(ℝ, ℝ) h p₁ →
      (c₁.metric s₁).inner p₁ X (gradientFun (c₁.metric s₁) h p₁) =
        fderiv ℝ (fun y => h ((extChartAt (𝓡 c₁.dim) p₁).symm y)) e₁ X := by
    intro h hh
    rw [(c₁.metric s₁).symm p₁, inner_gradientFun,
      mvfderiv_eq_fderiv_of_isInteriorPoint BoundarylessManifold.isInteriorPoint hh]
  have hpt : ∀ p, v p * (c₁.metric s₁).inner p₁ X
      (gradientFun (c₁.metric s₁) (fun q => G (q, p)) p₁) =
      (v p • fderiv ℝ (fun z => Φ (z, p)) e₁) X := by
    intro p
    have hmd : MDifferentiableAt (𝓡 c₁.dim) 𝓘(ℝ, ℝ) (fun q => G (q, p)) p₁ :=
      (hG.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) p₁
    exact congrArg (fun r => v p * r) (hchart (fun q => G (q, p)) hmd)
  -- the reproduced value is differentiable at `p₁`
  let Uq : c₁.Carrier → ℝ := fun q => thm1569ReproducedValue F c₀ (interior_subset h₀) v
    (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
  have hd' : HasFDerivAt (fun y => Uq ((extChartAt (𝓡 c₁.dim) p₁).symm y))
      (∫ p, v p • fderiv ℝ (fun z => Φ (z, p)) e₁
        ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) e₁ := hd
  have hUd : MDifferentiableAt (𝓡 c₁.dim) 𝓘(ℝ, ℝ) Uq p₁ := by
    have h1 : MDifferentiableAt (𝓡 c₁.dim) 𝓘(ℝ, ℝ)
        (fun y => Uq ((extChartAt (𝓡 c₁.dim) p₁).symm y)) e₁ :=
      hd'.differentiableAt.mdifferentiableAt
    have h2 := MDifferentiableAt.comp (f := extChartAt (𝓡 c₁.dim) p₁) p₁ h1
      (mdifferentiableAt_extChartAt (mem_chart_source _ p₁))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 c₁.dim) p₁] with q hq
    simp only [Function.comp_apply, (extChartAt (𝓡 c₁.dim) p₁).left_inv hq]
  refine ⟨?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ (X : EuclideanSpace ℝ (Fin c₁.dim))).integrable_comp
      hint).congr (Eventually.of_forall fun p => (hpt p).symm)
  · change (c₁.metric s₁).inner p₁ X (gradientFun (c₁.metric s₁) Uq p₁) = _
    refine (hchart _ hUd).trans ?_
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin c₁.dim) →L[ℝ] ℝ => L X) hd'.fderiv).trans ?_
    refine (ContinuousLinearMap.integral_apply hint X).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun p => (hpt p).symm)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(K-W-R1) `Thm1569PotentialTraceStatement`, proved** (TeX l.5585, traced): the trace of
`Ric + ∇²f - g/(2τ) = 0` (`Thm1569SolitonEq`) is `R + Δf - (dim c)/(2τ) = 0`
(`ricciHessian_shift_trace_eq`, `f` smooth by `thm1569PotentialSliceSmooth`), and
`dim c = dim E` on the nonempty carrier (`limitRowSliceEngine`). -/
theorem thm1569PotentialTrace : Thm1569PotentialTraceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c s hs hsx p
  have hf := thm1569PotentialSliceSmooth (E := E) Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc
    c s hs hsx
  have hO : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  have hsol' := hsol c s hO hsx p
  have hd : c.dim = Module.finrank ℝ E :=
    (limitRowSliceEngine (E := E) Y Z hlim φ R C hZ c s (interior_subset hs)
      (hsx.trans_eq hx₀)).1 ⟨p⟩
  have htr := ricciHessian_shift_trace_eq (c.metric s) hf (1 / (2 * ((x₀.time : ℝ) - s))) p
  have h0 := metricTracePair0SAt_sub (c.metric s) (x := p) (metricRicciAt (c.metric s) p)
    (metricRicciAt (c.metric s) p)
  rw [sub_self, sub_self] at h0
  have hd' : (c.dim : ℝ) = Module.finrank ℝ E := by exact_mod_cast hd
  rw [hsol', h0, finrank_euclideanSpace_fin, hd'] at htr
  have hn : (Module.finrank ℝ E : ℝ) / (2 * ((x₀.time : ℝ) - s)) =
      1 / (2 * ((x₀.time : ℝ) - s)) * (Module.finrank ℝ E : ℝ) := by ring
  simp only [sliceLaplacian]
  rw [hn]
  linarith

/-- **(K-W-R) `Thm1569KernelWeakRightStatement`, proved** (TeX l.5716–5722): J712's glue
`thm1569KernelWeakRight_of_trace_green` over `thm1569PotentialTrace` and `sliceDriftGreen`. -/
theorem thm1569KernelWeakRight : Thm1569KernelWeakRightStatement.{u} E :=
  thm1569KernelWeakRight_of_trace_green thm1569PotentialTrace sliceDriftGreen

/-- **(K-W-a) `Thm1569KernelWeakLeftUnderIntegralStatement`, proved** (TeX l.5710–5711): J712's
glue `thm1569KernelWeakLeftUnderIntegral_of_gradient` over `thm1569ReproducedGradient`. -/
theorem thm1569KernelWeakLeftUnderIntegral : Thm1569KernelWeakLeftUnderIntegralStatement.{u} E :=
  thm1569KernelWeakLeftUnderIntegral_of_gradient thm1569ReproducedGradient

end RicciFlow.Bamler.Structure
