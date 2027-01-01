/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelWeakTranslationChildren
import RicciFlow.Bamler.Structure.ParallelFieldIntegrationByPartsProof
import RicciFlow.Bamler.Structure.RegularPartKernelLeftGradientRegularityProof
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof
import RicciFlow.Geometry.Operator.Gradient.Support

/-! # Theorem 15.50 (iv): the pointwise identity from the doubly tested one

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5387. Proof of the
generic frozen child `Thm1550KernelPointwiseOfDoubleWeakStatement`
(`Thm1550KernelWeakTranslationChildren.lean`).

With `G(q, p) = K(c₁(q, s₁); c₀(p, s₀))` (jointly smooth on `c₁ × c₀`,
`contMDiffOn_regularPartHeatKernel_chartProd`), `H(q, p) = ⟨∇_q G(·, p), ∇y₁⟩(q)`,
`L(q) = ∫ v(p) H(q, p) dp` and `B(q) = ∫ ⟨∇y₀, ∇v⟩(p) G(q, p) dp`:

* `thm1550KPW_continuous_mfderiv_param`: `H` is jointly continuous (the parametric
  `ContMDiffAt.mfderiv`, read through the trivialization of the tangent bundle);
* `thm1550KPW_integral_swap`: Fubini for continuous integrands vanishing off a compact product;
* the leaf `thm1550KernelPointwiseOfDoubleWeak`: integration by parts in `q` for each `p`
  (`parallelFieldIntegrationByParts`, `Δy₁ = 0`) and Fubini turn `DW(w, v) = 0` into
  `∫ w (L - B) = 0` for every test `w`; `L - B` is continuous, so it vanishes everywhere
  (`eq_zero_of_forall_integral_mul_eq_zero`), in particular at `p₁`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Generic facts -/

/-- **The first-variable gradient pairing of a jointly smooth function is jointly continuous.**
For `G` smooth on `N × P` and smooth `y` on `N`, `(q, p) ↦ ⟨∇_q G(·, p), ∇y⟩(q)` is continuous. -/
theorem thm1550KPW_continuous_mfderiv_param {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold J ∞ P] (g : SmoothRiemannianMetric (𝓡 d) N) {G : N → P → ℝ}
    (hG : ContMDiff ((𝓡 d).prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry G)) {y : N → ℝ}
    (hy : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ y) :
    Continuous fun z : N × P =>
      g.inner z.1 (gradientFun g (fun q => G q z.2) z.1) (gradientFun g y z.1) := by
  let X : Cₛ^∞⟮𝓡 d; EuclideanSpace ℝ (Fin d), (TangentSpace (𝓡 d) : N → Type _)⟯ :=
    gradG (I := 𝓡 d) g ⟨y, hy⟩
  have hpt : ∀ z : N × P, g.inner z.1 (gradientFun g (fun q => G q z.2) z.1)
      (gradientFun g y z.1) = mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (fun q => G q z.2) z.1 (X z.1) := by
    intro z
    rw [inner_gradientFun]
    rfl
  simp only [hpt]
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  let e₀ := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) z₀.1
  have hf : ContMDiffAt (((𝓡 d).prod J).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun (z : N × P) (q : N) => G q z.2) (z₀, z₀.1) :=
    (hG.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))).contMDiffAt
  have hdf := ContMDiffAt.mfderiv (I := 𝓡 d) (I' := 𝓘(ℝ, ℝ))
    (fun (z : N × P) (q : N) => G q z.2) Prod.fst hf contMDiffAt_fst (m := ∞) (by simp)
  have hX : ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun x => (e₀ ⟨x, X x⟩).2) z₀.1 :=
    (Bundle.contMDiffAt_section (n := ∞) z₀.1).mp X.contMDiff.contMDiffAt
  have hX' : ContMDiffAt ((𝓡 d).prod J) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (fun z : N × P => (e₀ ⟨z.1, X z.1⟩).2) z₀ := hX.comp z₀ contMDiffAt_fst
  refine (hdf.clm_apply hX').continuousAt.congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (e₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ (TangentSpace (𝓡 d)) z₀.1))]
    with z hz
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space]
  change mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (fun q => G q z.2) z.1
      (e₀.symmL ℝ z.1 ((e₀ ⟨z.1, X z.1⟩).2)) =
    mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (fun q => G q z.2) z.1 (X z.1)
  congr 1
  rw [e₀.symmL_apply hz]
  exact Bundle.Trivialization.symm_apply_apply_mk e₀ hz (X z.1)

/-- `⟨∇y, ∇f⟩` is continuous for smooth `y`, `f`. -/
theorem thm1550KPW_continuous_inner_grad {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {y f : N → ℝ}
    (hy : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ y) (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) :
    Continuous fun p => g.inner p (gradientFun g y p) (gradientFun g f p) := by
  let gy : Cₛ^∞⟮𝓡 d; EuclideanSpace ℝ (Fin d), (TangentSpace (𝓡 d) : N → Type _)⟯ :=
    gradG (I := 𝓡 d) g ⟨y, hy⟩
  refine (tangentSectionAction_contMDiff (I := 𝓡 d) gy hf).continuous.congr fun p => ?_
  exact tangentSectionAction_eq_inner_grad_g (I := 𝓡 d) g ⟨f, hf⟩ gy p

/-- **Fubini for continuous integrands vanishing off a compact product.** -/
theorem thm1550KPW_integral_swap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] [SigmaFinite μ]
    [SigmaFinite ν] {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) {Sx : Set X}
    {Sy : Set Y} (hSx : IsCompact Sx) (hSy : IsCompact Sy) (hSxc : IsClosed Sx)
    (hSyc : IsClosed Sy) (hf0 : ∀ q p, (q, p) ∉ Sx ×ˢ Sy → f q p = 0) :
    ∫ q, ∫ p, f q p ∂ν ∂μ = ∫ p, ∫ q, f q p ∂μ ∂ν := by
  refine integral_integral_swap (hf.integrable_of_hasCompactSupport ?_)
  exact HasCompactSupport.intro' (hSx.prod hSy) (hSxc.prod hSyc) fun z hz => hf0 z.1 z.2 hz

/-! ## The leaf -/

/-- **`Thm1550KernelPointwiseOfDoubleWeakStatement` holds.** -/
theorem thm1550KernelPointwiseOfDoubleWeak :
    Thm1550KernelPointwiseOfDoubleWeakStatement.{u} := by
  intro I F hI hIl c₁ c₀ s₁ s₀ T h₁ h₀ hT hs₁T h01 y₁ y₀ hy₁ hy₀ hΔ v hv hvc hDW p₁
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : BorelSpace c₁.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₀.dim))
    c₀.Carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₁.dim))
    c₁.Carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₀.dim)) c₀.Carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  set μ₀ := riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) with hμ₀
  set μ₁ := riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁) with hμ₁
  set g₁ := c₁.metric s₁ with hg₁
  set g₀ := c₀.metric s₀ with hg₀
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)⟩
  -- the kernel on the product of the two chart slices
  set G : c₁.Carrier → c₀.Carrier → ℝ := fun q p => F.regularPartHeatKernel
    (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
    (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩)) with hGdef
  have hGs : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry G) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hI hIl c₁ c₀ hT
    have hι : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : c₁.Carrier × c₀.Carrier => ((s₁, q.1), (s₀, q.2))) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)
    refine ContMDiff.congr (hj.comp_contMDiff hι fun _ => ⟨hO₁, hO₀, h01, hs₁T⟩) fun q => ?_
    simp only [Function.comp_apply, hGdef, c₁.chartValue_of_mem _ (interior_subset h₁),
      c₀.chartValue_of_mem _ (interior_subset h₀)]
    rfl
  have hGc : Continuous (Function.uncurry G) := hGs.continuous
  have hGp : ∀ p, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ fun q => G q p := fun p =>
    hGs.comp (contMDiff_id.prodMk contMDiff_const)
  -- the gradient pairing `H` and the two limit functions
  set H : c₁.Carrier → c₀.Carrier → ℝ := fun q p =>
    g₁.inner q (gradientFun g₁ (fun q' => G q' p) q) (gradientFun g₁ y₁ q) with hHdef
  have hHc : Continuous (Function.uncurry H) :=
    thm1550KPW_continuous_mfderiv_param g₁ hGs hy₁
  set B₀ : c₀.Carrier → ℝ := fun p =>
    g₀.inner p (gradientFun g₀ y₀ p) (gradientFun g₀ v p) with hB₀
  have hB₀c : Continuous B₀ := thm1550KPW_continuous_inner_grad g₀ hy₀ hv
  have hB₀0 : ∀ p ∉ tsupport v, B₀ p = 0 := fun p hp => by
    simp only [hB₀, RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g₀ hp,
      map_zero]
  have hv0 : ∀ p ∉ tsupport v, v p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  set L : c₁.Carrier → ℝ := fun q => ∫ p, v p * H q p ∂μ₀ with hLdef
  set Bq : c₁.Carrier → ℝ := fun q => ∫ p, B₀ p * G q p ∂μ₀ with hBqdef
  set V : c₁.Carrier → ℝ := fun q => ∫ p, v p * G q p ∂μ₀ with hVdef
  have hcont : ∀ k : c₀.Carrier → ℝ, Continuous k → (∀ p ∉ tsupport v, k p = 0) →
      ∀ K : c₁.Carrier → c₀.Carrier → ℝ, Continuous (Function.uncurry K) →
      Continuous fun q => ∫ p, k p * K q p ∂μ₀ := by
    intro k hk hk0 K hK
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (f := fun q p => k p * K q p)
      hvc.isCompact ((hk.comp continuous_snd).mul hK).continuousOn
      fun q p _ hp => by rw [hk0 p hp, zero_mul]
  have hintp : ∀ k : c₀.Carrier → ℝ, Continuous k → (∀ p ∉ tsupport v, k p = 0) →
      ∀ K : c₀.Carrier → ℝ, Continuous K → Integrable (fun p => k p * K p) μ₀ :=
    fun k hk hk0 K hK => (hk.mul hK).integrable_of_hasCompactSupport
      (HasCompactSupport.intro' hvc.isCompact (isClosed_tsupport v) fun p hp => by
        simp only [Pi.mul_apply, hk0 p hp, zero_mul])
  have hLc : Continuous L := hcont v hv.continuous hv0 H hHc
  have hBqc : Continuous Bq := hcont B₀ hB₀c hB₀0 G hGc
  have hVc : Continuous V := hcont v hv.continuous hv0 G hGc
  -- `∫ w (L - B) = 0` for every test function `w`
  have hint : ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w →
      HasCompactSupport w → tsupport w ⊆ univ → ∫ q, w q * (L q - Bq q) ∂μ₁ = 0 := by
    intro w hw hwc _
    have hw0 : ∀ q ∉ tsupport w, w q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport hq
    set A : c₁.Carrier → ℝ := fun q =>
      g₁.inner q (gradientFun g₁ y₁ q) (gradientFun g₁ w q) with hAdef
    have hAc : Continuous A := thm1550KPW_continuous_inner_grad g₁ hy₁ hw
    have hA0 : ∀ q ∉ tsupport w, A q = 0 := fun q hq => by
      simp only [hAdef, RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g₁ hq,
        map_zero]
    have hintq : ∀ k : c₁.Carrier → ℝ, Continuous k → (∀ q ∉ tsupport w, k q = 0) →
        ∀ K : c₁.Carrier → ℝ, Continuous K → Integrable (fun q => k q * K q) μ₁ :=
      fun k hk hk0 K hK => (hk.mul hK).integrable_of_hasCompactSupport
        (HasCompactSupport.intro' hwc.isCompact (isClosed_tsupport w) fun q hq => by
          simp only [Pi.mul_apply, hk0 q hq, zero_mul])
    have hprod0 : ∀ (k : c₁.Carrier → ℝ) (k' : c₀.Carrier → ℝ), (∀ q ∉ tsupport w, k q = 0) →
        (∀ p ∉ tsupport v, k' p = 0) → ∀ (K : c₁.Carrier → c₀.Carrier → ℝ) q p,
        (q, p) ∉ tsupport w ×ˢ tsupport v → k q * (k' p * K q p) = 0 := by
      intro k k' hk hk' K q p hqp
      simp only [mem_prod, not_and_or] at hqp
      rcases hqp with hq | hp
      · rw [hk q hq, zero_mul]
      · rw [hk' p hp, zero_mul, mul_zero]
    -- the doubly tested identity, split
    have hD := hDW w hw hwc
    have hsplit : ∀ q, ∫ p, (A q * v p + w q * B₀ p) * G q p ∂μ₀ =
        A q * V q + w q * Bq q := by
      intro q
      have e : (fun p => (A q * v p + w q * B₀ p) * G q p) =
          fun p => A q * (v p * G q p) + w q * (B₀ p * G q p) := by
        funext p
        ring
      have i1 : Integrable (fun p => v p * G q p) μ₀ :=
        hintp v hv.continuous hv0 (fun p => G q p) (hGc.comp (Continuous.prodMk_right q))
      have i2 : Integrable (fun p => B₀ p * G q p) μ₀ :=
        hintp B₀ hB₀c hB₀0 (fun p => G q p) (hGc.comp (Continuous.prodMk_right q))
      rw [e, integral_add (i1.const_mul (A q)) (i2.const_mul (w q)), integral_const_mul,
        integral_const_mul]
    have hD' : ∫ q, (A q * V q + w q * Bq q) ∂μ₁ = 0 := by
      rw [← hD]
      simp only [thm1550ChartDoubleWeak]
      exact integral_congr_ae (Eventually.of_forall fun q => (hsplit q).symm)
    rw [integral_add (hintq A hAc hA0 V hVc) (hintq w hw.continuous hw0 Bq hBqc)] at hD'
    -- Fubini and integration by parts in `q` for each `p`
    have hIBP : ∀ p, ∫ q, A q * G q p ∂μ₁ = -∫ q, w q * H q p ∂μ₁ := fun p =>
      (parallelFieldIntegrationByParts c₁.dim c₁.Carrier g₁ y₁ (fun q => G q p) hy₁ (hGp p)
        hΔ).2 w hw hwc
    have hAV : ∫ q, A q * V q ∂μ₁ = -∫ q, w q * L q ∂μ₁ := by
      calc ∫ q, A q * V q ∂μ₁ = ∫ q, ∫ p, A q * (v p * G q p) ∂μ₀ ∂μ₁ := by
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            exact (integral_const_mul _ _).symm
        _ = ∫ p, ∫ q, A q * (v p * G q p) ∂μ₁ ∂μ₀ :=
            thm1550KPW_integral_swap μ₁ μ₀ (f := fun q p => A q * (v p * G q p))
              ((hAc.comp continuous_fst).mul ((hv.continuous.comp continuous_snd).mul hGc))
              hwc.isCompact hvc.isCompact (isClosed_tsupport w) (isClosed_tsupport v)
              (hprod0 A v hA0 hv0 G)
        _ = ∫ p, v p * ∫ q, A q * G q p ∂μ₁ ∂μ₀ := by
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            dsimp only
            ring
        _ = -∫ p, ∫ q, w q * (v p * H q p) ∂μ₁ ∂μ₀ := by
            rw [← integral_neg]
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            dsimp only
            rw [hIBP p, mul_neg, ← integral_const_mul]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            dsimp only
            ring
        _ = -∫ q, ∫ p, w q * (v p * H q p) ∂μ₀ ∂μ₁ := by
            rw [thm1550KPW_integral_swap μ₁ μ₀ (f := fun q p => w q * (v p * H q p))
              ((hw.continuous.comp continuous_fst).mul
                ((hv.continuous.comp continuous_snd).mul hHc))
              hwc.isCompact hvc.isCompact (isClosed_tsupport w) (isClosed_tsupport v)
              (hprod0 w v hw0 hv0 H)]
        _ = -∫ q, w q * L q ∂μ₁ := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            dsimp only
            exact integral_const_mul _ _
    have hsub : (fun q => w q * (L q - Bq q)) = fun q => w q * L q - w q * Bq q := by
      funext q
      ring
    rw [hsub, integral_sub (hintq w hw.continuous hw0 L hLc)
      (hintq w hw.continuous hw0 Bq hBqc)]
    linarith
  have h0 := eq_zero_of_forall_integral_mul_eq_zero g₁ isOpen_univ
    (hLc.sub hBqc).continuousOn hint (mem_univ p₁)
  have h1 : L p₁ = Bq p₁ := sub_eq_zero.1 h0
  exact h1

end RicciFlow.Bamler.Structure
