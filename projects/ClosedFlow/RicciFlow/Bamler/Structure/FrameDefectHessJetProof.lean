/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FrameDefectJetNaturality

/-! # (T-c1a) The Hessian in a local parametrization (J758)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613).

We prove `FrameDefectHessJetStatement` (`FrameDefectJetNaturality.lean`, frozen, generic):
for `φ : ℝ^d → M` smooth with injective differential near `y₀`, `d = dim M`, and `f` smooth at
`φ y₀`, `∇²f(dφ bᵢ, dφ bⱼ) = ∂ᵢ∂ⱼ(f ∘ φ) - Γᵏᵢⱼ ∂ₖ(f ∘ φ)` at `y₀`, `b = chartModelBasis ℝ^d`.

* (a0) `chartForm_pullback`: the chart form `∂²Y - Γ ∂Y` of `Y = F ∘ τ` for `G = τ^* g`, in any
  basis, is the chart form of `F` for `g` on `dτ u, dτ v` (the chain-rule computation of
  `ChartFormula.jetHess_eq_chartForm`, for any basis and any vectors).
* (a1) `hessFun_eq_chartForm_at`: `ChartFormula.hessFun_eq_chartForm` for `f` smooth only at
  the point and a normed model space.
* (a2) `frameDefectHessJet`: the statement.

Then (T-c1) `frameDefectJetNaturality`, the tensor-limit passage `thm1569TensorLimitPassage`
(`hpass`) and Theorem 15.69 at `Δ = 4` over `hK`, `hP` only, `thm1569_four_coneALE_noCSR_hT`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure
namespace FrameDefectHessJet

open ChartFormula

/-! ## (a0) The chart form through a change of coordinates -/

section Jet

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {n m : ℕ}

/-- **(a0) The chart form of a pulled back jet.** If `G = τ^* g` and `Y = F ∘ τ` near `w`, `β`
is a basis of the source and `bA = dτ β` a basis of the target, then the chart form of `Y` for
`G` in the basis `β` on `u, v` is the chart form of `F` for `g` on `dτ u, dτ v` in `ε`. -/
theorem chartForm_pullback (ε : Module.Basis (Fin n) ℝ E) (β : Module.Basis (Fin m) ℝ V)
    {τ : V → E} {w : V} {gE : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → ℝ}
    {G : V → V →L[ℝ] V →L[ℝ] ℝ} {Y : V → ℝ}
    (hτ : ContDiffAt ℝ 2 τ w) (hgE : ContDiffAt ℝ 1 gE (τ w)) (hF : ContDiffAt ℝ 2 F (τ w))
    (hsym : ∀ y u v, gE y u v = gE y v u) (hpos : ∀ v, v ≠ 0 → 0 < gE (τ w) v v)
    (hdetε : (gram (gE (τ w)) ε).det ≠ 0)
    (hG : G =ᶠ[𝓝 w] fun z => (gE (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z))
    (hY : Y =ᶠ[𝓝 w] F ∘ τ) (bA : Module.Basis (Fin m) ℝ E)
    (hbA : ∀ i, bA i = fderiv ℝ τ w (β i)) (hdet : (gram (G w) β).det ≠ 0) (u v : V) :
    chartForm β (G w) (fderiv ℝ G w) (fderiv ℝ Y w) (fderiv ℝ (fderiv ℝ Y) w) u v =
      chartForm ε (gE (τ w)) (fderiv ℝ gE (τ w)) (fderiv ℝ F (τ w))
        (fderiv ℝ (fderiv ℝ F) (τ w)) (fderiv ℝ τ w u) (fderiv ℝ τ w v) := by
  set A := fderiv ℝ τ w with hA
  set B := fderiv ℝ (fderiv ℝ τ) w with hB
  set g₀ := gE (τ w) with hg₀
  set Dg := fderiv ℝ gE (τ w) with hDg
  set lam := fderiv ℝ F (τ w) with hlam
  set H₂ := fderiv ℝ (fderiv ℝ F) (τ w) with hH₂
  have hτd : DifferentiableAt ℝ τ w := hτ.differentiableAt (by norm_num)
  have hDτ : ContDiffAt ℝ 1 (fderiv ℝ τ) w := hτ.fderiv_right (by norm_num)
  have hDτd : DifferentiableAt ℝ (fderiv ℝ τ) w := hDτ.differentiableAt (by norm_num)
  have hgEd : DifferentiableAt ℝ gE (τ w) := hgE.differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ F (τ w) := hF.differentiableAt (by norm_num)
  have hg₀s : ∀ u v, g₀ u v = g₀ v u := fun u v => hsym _ u v
  have hBs : ∀ u v, B u v = B v u := fun u v => (hτ.isSymmSndFDerivAt (by simp)) u v
  have hDgs : ∀ u p q, Dg u p q = Dg u q p := by
    intro u p q
    rw [fderiv_apply₂ hgEd, fderiv_apply₂ hgEd]
    have : (fun y => gE y p q) = fun y => gE y q p := funext fun y => hsym y p q
    rw [this]
  have hj1 : gram (G w) β = gram g₀ bA := by
    ext i j
    simp only [gram, Matrix.of_apply, hG.eq_of_nhds, hbA]
    rfl
  have hdetb : (gram g₀ bA).det ≠ 0 := by rw [← hj1]; exact hdet
  have hj2 : ∀ l p q : V, fderiv ℝ G w l p q =
      Dg (A l) (A p) (A q) + g₀ (B l p) (A q) + g₀ (A p) (B l q) := by
    intro l p q
    set G' := fun z => (gE (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z) with hG'
    have hG'd : DifferentiableAt ℝ G' w := by
      have hc : ContDiffAt ℝ 1 (fun z => gE (τ z)) w := hgE.comp w (hτ.of_le (by norm_num))
      have h1 := hc.clm_comp hDτ
      have h2 := (ContinuousLinearMap.flipₗᵢ ℝ V E ℝ).contDiff.comp_contDiffAt w h1
      have h3 := h2.clm_comp hDτ
      have h4 := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).contDiff.comp_contDiffAt w h3
      refine (h4.differentiableAt (by norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      ext u v
      rfl
    rw [hG.fderiv_eq, fderiv_apply₂ hG'd]
    have hcomp : HasFDerivAt (fun z => gE (τ z)) (Dg.comp A) w :=
      hgEd.hasFDerivAt.comp w hτd.hasFDerivAt
    have hs := (hcomp.clm_apply
      (hDτd.hasFDerivAt.clm_apply (hasFDerivAt_const p w))).clm_apply
      (hDτd.hasFDerivAt.clm_apply (hasFDerivAt_const q w))
    have he : (fun z => G' z p q) =
        fun z => gE (τ z) (fderiv ℝ τ z p) (fderiv ℝ τ z q) := rfl
    rw [he, hs.fderiv]
    simp
    ring
  have hj3 : ∀ p : V, fderiv ℝ Y w p = lam (A p) := by
    intro p
    rw [hY.fderiv_eq, fderiv_comp w hFd hτd]
    rfl
  have hj4 : ∀ p q : V, fderiv ℝ (fderiv ℝ Y) w p q = H₂ (A p) (A q) + lam (B p q) := by
    intro p q
    have hev : fderiv ℝ Y =ᶠ[𝓝 w] fun z => (fderiv ℝ F (τ z)).comp (fderiv ℝ τ z) := by
      have h1 := hY.fderiv (𝕜 := ℝ)
      have h2 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ F (τ z) :=
        hτd.continuousAt.eventually ((hF.eventually (by simp)).mono fun y hy =>
          hy.differentiableAt (by norm_num))
      have h3 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ τ z :=
        (hτ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      rw [hz1, fderiv_comp z hz2 hz3]
    rw [hev.fderiv_eq]
    have hFτ : HasFDerivAt (fun z => fderiv ℝ F (τ z)) (H₂.comp A) w :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
        w hτd.hasFDerivAt
    rw [(hFτ.clm_comp hDτd.hasFDerivAt).fderiv]
    simp
    ring
  set μ : E →L[ℝ] ℝ := (1 / 2 : ℝ) • (Dg (A u) (A v) + Dg (A v) (A u) -
      (Dg.flip (A u)).flip (A v)) + g₀ (B u v) with hμ
  have hbr : ∀ l, (fderiv ℝ G w u (β l) v + fderiv ℝ G w v (β l) u -
      fderiv ℝ G w (β l) u v) / 2 = μ (bA l) := by
    intro l
    rw [hbA l, hj2, hj2, hj2]
    simp only [hμ, add_apply, smul_apply,
      sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hDgs (A u) (A (β l)), hDgs (A v) (A (β l)), hBs (β l) u, hBs v u,
      hg₀s (A u) (B (β l) v), hBs (β l) v, hg₀s (A (β l)) (B u v)]
    ring
  have hsum1 : ∑ k, ∑ l, fderiv ℝ Y w (β k) * (gram (G w) β)⁻¹ k l *
      ((fderiv ℝ G w u (β l) v + fderiv ℝ G w v (β l) u - fderiv ℝ G w (β l) u v) / 2) =
      ∑ k, ∑ l, lam (bA k) * (gram g₀ bA)⁻¹ k l * μ (bA l) := by
    rw [hj1]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hbr l, hj3, hbA k]
  have hsum2 := sum_gram_inv_eq g₀ hg₀s hpos bA ε hdetb hdetε lam μ
  have hsum3 : ∑ k, ∑ l, lam (ε k) * (gram g₀ ε)⁻¹ k l * μ (ε l) =
      ∑ k, ∑ l, lam (ε k) * (gram g₀ ε)⁻¹ k l *
        ((Dg (A u) (ε l) (A v) + Dg (A v) (ε l) (A u) - Dg (ε l) (A u) (A v)) / 2) +
        lam (B u v) := by
    rw [← sum_gram_inv_self g₀ hg₀s hpos ε hdetε lam (B u v), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hμ, add_apply, smul_apply,
      sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hDgs (A u) (ε l), hDgs (A v) (ε l)]
    ring
  rw [chartForm_apply, chartForm_apply, hj4]
  linarith [hsum1, hsum2, hsum3]

end Jet

/-! ## (a1) The library Hessian at a point, in the chart at that point -/

section Chart

open DifferentialGeometry.Tensor.Coordinates (chartModelBasis chartGramMatrix chartBasisVecFiber
  partialDeriv centeredChartTangentBasis_repr centeredChartTangentEquiv_apply scalarOnE)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the inverse chart is the inverse trivialization (normed model space). -/
theorem mfderiv_extChartAt_symm_eq_normed (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
        ((extChartAt 𝓘(ℝ, E) x₀).symm y) v := by
  have hx : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  rw [TangentBundle.symmL_trivializationAt hx, (extChartAt 𝓘(ℝ, E) x₀).right_inv hy]
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] in
/-- At the centre of the chart the inverse chart has identity derivative (normed model). -/
theorem mfderiv_extChartAt_symm_self_normed (x₀ : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      ContinuousLinearMap.id ℝ _ := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀)
  simpa [mfderivWithin_univ] using h

theorem chartGramOnE_eq_normed (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (l j : Fin (Module.finrank ℝ E)) :
    chartGramOnE h x₀ l j y = pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm y
      (chartModelBasis E l) (chartModelBasis E j) := by
  simp only [chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
    chartBasisVecFiber, pullbackMetricCoefficients_apply,
    mfderiv_extChartAt_symm_eq_normed x₀ hy]

theorem chartGramMatrix_self_eq_gram_normed (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) :
    chartGramMatrix h x₀ x₀ = gram (pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm
      (extChartAt 𝓘(ℝ, E) x₀ x₀)) (chartModelBasis E) := by
  ext i j
  have hy := chartGramOnE_eq_normed h x₀ (mem_extChartAt_target x₀) i j
  rw [chartGramOnE_def, extChartAt_to_inv] at hy
  exact hy

/-- **(a1) The library Hessian at `x₀` is the chart form in the chart at `x₀`**, for `f` smooth
at `x₀` only and a normed model space (`ChartFormula.hessFun_eq_chartForm`). -/
theorem hessFun_eq_chartForm_at (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x₀) (u v : E) :
    hessFun h f x₀ u v = chartForm (chartModelBasis E)
      (pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x₀))
      (fderiv ℝ (pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀ x₀))
      (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (extChartAt 𝓘(ℝ, E) x₀ x₀))
      (fderiv ℝ (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) x₀).symm y)))
        (extChartAt 𝓘(ℝ, E) x₀ x₀)) u v := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set y₀ := φ x₀ with hy₀
  set ε := chartModelBasis E with hε
  set gE := pullbackMetricCoefficients h φ.symm with hgE
  set F : E → ℝ := fun y => f (φ.symm y) with hF
  have hT : φ.target ∈ 𝓝 y₀ := extChartAt_target_mem_nhds x₀
  have hsymm0 : φ.symm y₀ = x₀ := extChartAt_to_inv x₀
  have hgEs : ContDiffAt ℝ ∞ gE y₀ :=
    (contDiffOn_pullback_metric_coefficients h (isOpen_extChartAt_target x₀)
      (contMDiffOn_extChartAt_symm x₀)).contDiffAt hT
  have hFs : ContDiffAt ℝ ∞ F y₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm y₀ :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt hT
    exact contMDiffAt_iff_contDiffAt.mp (hf.comp_of_eq h1 hsymm0)
  have hgEd : DifferentiableAt ℝ gE y₀ := hgEs.differentiableAt (by simp)
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) y₀ :=
    (hFs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hinv : chartInvGramMatrix h x₀ x₀ = (gram (gE y₀) ε)⁻¹ := by
    rw [chartInvGramMatrix, chartGramMatrix_self_eq_gram_normed]
  have hpd : ∀ i l j, partialDeriv i (chartGramOnE h x₀ l j) y₀ =
      fderiv ℝ gE y₀ (ε i) (ε l) (ε j) := by
    intro i l j
    have hev : chartGramOnE h x₀ l j =ᶠ[𝓝 y₀] fun y => gE y (ε l) (ε j) := by
      filter_upwards [hT] with y hy using chartGramOnE_eq_normed h x₀ hy l j
    rw [partialDeriv, hev.fderiv_eq, fderiv_apply₂ hgEd]
  have hH : ∀ i j, chartIteratedPartialDeriv (I := 𝓘(ℝ, E)) x₀ f i j y₀ =
      fderiv ℝ (fderiv ℝ F) y₀ (ε i) (ε j) := by
    intro i j
    have hs := hDF.hasFDerivAt.clm_apply (hasFDerivAt_const (ε j) y₀)
    have he : partialDeriv j (scalarOnE (I := 𝓘(ℝ, E)) x₀ f) = fun y => fderiv ℝ F y (ε j) := rfl
    rw [chartIteratedPartialDeriv_def, he, partialDeriv, hs.fderiv]
    simp [-DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]
    try rfl
  have h6 : ∀ i j, chartHessianTensor h x₀ f i j x₀ = chartForm ε (gE y₀) (fderiv ℝ gE y₀)
      (fderiv ℝ F y₀) (fderiv ℝ (fderiv ℝ F) y₀) (ε i) (ε j) := by
    intro i j
    rw [chartHessianTensor_def, chartForm_apply]
    simp only [chartChristoffel_def]
    have hsc : scalarOnE (I := 𝓘(ℝ, E)) x₀ f = F := rfl
    rw [← hy₀, hH, hsymm0, hinv, hsc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hpd]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hpk : partialDeriv k F y₀ = fderiv ℝ F y₀ (ε k) := rfl
    rw [hpk]
    ring
  have hexp : ∀ (Q : E →L[ℝ] E →L[ℝ] ℝ) (u v : E),
      Q u v = ∑ i, ∑ j, ε.repr u i * ε.repr v j * Q (ε i) (ε j) := by
    intro Q u v
    conv_lhs => rw [← ε.sum_repr u, ← ε.sum_repr v]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine (hessFun_apply h f x₀ u v).trans ?_
  rw [hexp]
  have hrep : ∀ z : E, (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
      (I := 𝓘(ℝ, E)) x₀).repr z = ε.repr z := fun z =>
    (centeredChartTangentBasis_repr x₀ z).trans (congrArg (chartModelBasis E).repr
      ((centeredChartTangentEquiv_apply (I := 𝓘(ℝ, E)) x₀ z).trans
        (tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓘(ℝ, E)) x₀ z)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hrep u, hrep v, h6]

end Chart

end FrameDefectHessJet

/-! ## (a2) The statement -/

open FrameDefectHessJet ChartFormula
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open DifferentialGeometry.Analysis (jet2 coefficientGram coefficientGramCLM)

namespace FrameDefectHessJet

/-- The Gram matrix in the model basis is the coefficient Gram matrix. -/
theorem gram_chartModelBasis_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V → V →L[ℝ] V →L[ℝ] ℝ) (w : V) :
    gram (b w) (chartModelBasis V) = Matrix.of (coefficientGram b w) := by
  ext l m
  rfl

/-- **(a2-jet)** In the model basis, the chart form of `Y` for `G` is the jet expression
`∂ᵢ∂ⱼY - Γᵏᵢⱼ ∂ₖY` with `Γ = jetChristoffel` of the `2`-jet of the coefficient Gram matrix. -/
theorem chartForm_modelBasis_eq_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : V → V →L[ℝ] V →L[ℝ] ℝ} {Y : V → ℝ} {y₀ : V}
    (hGd : DifferentiableAt ℝ G y₀) (i j : Fin (Module.finrank ℝ V)) :
    chartForm (chartModelBasis V) (G y₀) (fderiv ℝ G y₀) (fderiv ℝ Y y₀)
        (fderiv ℝ (fderiv ℝ Y) y₀) (chartModelBasis V i) (chartModelBasis V j) =
      (jet2 Y y₀).2.2 (chartModelBasis V i) (chartModelBasis V j) -
        ∑ k, DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V)
            (jet2 (coefficientGram G) y₀) i j k *
          (jet2 Y y₀).2.1 (chartModelBasis V k) := by
  have hD1 : ∀ (u : V) l m,
      (jet2 (coefficientGram G) y₀).2.1 u l m =
        fderiv ℝ G y₀ u (chartModelBasis V l) (chartModelBasis V m) := by
    intro u l m
    have h1 : HasFDerivAt (coefficientGram G) ((coefficientGramCLM V).comp (fderiv ℝ G y₀)) y₀ :=
      (coefficientGramCLM V).hasFDerivAt.comp y₀ hGd.hasFDerivAt
    change fderiv ℝ (coefficientGram G) y₀ u l m = _
    rw [h1.fderiv]
    rfl
  have hM : Matrix.of (jet2 (coefficientGram G) y₀).1 = gram (G y₀) (chartModelBasis V) :=
    (gram_chartModelBasis_eq G y₀).symm
  have hΓ : ∀ k, DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V)
      (jet2 (coefficientGram G) y₀) i j k =
      ∑ l, (gram (G y₀) (chartModelBasis V))⁻¹ k l *
        ((fderiv ℝ G y₀ (chartModelBasis V i) (chartModelBasis V l) (chartModelBasis V j) +
          fderiv ℝ G y₀ (chartModelBasis V j) (chartModelBasis V l) (chartModelBasis V i) -
          fderiv ℝ G y₀ (chartModelBasis V l) (chartModelBasis V i) (chartModelBasis V j)) /
            2) := by
    intro k
    unfold DifferentialGeometry.Analysis.jetChristoffel
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hD1, hD1, hD1]
    ring
  rw [chartForm_apply]
  change fderiv ℝ (fderiv ℝ Y) y₀ (chartModelBasis V i) (chartModelBasis V j) - _ =
    fderiv ℝ (fderiv ℝ Y) y₀ (chartModelBasis V i) (chartModelBasis V j) -
      ∑ k, DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V)
          (jet2 (coefficientGram G) y₀) i j k *
        fderiv ℝ Y y₀ (chartModelBasis V k)
  simp only [hΓ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **(a2-chart)** For `φ : ℝ^d → M` smooth at `y₀` with injective differential, `d = dim M`,
and `f` smooth at `φ y₀`, the Hessian on `dφ u, dφ v` is the chart form of `f ∘ φ` for
`φ^* g` in the model basis of `ℝ^d`. -/
theorem hessFun_param_eq_chartForm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : M → ℝ} {φ : EuclideanSpace ℝ (Fin d) → M} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E)
    (hΨ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ φ y₀)
    (hinj : Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀))
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (φ y₀)) (u v : EuclideanSpace ℝ (Fin d)) :
    hessFun g f (φ y₀) (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ u) (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ v) =
      chartForm (chartModelBasis (EuclideanSpace ℝ (Fin d)))
        (pullbackMetricCoefficients g φ y₀) (fderiv ℝ (pullbackMetricCoefficients g φ) y₀)
        (fderiv ℝ (f ∘ φ) y₀) (fderiv ℝ (fderiv ℝ (f ∘ φ)) y₀) u v := by
  set x₀ := φ y₀ with hx₀
  set κ := extChartAt 𝓘(ℝ, E) x₀ with hκ
  set τ : EuclideanSpace ℝ (Fin d) → E := fun v => κ (φ v) with hτdef
  set gE := pullbackMetricCoefficients g κ.symm with hgE
  set F : E → ℝ := fun y => f (κ.symm y) with hF
  have hT : κ.target ∈ 𝓝 (κ x₀) := extChartAt_target_mem_nhds x₀
  have hsrc : ∀ᶠ z in 𝓝 y₀, φ z ∈ κ.source :=
    hΨ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds x₀)
  have hτ : ContDiffAt ℝ ∞ τ y₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt (x := x₀)).comp y₀ hΨ)
  have hgEs : ContDiffAt ℝ ∞ gE (κ x₀) :=
    (contDiffOn_pullback_metric_coefficients g (isOpen_extChartAt_target x₀)
      (contMDiffOn_extChartAt_symm x₀)).contDiffAt hT
  have hsymm0 : κ.symm (κ x₀) = x₀ := extChartAt_to_inv x₀
  have hFs : ContDiffAt ℝ ∞ F (κ x₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ.symm (κ x₀) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt hT
    exact contMDiffAt_iff_contDiffAt.mp (hf.comp_of_eq h1 hsymm0)
  have hsym : ∀ y u v, gE y u v = gE y v u := fun y u v => g.symm _ _ _
  have hpos : ∀ v, v ≠ 0 → 0 < gE (κ x₀) v v := fun v hv =>
    pullbackMetricCoefficients_pos g (f := κ.symm) (x := κ x₀)
      (by rw [mfderiv_extChartAt_symm_self_normed]; exact fun p q hpq => hpq) hv
  have hmd : ∀ᶠ z in 𝓝 y₀, MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) φ z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hΨ.of_le (by simp))).mono
      fun z hz => hz.mdifferentiableAt (by simp)
  have hG : pullbackMetricCoefficients g φ =ᶠ[𝓝 y₀]
      fun z => (gE (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z) := by
    filter_upwards [hmd, hsrc] with z hz1 hz2
    ext u v
    exact (pullbackMetricCoefficients_fderiv_symm g
      (DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ, E) ∞ x₀).symm hz1 hz2 u v).symm
  have hY : (f ∘ φ) =ᶠ[𝓝 y₀] F ∘ τ := by
    filter_upwards [hsrc] with z hz
    simp [F, τ, κ.left_inv hz]
  have hA : ∀ v, mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ v = fderiv ℝ τ y₀ v := by
    intro v
    have hc := mfderiv_comp (I := 𝓡 d) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y₀
      (mdifferentiableAt_extChartAt (mem_chart_source E x₀)) (hΨ.mdifferentiableAt (by simp))
    rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv] at hc
    exact (congrArg (fun T => T v) hc).symm
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E)) hdim).mp hinj
  let bA : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ E :=
    (chartModelBasis (EuclideanSpace ℝ (Fin d))).map
      (LinearEquiv.ofBijective (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) ⟨hinj, hLsurj⟩)
  have hbA : ∀ k, bA k = fderiv ℝ τ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) k) :=
    fun k => by
      simp only [bA, Module.Basis.map_apply]
      exact hA _
  have hε : (gram (gE (κ x₀)) (chartModelBasis E)).det ≠ 0 := by
    rw [gram_chartModelBasis_eq gE (κ x₀)]
    exact ChartScalar.det_coefficientGram_ne_zero' hpos
  have hdet : (gram (pullbackMetricCoefficients g φ y₀)
      (chartModelBasis (EuclideanSpace ℝ (Fin d)))).det ≠ 0 := by
    rw [gram_chartModelBasis_eq (pullbackMetricCoefficients g φ) y₀]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos g hinj hv
  have hpull := chartForm_pullback (τ := τ) (w := y₀) (chartModelBasis E)
    (chartModelBasis (EuclideanSpace ℝ (Fin d))) (hτ.of_le (by simp))
    (hgEs.of_le (by simp)) (hFs.of_le (by simp)) hsym hpos hε hG hY bA hbA hdet u v
  have hchart := hessFun_eq_chartForm_at g x₀ hf (fderiv ℝ τ y₀ u) (fderiv ℝ τ y₀ v)
  exact (congrArg₂ (fun a b => hessFun g f x₀ a b) (hA u) (hA v)).trans
    (hchart.trans hpull.symm)

end FrameDefectHessJet

/-- **(T-c1a) `FrameDefectHessJetStatement`, proved.** The Hessian of `f` at `φ y₀` on the
basis `dφ bᵢ` is the coordinate Hessian of `f ∘ φ` for `φ^* g`: both sides are chart forms
(`hessFun_eq_chartForm_at` in the chart `κ` at `φ y₀`, and `chartForm_pullback` with
`τ = κ ∘ φ`), and in the model basis the chart form is the jet expression. -/
theorem frameDefectHessJet.{v, w} : FrameDefectHessJetStatement.{v, w} := by
  intro d E _ _ _ M _ _ _ _ g f φ U y₀ hd hU hy₀ hφ hinj hf i j
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hΨ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ φ y₀ := (hφ y₀ hy₀).contMDiffAt (hU.mem_nhds hy₀)
  have hGd : DifferentiableAt ℝ (pullbackMetricCoefficients g φ) y₀ :=
    ((contDiffOn_pullback_metric_coefficients g hU hφ).contDiffAt
      (hU.mem_nhds hy₀)).differentiableAt (by simp)
  rw [hessFun_param_eq_chartForm g hdim hΨ (hinj y₀ hy₀) hf]
  exact chartForm_modelBasis_eq_jet hGd i j


/-! ## Closers -/

/-- **(T-c1) `FrameDefectJetNaturalityStatement`, CLOSED**: J746's glue over (T-c1a). -/
theorem frameDefectJetNaturality.{v, w} : FrameDefectJetNaturalityStatement.{v, w} :=
  frameDefectJetNaturality_of_hess frameDefectHessJet

/-- **`hT` / `hpass`: `Thm1569TensorLimitPassageStatement`, CLOSED** (J738's
`thm1569TensorLimitPassage_of_frameC1` over the proved (T-c1)). -/
theorem thm1569TensorLimitPassage.{u, uE} {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Thm1569TensorLimitPassageStatement.{u} E :=
  thm1569TensorLimitPassage_of_frameC1 frameDefectJetNaturality frameDefectJetNaturality

/-- **Theorem 15.69 at `Δ = 4` in every dimension over `hK`, `hP` only** (hDevWA-free):
`thm1569_four_coneALE_noCSR_frameHess` with the proved (T-c1a). -/
theorem thm1569_four_coneALE_noCSR_hT
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR_frameHess frameDefectHessJet hK hP

end RicciFlow.Bamler.Structure
