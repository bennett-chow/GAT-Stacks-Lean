/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Bundle.PartialMfderiv.Interior
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-!
# Time derivatives of squared gradient norms for a fixed metric

The `Φ`-gradient estimate behind Property (6) in the proof of Bamler, *Compactness theory of
the space of super Ricci flows*, Inventiones 2023, Theorem 3.36 (static case) uses
`∂_r |∇V_r|² = 2 ⟨∇V_r, ∇∂_r V_r⟩` for a jointly smooth `V` and a fixed metric `g`. This file
proves it on a boundaryless manifold.

- `hasDerivAt_clm_of_apply`: a family of continuous linear maps on a finite-dimensional space
  is differentiable once all its applications are.
- `hasDerivAt_mvfderiv_of_contMDiffOn`: `r ↦ dV_r(x)` has derivative `d(∂_r V)_r(x)`, from
  DifferentialGeometry's pointwise `hasDerivAt_mvfderiv_of_contMDiffAt`.
- `hasDerivAt_normGradSqFun_of_contMDiffOn`: the derivative of `r ↦ |∇V_r|²(x)`.
-/

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

/-- A family of continuous linear maps on a finite-dimensional space is differentiable when all
its applications are, with the obvious derivative. -/
theorem hasDerivAt_clm_of_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : ℝ → A →L[ℝ] B} {f' : A →L[ℝ] B} {t : ℝ}
    (h : ∀ v, HasDerivAt (fun s => f s v) (f' v) t) : HasDerivAt f f' t := by
  let φ : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e : (A →L[ℝ] B) ≃L[ℝ] Fin (Module.finrank ℝ A) → B :=
    (φ.arrowCongr (1 : B ≃L[ℝ] B)).trans (ContinuousLinearEquiv.piRing _)
  have he : HasDerivAt (fun s => e (f s)) (e f') t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    exact h _
  have := (e.symm : (Fin (Module.finrank ℝ A) → B) →L[ℝ] (A →L[ℝ] B)).hasFDerivAt.comp_hasDerivAt
    t he
  have h2 : (⇑(e.symm : (Fin (Module.finrank ℝ A) → B) →L[ℝ] (A →L[ℝ] B)) ∘
      fun s => e (f s)) = f := funext fun s => by simp
  rw [h2] at this
  simpa using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- Time derivative of the spatial differential of a jointly smooth function at a time in an
open interval of joint smoothness. -/
theorem hasDerivAt_mvfderiv_of_contMDiffOn {V : ℝ → M → ℝ} {a b : ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => V p.1 p.2) (Ioo a b ×ˢ univ))
    {r : ℝ} (hr : r ∈ Ioo a b) (x : M) :
    HasDerivAt (fun s => mvfderiv I (V s) x)
      (mvfderiv I (fun y => deriv (fun s => V s y) r) x) r := by
  have hopen (c : ℝ) (hc : c ∈ Ioo a b) (y : M) : Ioo a b ×ˢ (univ : Set M) ∈ 𝓝 (c, y) :=
    prod_mem_nhds (Ioo_mem_nhds hc.1 hc.2) univ_mem
  have hat (c : ℝ) (hc : c ∈ Ioo a b) (y : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => V p.1 p.2) (c, y) :=
    (hV (c, y) ⟨hc, mem_univ _⟩).contMDiffAt (hopen c hc y)
  -- smoothness of each slice
  have hslice (c : ℝ) (hc : c ∈ Ioo a b) (y : M) : MDifferentiableAt I 𝓘(ℝ, ℝ) (V c) y :=
    ((hat c hc y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  -- clamp the time variable into a compact subinterval
  set a' := (a + r) / 2
  set b' := (r + b) / 2
  have ha' : a < a' := by simp only [a']; linarith [hr.1]
  have hb' : b' < b := by simp only [b']; linarith [hr.2]
  have hclamp (s : ℝ) : max a' (min s b') ∈ Ioo a b :=
    ⟨lt_of_lt_of_le ha' (le_max_left _ _),
      lt_of_le_of_lt (max_le (by simp only [a', b']; linarith [hr.1, hr.2]) (min_le_right _ _))
        hb'⟩
  set F : ℝ → M → ℝ := fun s => V (max a' (min s b')) with hF
  have hnear : ∀ᶠ s in 𝓝 r, max a' (min s b') = s := by
    filter_upwards [Ioo_mem_nhds (show a' < r by simp only [a']; linarith [hr.1])
      (show r < b' by simp only [b']; linarith [hr.2])] with s hs
    rw [min_eq_left hs.2.le, max_eq_right hs.1.le]
  have hFV : ∀ᶠ s in 𝓝 r, F s = V s := hnear.mono fun s hs => by simp only [hF, hs]
  -- the hypotheses of the pointwise lemma
  have hFjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (fun p : ℝ × M => F p.1 p.2) (r, x) := by
    refine ((hat r hr x).of_le (by simp)).congr_of_eventuallyEq ?_
    have := (continuous_fst.tendsto (r, x)).eventually hnear
    filter_upwards [this] with p hp
    simp only [hF, hp]
  have hFdiff (s : ℝ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (F s) x := hslice _ (hclamp s) x
  have htimeV (y : M) : HasDerivAt (fun s => V s y) (deriv (fun s => V s y) r) r := by
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => V s y) r :=
      (hat r hr y).comp r (contMDiffAt_id.prodMk contMDiffAt_const)
    exact ((contMDiffAt_iff_contDiffAt.mp hc).differentiableAt (by simp)).hasDerivAt
  have htime (y : M) : HasDerivAt (fun s => F s y) (deriv (fun s => V s y) r) r :=
    (htimeV y).congr_of_eventuallyEq (hFV.mono fun s hs => congrFun hs y)
  have hFt : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => deriv (fun s => V s y) r) x := by
    have hd := DifferentialGeometry.timeDeriv_smoothAt (F := fun p : ℝ × M => V p.1 p.2)
      (m := ∞) (hat r hr x) (by simp)
    exact (hd.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  -- assemble
  refine hasDerivAt_clm_of_apply fun v => ?_
  have h := hasDerivAt_mvfderiv_of_contMDiffAt BoundarylessManifold.isInteriorPoint hFjoint
    hFdiff hFt htime v
  exact h.congr_of_eventuallyEq
    (hFV.mono fun s hs => congrArg (fun G => mvfderiv I G x v) hs.symm)

omit [I.Boundaryless] in
/-- The metric sharp `α ↦ α^♯` as a continuous linear map on covectors. -/
def sharpCLM (g : SmoothRiemannianMetric I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    ((metricFlatMap (I := I) g x).symm.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ)

omit [I.Boundaryless] in
/-- The sharp of a covector, evaluated against another covector, is symmetric. -/
theorem apply_sharpCLM_comm (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : α (sharpCLM g x β) = β (sharpCLM g x α) := by
  have h1 : g.inner x (sharpCLM g x α) (sharpCLM g x β) = α (sharpCLM g x β) :=
    inner_metricSharp (I := I) g x α.toLinearMap _
  have h2 : g.inner x (sharpCLM g x β) (sharpCLM g x α) = β (sharpCLM g x α) :=
    inner_metricSharp (I := I) g x β.toLinearMap _
  rw [← h1, ← h2, g.symm]

omit [I.Boundaryless] in
/-- The gradient is the sharp of the differential. -/
theorem gradFun_eq_sharpCLM (g : SmoothRiemannianMetric I M) (F : M → ℝ) (x : M) :
    gradFun (I := I) g F x = sharpCLM g x (mvfderiv I F x) :=
  rfl

omit [I.Boundaryless] in
/-- `|∇F|² = dF(∇F)`. -/
theorem normGradSqFun_eq_apply_sharpCLM (g : SmoothRiemannianMetric I M) (F : M → ℝ) (x : M) :
    normGradSqFun (I := I) g F x = mvfderiv I F x (sharpCLM g x (mvfderiv I F x)) := by
  rw [← gradFun_eq_sharpCLM]
  exact inner_gradFun (I := I) g F x _

/-- **Commutation of time and space derivatives.** For a fixed metric and `V` jointly smooth
on `(a, b) × M`, `∂_r |∇V_r|²(x) = 2 ⟨∇V_r, ∇∂_r V_r⟩(x)`. -/
theorem hasDerivAt_normGradSqFun_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {V : ℝ → M → ℝ} {a b : ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => V p.1 p.2) (Ioo a b ×ˢ univ))
    {r : ℝ} (hr : r ∈ Ioo a b) (x : M) :
    HasDerivAt (fun s => normGradSqFun (I := I) g (V s) x)
      (2 * mvfderiv I (fun y => deriv (fun s => V s y) r) x (gradFun (I := I) g (V r) x)) r := by
  have hL := hasDerivAt_mvfderiv_of_contMDiffOn hV hr x
  have h := hL.clm_apply ((sharpCLM g x).hasFDerivAt.comp_hasDerivAt r hL)
  simp_rw [normGradSqFun_eq_apply_sharpCLM]
  refine h.congr_deriv ?_
  rw [gradFun_eq_sharpCLM, Function.comp_apply, apply_sharpCLM_comm g x (mvfderiv I (V r) x)]
  ring

end RicciFlow.Analysis.Heat.SmoothKernel

end
