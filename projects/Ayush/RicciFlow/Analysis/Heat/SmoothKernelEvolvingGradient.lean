/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.SmoothKernelTimeGradient

/-!
# Time derivative of `|∇V|²_{g_t}` along an evolving metric

Ingredient of the `Φ`-gradient estimate [7, Theorem 4.1] along an evolving metric (Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Theorem 3.36, Property (6)).

Fix a point `x` and suppose the metric pairing `r ↦ (g r).inner x`, a family of continuous
bilinear forms on `T_x M`, has derivative `A'` at `t`. Then:
- `hasDerivAt_sharpCLM`: the sharp map `α ↦ α^{♯_{g_r}}` has derivative `-S ∘ A' ∘ S`, where
  `S = ♯_{g_t}`. The proof writes `♯_{g_r} = (♯_{g_t} ∘ ♭_{g_r})⁻¹ ∘ ♯_{g_t}` and differentiates
  the ring inverse at the identity of `End(T_x M)`.
- `hasDerivAt_normGradSqFun_evolving`: for `V` jointly smooth on `(a, b) × M`,
  `∂_r |∇V_r|²_{g_r}(x) = 2 ⟨∇V_t, ∇∂_r V_t⟩_{g_t} - A'(∇V_t, ∇V_t)`.
-/

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Sharp after flat is the identity. -/
theorem sharpCLM_inner (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    sharpCLM g x (g.inner x v) = v := by
  have h : (g.inner x v).toLinearMap = metricFlatMap (I := I) g x v := by
    ext w
    rfl
  change (metricFlatMap (I := I) g x).symm (g.inner x v).toLinearMap = v
  rw [h, LinearEquiv.symm_apply_apply]

/-- Flat after sharp is the identity. -/
theorem inner_sharpCLM (g : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : g.inner x (sharpCLM g x α) = α := by
  ext w
  exact inner_metricSharp (I := I) g x α.toLinearMap w

/-- **Derivative of the sharp map.** If `r ↦ (g r).inner x` has derivative `A'` at `t`, then
`r ↦ ♯_{g_r}` has derivative `-♯_{g_t} ∘ A' ∘ ♯_{g_t}` at `t`. -/
theorem hasDerivAt_sharpCLM {g : ℝ → SmoothRiemannianMetric I M} {x : M} {t : ℝ}
    {A' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : HasDerivAt (fun r => (g r).inner x) A' t) :
    HasDerivAt (fun r => sharpCLM (g r) x)
      (-((sharpCLM (g t) x).comp (A'.comp (sharpCLM (g t) x)))) t := by
  have : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ _
  set S := sharpCLM (g t) x with hSdef
  set B : ℝ → (TangentSpace I x →L[ℝ] TangentSpace I x) := fun r => S.comp ((g r).inner x)
    with hBdef
  have hB : HasDerivAt B (S.comp A') t := by
    have := (hasDerivAt_const t S).clm_comp hg
    simpa [hBdef] using this
  -- each `B r` is a unit, with inverse `♯_{g_r} ∘ ♭_{g_t}`
  have hunit (r : ℝ) : Ring.inverse (B r) = (sharpCLM (g r) x).comp ((g t).inner x) := by
    let u : (TangentSpace I x →L[ℝ] TangentSpace I x)ˣ :=
      { val := B r
        inv := (sharpCLM (g r) x).comp ((g t).inner x)
        val_inv := by
          ext v
          change S ((g r).inner x (sharpCLM (g r) x ((g t).inner x v))) = v
          rw [inner_sharpCLM, hSdef, sharpCLM_inner]
        inv_val := by
          ext v
          change sharpCLM (g r) x ((g t).inner x (S ((g r).inner x v))) = v
          rw [hSdef, inner_sharpCLM, sharpCLM_inner] }
    exact Ring.inverse_unit u
  have hSr : (fun r => sharpCLM (g r) x) = fun r => (Ring.inverse (B r)).comp S := by
    funext r
    rw [hunit r]
    ext α
    change sharpCLM (g r) x α = sharpCLM (g r) x ((g t).inner x (S α))
    rw [hSdef, inner_sharpCLM]
  have hBt : B t = ((1 : (TangentSpace I x →L[ℝ] TangentSpace I x)ˣ) :
      TangentSpace I x →L[ℝ] TangentSpace I x) := by
    ext v
    change S ((g t).inner x v) = v
    rw [hSdef, sharpCLM_inner]
  have hinv : HasDerivAt (fun r => Ring.inverse (B r)) (-(S.comp A')) t := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ)
      (1 : (TangentSpace I x →L[ℝ] TangentSpace I x)ˣ))
    rw [← hBt] at h
    exact (h.comp_hasDerivAt t hB).congr_deriv (by simp)
  rw [hSr]
  have := hinv.clm_comp (hasDerivAt_const t S)
  convert this using 1
  rw [hunit t]
  ext α
  simp [hSdef]

variable [I.Boundaryless]

/-- **Time derivative of the squared gradient norm along an evolving metric.** If
`r ↦ (g r).inner x` has derivative `A'` at `t` and `V` is jointly smooth on `(a, b) × M`, then
`∂_r |∇V_r|²_{g_r}(x) = 2 ⟨∇V_t, ∇∂_r V_t⟩_{g_t} - A'(∇V_t, ∇V_t)` at `t ∈ (a, b)`. -/
theorem hasDerivAt_normGradSqFun_evolving {g : ℝ → SmoothRiemannianMetric I M} {x : M}
    {t : ℝ} {A' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : HasDerivAt (fun r => (g r).inner x) A' t) {V : ℝ → M → ℝ} {a b : ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => V p.1 p.2) (Ioo a b ×ˢ univ))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => normGradSqFun (I := I) (g r) (V r) x)
      (2 * mvfderiv I (fun y => deriv (fun s => V s y) t) x (gradFun (I := I) (g t) (V t) x) -
        A' (gradFun (I := I) (g t) (V t) x) (gradFun (I := I) (g t) (V t) x)) t := by
  have hL := hasDerivAt_mvfderiv_of_contMDiffOn hV ht x
  have hS := hasDerivAt_sharpCLM hg
  have h := hL.clm_apply (hS.clm_apply hL)
  simp_rw [normGradSqFun_eq_apply_sharpCLM]
  refine h.congr_deriv ?_
  set L := mvfderiv I (V t) x
  set L' := mvfderiv I (fun y => deriv (fun s => V s y) t) x
  set S := sharpCLM (g t) x
  rw [gradFun_eq_sharpCLM]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add, map_neg]
  rw [apply_sharpCLM_comm (g t) x L L', apply_sharpCLM_comm (g t) x L (A' (S L))]
  ring

end RicciFlow.Analysis.Heat.SmoothKernel

end
