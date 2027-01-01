/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowDomainSmoothSplit

/-! # Box 2.18, (Cf-2): the Jacobi inner product along the homothety flow, over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770
(`∇²f = g/2`, l.767). The target is (Cf-2) `HomothetyFlowJacobiInnerStatement`
(`HomothetyFlowConformalSplit.lean`). Write `W = -2∇f` (`coneRadialHomothetyField`), `D_τ`
(`homothetyFlowDomain`), `Φ_τ` (`homothetyFlowMap`), `J(x)` for the maximal interval of the
integral curve of `W` through `x` and `Ψ_σ x` for the maximal flow
(`maximalIntegralCurve W x σ`, TauCeti, vendored in the foundation).

* (Jc-L, child, generic Riemannian, no Hessian hypothesis) `HomothetyMaxFlowLieDerivStatement`:
  `σ ↦ g(dΨ_σ v, dΨ_σ w)` (at `Ψ_σ y`) has derivative `-2(∇²f(v, w) + ∇²f(w, v))` at `σ = 0`,
  i.e. `𝓛_W g = -2 (∇²f + (∇²f)ᵀ)`.
* (Jc-S, PROVED here: `homothetyFlowJacobiInner_shift`, generic flow law) for `a ∈ D_τ` and
  `s, t ∈ [0, τ]`, `g(dΦ_s v, dΦ_s w) = g(dΨ_{s-t} v', dΨ_{s-t} w')` at `y = Φ_t a`,
  `v' = dΦ_t v`, `w' = dΦ_t w`: `Φ_r = Ψ_r` near `a` (J514), `Ψ_s = Ψ_{s-t} ∘ Ψ_t` near `a`
  (`TauCeti.maximalIntegralCurve_add`) and the chain rule.
* (Glue, PROVED here: `homothetyFlowJacobiInner_of_children`) by (Jc-S) the function of (Cf-2)
  is `σ ↦ k(σ - t)` on `[0, τ]`, with `k` the function of (Jc-L) at `(y, v', w')`; (Jc-L) and
  `∇²f = g/2` give `k'(0) = -2 g(v', w') = -2 k(0)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## Child -/

/-- **Child (Jc-L): the Lie derivative of `g` along the homothety field.** On a Hausdorff
Riemannian `n`-manifold with a smooth `f`, write `W = -2∇f` and `Ψ_σ` for its maximal flow. For
`y ∈ M` and `v, w ∈ T_y M`, the function `k(σ) = g(dΨ_σ v, dΨ_σ w)` (at `Ψ_σ y`) has derivative
`-2(∇²f(v, w) + ∇²f(w, v))` at `σ = 0`. No Hessian hypothesis.
*Why true:* `(y, 0)` lies in the open domain of the jointly smooth maximal flow
(`TauCeti.isOpen_maximalIntegralCurveFlowDomain`, `TauCeti.contMDiffOn_maximalIntegralCurve`), so
`k` is defined near `0`. `k'(0) = (𝓛_W g)(v, w)` by definition of the Lie derivative, and for the
Levi-Civita connection `(𝓛_X g)(v, w) = g(∇_v X, w) + g(v, ∇_w X)`, `g(∇_v ∇f, w) = ∇²f(v, w)`.
With `X = W = -2∇f` this is `-2(∇²f(v, w) + ∇²f(w, v))`.
*Proof plan (split next):* in the chart at `y` (coordinates `x`, metric matrix `G`, field `W̃`):
(Jc-L1) variational equation `∂_σ D_xΨ̃_σ = DW̃(Ψ̃_σ) D_xΨ̃_σ` (symmetry of second derivatives of
the jointly smooth flow, `ContDiffAt.isSymmSndFDerivAt`), and `D_xΨ̃_0 = id`; (Jc-L2) chain rule
`k'(0) = DG[W̃](v, w) + G(DW̃ v, w) + G(v, DW̃ w)`, after converting the tangent spaces at `Ψ_σ y`
to the chart at `y` (`tangentCoordChange`); (Jc-L3) coordinate identity: with
`W̃^k = -2 G^{kl} ∂_l f` and `∇²f_{ij} = ∂_i∂_j f - Γ^k_{ij} ∂_k f` (`chartHessianTensor`),
`DG[W̃] + DW̃ᵀG + G DW̃ = -4 ∇²f` (Christoffel symbols of `G`).
*Size:* 150–250 lines in total. -/
def HomothetyMaxFlowLieDerivStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (y : M)
    (v w : TangentSpace (𝓡 n) y),
    HasDerivAt
      (fun σ => g.inner (maximalIntegralCurve (coneRadialHomothetyField g f) y σ)
        (mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y v)
        (mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y w))
      (-2 * (hessFun (I := 𝓡 n) g f y v w + hessFun (I := 𝓡 n) g f y w v)) 0

/-! ## (Jc-S): the flow law along `[0, τ]` -/

section Shift

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [T2Space M] in
/-- `D_τ ⊆ D_s` for `s ∈ [0, τ]`. -/
theorem mem_homothetyFlowDomain_of_mem_Icc (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ)
    {τ s : ℝ} (hs : s ∈ Icc 0 τ) {a : M} (ha : a ∈ homothetyFlowDomain g f τ) :
    a ∈ homothetyFlowDomain g f s := by
  obtain ⟨γ, h0, hγ⟩ := ha
  exact ⟨γ, h0, hγ.mono (Icc_subset_Icc_right hs.2)⟩

/-- The time-`σ` maximal flow of `W = -2∇f` is differentiable at `y` when `σ ∈ J(y)`. -/
theorem mdifferentiableAt_homothetyMaxFlow (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {y : M} {σ : ℝ}
    (hσ : σ ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f) y) :
    MDifferentiableAt (𝓡 n) (𝓡 n)
      (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x σ) y := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hFopen := TauCeti.isOpen_maximalIntegralCurveFlowDomain hv
  have hsm := TauCeti.contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv
  have hmem : (y, σ) ∈ TauCeti.maximalIntegralCurveFlowDomain (coneRadialHomothetyField g f) :=
    hσ
  exact ((hsm.contMDiffAt (hFopen.mem_nhds hmem)).comp y
    (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero

/-- **(Jc-S) The flow law for the Jacobi inner product.** For `a ∈ D_τ` and `s, t ∈ [0, τ]`,
`g(dΦ_s v, dΦ_s w) = g(dΨ_{s-t} (dΦ_t v), dΨ_{s-t} (dΦ_t w))` at `Ψ_{s-t}(Φ_t a)`. -/
theorem homothetyFlowJacobiInner_shift (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} {a : M} (ha : a ∈ homothetyFlowDomain g f τ)
    (v w : TangentSpace (𝓡 n) a) {t s : ℝ} (ht : t ∈ Icc 0 τ) (hs : s ∈ Icc 0 τ) :
    g.inner (homothetyFlowMap g f s a)
        (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f s) a v)
        (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f s) a w) =
      g.inner (maximalIntegralCurve (coneRadialHomothetyField g f)
          (homothetyFlowMap g f t a) (s - t))
        (mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x (s - t))
          (homothetyFlowMap g f t a) (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a v))
        (mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x (s - t))
          (homothetyFlowMap g f t a) (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a w)) := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hFopen := TauCeti.isOpen_maximalIntegralCurveFlowDomain hv
  have haJ : ∀ r ∈ Icc 0 τ,
      r ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f) a := fun r hr => by
    have h := mem_homothetyFlowDomain_of_mem_Icc g f hr ha
    rw [homothetyFlowDomain_eq_preimage g f hr.1] at h
    exact h
  have hEq : ∀ r ∈ Icc 0 τ, homothetyFlowMap g f r =ᶠ[𝓝 a]
      fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x r := fun r hr => by
    have hD := mem_homothetyFlowDomain_of_mem_Icc g f hr ha
    filter_upwards [(homothetyFlowDomainSmooth M g f r hr.1).1.mem_nhds hD] with x hx
    exact homothetyFlowMap_eq_maximalIntegralCurve g f hr.1 hx
  have hnb : ∀ r ∈ Icc 0 τ, ∀ᶠ x in 𝓝 a,
      r ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f) x := fun r hr =>
    (hFopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds (haJ r hr)
  have hlaw : (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x s) =ᶠ[𝓝 a]
      (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x (s - t)) ∘
        (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x t) := by
    filter_upwards [hnb t ht, hnb s hs] with x hxt hxs
    have h := TauCeti.maximalIntegralCurve_add hv hxt
      (show t + (s - t) ∈ _ by rwa [add_sub_cancel])
    rwa [add_sub_cancel] at h
  have hy : homothetyFlowMap g f t a =
      maximalIntegralCurve (coneRadialHomothetyField g f) a t := (hEq t ht).eq_of_nhds
  have hpt : homothetyFlowMap g f s a = maximalIntegralCurve (coneRadialHomothetyField g f)
      (homothetyFlowMap g f t a) (s - t) := by
    rw [(hEq s hs).eq_of_nhds, hlaw.eq_of_nhds, hy]
    rfl
  have hJy : s - t ∈ maximalIntegralCurveInterval (coneRadialHomothetyField g f)
      (homothetyFlowMap g f t a) := by
    rw [hy, TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hv (haJ t ht),
      add_sub_cancel]
    exact haJ s hs
  have hdt : MDifferentiableAt (𝓡 n) (𝓡 n)
      (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x t) a :=
    mdifferentiableAt_homothetyMaxFlow g f (haJ t ht)
  have hd : ∀ u : TangentSpace (𝓡 n) a,
      mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f s) a u =
        mfderiv (𝓡 n) (𝓡 n)
          (fun x => maximalIntegralCurve (coneRadialHomothetyField g f) x (s - t))
          (homothetyFlowMap g f t a) (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a u) := by
    intro u
    have hcongr : ∀ {F₁ F₂ : M → M}, F₁ =ᶠ[𝓝 a] F₂ → ∀ u' : TangentSpace (𝓡 n) a,
        @Eq (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) F₁ a u')
          (mfderiv (𝓡 n) (𝓡 n) F₂ a u') := by
      intro F₁ F₂ hF u'
      rw [hF.mfderiv_eq]
      rfl
    rw [hcongr (hEq s hs) u, hcongr hlaw u,
      mfderiv_comp_apply_of_eq (x := a) (mdifferentiableAt_homothetyMaxFlow g f hJy) hdt
        hy.symm u,
      hcongr (hEq t ht) u]
  rw [hd v, hd w, hpt]

end Shift

/-! ## Glue -/

/-- **(Cf-2) from its child.** By (Jc-S) the function of (Cf-2) equals `σ ↦ k(σ - t)` on
`[0, τ]`, with `k` the function of (Jc-L) at `y = Φ_t a`, `v' = dΦ_t v`, `w' = dΦ_t w`; (Jc-L)
and `∇²f = g/2` give `k'(0) = -2 g(v', w')`. -/
theorem homothetyFlowJacobiInner_of_children (hlie : HomothetyMaxFlowLieDerivStatement) :
    HomothetyFlowJacobiInnerStatement := by
  intro n M _ _ _ _ g f hhess τ hτ a ha v w t ht
  have hk := hlie M g f (homothetyFlowMap g f t a)
    (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a v)
    (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a w)
  rw [hhess, hhess, g.symm _ (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a w),
    show ∀ r : ℝ, -2 * (1 / 2 * r + 1 / 2 * r) = -2 * r from fun r => by ring] at hk
  have hk0 := hk
  rw [← sub_self t] at hk0
  refine (hk0.comp_sub_const t t).hasDerivWithinAt.congr
    (fun s hs => homothetyFlowJacobiInner_shift g f ha v w ht hs) ?_
  exact homothetyFlowJacobiInner_shift g f ha v w ht ht

end RicciFlow.Bamler.Structure
