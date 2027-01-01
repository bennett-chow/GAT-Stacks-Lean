/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowVolumeSplit

/-! # Box 2.18, (Hv-2): conformality of the homothety flow, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770
(`∇²f = g/2`, l.767). The target is (Hv-2) `HomothetyFlowConformalStatement`
(`HomothetyFlowVolumeSplit.lean`), shared with (HD-2) `ConeRadialFlowLocalHalfStatement`
(`ConeRadialHalfDilationSplit.lean`). Write `W = -2∇f`, `D_τ` (`homothetyFlowDomain`) and `Φ_τ`
(`homothetyFlowMap`).

* (Cf-1, child, generic ODE) `HomothetyFlowDomainSmoothStatement`: `D_τ` is open and `Φ_τ` is
  differentiable at every point of `D_τ`.
* (Cf-2, child, generic Riemannian) `HomothetyFlowJacobiInnerStatement`: for `a ∈ D_τ` and
  `v, w ∈ T_a M`, `h(t) = g(dΦ_t v, dΦ_t w)` has `h' = -2h` within `[0, τ]`.
* (Cf-3, PROVED here: `eq_exp_mul_of_hasDerivWithinAt_neg_two`) the scalar linear ODE
  `h' = -2h` on `[0, τ]` gives `h τ = e^{-2τ} h 0`.
* (Glue, PROVED here: `homothetyFlowConformal_of_children`) `Φ_0 = id`
  (`homothetyFlowMap_zero`), so `h 0 = g(v, w)`, and (Cf-3) gives `h τ = e^{-2τ} g(v, w)`.
* (HD-2 corollary, PROVED here: `coneRadialFlowLocalHalf_of_children`) (HD-2) over (Hv-1),
  (Hv-2) and the metric child (HD-2L) `RiemannianConformalLocalLipschitzStatement`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (Cf-1): the flow domain is open and the time-`τ` map is differentiable.** On a
Hausdorff Riemannian `n`-manifold with a smooth `f` and `τ ≥ 0`, the set `D_τ` of starting points
whose integral curve of `W = -2∇f` exists on `[0, τ]` is open, and `Φ_τ` is differentiable at
every `a ∈ D_τ`. The Hessian is not used.
*Why true:* `W` is a smooth vector field (`g`, `f` smooth). An integral curve on the compact
`[0, τ]` extends to an open interval around it (local existence at the endpoints, gluing by
uniqueness, `T2Space`). Cover `γ_a([0, τ])` by finitely many local smooth flows
(`TauCeti.Manifold.exists_contMDiffAt_localFlow`; compare `contMDiffAt_maximalIntegralCurve`)
and compose them along a subdivision `0 = t₀ < … < t_k = τ`: this gives a neighbourhood `V ∋ a`
and a smooth `Ψ : V → M` with an integral curve on `[0, τ]` from every `b ∈ V` ending at `Ψ b`.
So `V ⊆ D_τ` and, by uniqueness (Hv-1), `Φ_τ = Ψ` on `V`, hence `Φ_τ` is differentiable at `a`.
*Size:* 150–250 lines (chart transfer of the local flow, the finite composition, uniqueness). -/
def HomothetyFlowDomainSmoothStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (τ : ℝ), 0 ≤ τ →
      IsOpen (homothetyFlowDomain g f τ) ∧
      ∀ a ∈ homothetyFlowDomain g f τ,
        MDifferentiableAt (𝓡 n) (𝓡 n) (homothetyFlowMap g f τ) a

/-- **Child (Cf-2): the Jacobi-field inner product decays at rate `2`.** On a Hausdorff
Riemannian `n`-manifold with `∇²f = g/2`, for `τ ≥ 0`, `a ∈ D_τ` and `v, w ∈ T_a M`, the function
`h(t) = g(dΦ_t v, dΦ_t w)` (at `Φ_t a`) has derivative `-2 h(t)` within `[0, τ]` at every
`t ∈ [0, τ]`.
*Source:* behind l.770 (`∇²f = g/2`, l.767).
*Why true:* for `t ∈ [0, τ]`, `a ∈ D_t` and `Φ_t a = γ_a(t)` (Hv-1); by (Cf-1) and its proof the
flow `(t, x) ↦ Φ_t x` is jointly smooth near `[0, τ] × {a}`, so `J_v(t) = dΦ_t v` is a smooth
field along `γ_a`. Symmetry of the Levi-Civita connection gives `∇_t J_v = ∇_{J_v} W`, and
`g(∇_X W, Y) = -2∇²f(X, Y) = -g(X, Y)`, so
`h' = g(∇_t J_v, J_w) + g(J_v, ∇_t J_w) = -2 g(J_v, J_w)`. Equivalently `𝓛_W g = -2g`.
At `τ = 0` the set `[0, 0]` is a point and the claim is trivial.
*Model:* on a metric cone `f = r²/4`, `Φ_t` is the dilation by `e^{-t}` and `h(t) = e^{-2t} h 0`.
*Size:* 150–250 lines (smoothness of `t ↦ dΦ_t v` from Cf-1's local flows, the symmetry lemma
`∇_t ∂_x Φ = ∇_x ∂_t Φ` in a chart, the Hessian identity); split next. -/
def HomothetyFlowJacobiInnerStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ (y : M) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w) →
    ∀ τ : ℝ, 0 ≤ τ → ∀ a ∈ homothetyFlowDomain g f τ, ∀ v w : TangentSpace (𝓡 n) a,
      ∀ t ∈ Icc 0 τ, HasDerivWithinAt
        (fun s => g.inner (homothetyFlowMap g f s a)
          (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f s) a v)
          (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f s) a w))
        (-2 * g.inner (homothetyFlowMap g f t a)
          (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a v)
          (mfderiv (𝓡 n) (𝓡 n) (homothetyFlowMap g f t) a w))
        (Icc 0 τ) t

/-! ## (Cf-3): the scalar linear ODE -/

/-- **(Cf-3) The linear ODE `h' = -2h` on `[0, τ]`.** If `h` has derivative `-2 h t` within
`[0, τ]` at every `t ∈ [0, τ]`, then `h τ = e^{-2τ} h 0`: `e^{2t} h(t)` has zero derivative. -/
theorem eq_exp_mul_of_hasDerivWithinAt_neg_two {h : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt h (-2 * h t) (Icc 0 τ) t) :
    h τ = Real.exp (-2 * τ) * h 0 := by
  set k : ℝ → ℝ := fun t => Real.exp (2 * t) * h t with hk
  have hkd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt k 0 (Icc 0 τ) t := by
    intro t ht
    have he : HasDerivWithinAt (fun t => Real.exp (2 * t)) (Real.exp (2 * t) * 2)
        (Icc 0 τ) t :=
      ((hasDerivAt_id t).const_mul 2 |>.congr_deriv (by simp)).exp.hasDerivWithinAt
    convert he.mul (hd t ht) using 1
    ring
  have hconst := constant_of_has_deriv_right_zero (f := k) (a := 0) (b := τ)
    (fun t ht => (hkd t ht).continuousWithinAt)
    (fun t ht => (hkd t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) τ ⟨hτ, le_rfl⟩
  simp only [hk, mul_zero, Real.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Real.exp_add, show -2 * τ + 2 * τ = 0 by ring, Real.exp_zero,
    one_mul]

/-! ## Glue -/

section Glue

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The time-`0` homothety flow map is the identity (the chosen curve starts at `a`). -/
theorem homothetyFlowMap_zero (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) :
    homothetyFlowMap g f 0 = id := by
  funext a
  unfold homothetyFlowMap
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

end Glue

/-- **(Hv-2) from its children.** (Cf-1) gives openness and differentiability; (Cf-2) and (Cf-3)
give `g(dΦ_τ v, dΦ_τ w) = e^{-2τ} g(dΦ_0 v, dΦ_0 w)`, and `Φ_0 = id`. -/
theorem homothetyFlowConformal_of_children (hsm : HomothetyFlowDomainSmoothStatement)
    (hjac : HomothetyFlowJacobiInnerStatement) : HomothetyFlowConformalStatement := by
  intro n M _ _ _ _ g f hhess τ hτ
  obtain ⟨hopen, hdiff⟩ := hsm M g f τ hτ
  refine ⟨hopen, fun a ha => ⟨hdiff a ha, fun v w => ?_⟩⟩
  rw [eq_exp_mul_of_hasDerivWithinAt_neg_two hτ (hjac M g f hhess τ hτ a ha v w)]
  congr 1
  rw [homothetyFlowMap_zero, mfderiv_id]
  rfl

/-! ## (HD-2) as a corollary -/

/-- **Child (HD-2L): a conformal map is locally `λ`-Lipschitz for `d_g`.** On a Hausdorff
Riemannian `n`-manifold, let `U` be open and `Φ : M → M` differentiable at every point of `U`
with `Φ^* g = λ² g` there (`λ > 0`). Every `p ∈ U` has a neighbourhood `V` with
`d_g(Φ x, Φ y) ≤ λ d_g(x, y)` for `x, y ∈ V`.
*Why true:* take `δ > 0` with the `d_g`-ball `B(p, 3δ) ⊆ U` (the `d_g`-topology is the manifold
topology) and `V = B(p, δ)`. For `x, y ∈ V` and small `η`, a `C¹` path `σ` from `x` to `y` of
length `< d_g(x, y) + η < 2δ + η` stays in `B(p, 3δ)`. Near each point of `σ`, in charts where
`g` is `(1 + ε)`-close to Euclidean, the mean value inequality (`|dΦ| = λ`) gives
`d_g(Φ u, Φ u') ≤ λ(1 + ε)³ d_g(u, u')`; a fine subdivision of `σ` (compactness) gives
`d_g(Φ x, Φ y) ≤ λ(1 + ε)³ (d_g(x, y) + η)`; let `ε, η → 0`.
*Compare:* `riemannianEDistOf_map_le_of_inner_le` (`RicciFlow/Geometry/Metric/MapDistance`),
the global `C¹` version with `λ = 1`.
*Size:* 120–200 lines (localization of near-minimal paths, chart comparison, subdivision). -/
def RiemannianConformalLocalLipschitzStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ), 0 < lam →
    ∀ (U : Set M) (Φ : M → M), IsOpen U →
    (∀ a ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        g.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a v) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
          lam ^ 2 * g.inner a v w) →
    ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      riemannianEDistOf (I := 𝓡 n) g (Φ x) (Φ y) ≤
        ENNReal.ofReal lam * riemannianEDistOf (I := 𝓡 n) g x y

/-- **(HD-2) over (Hv-1), (Hv-2) and (HD-2L).** `Φ_{log 2}^* g = e^{-2 log 2} g = (1/2)² g` on
the open `D_{log 2} ∋ γ 0` (Hv-2), so (HD-2L) gives a neighbourhood of `γ 0` on which
`Φ_{log 2}` is `1/2`-Lipschitz, and `γᵢ(log 2) = Φ_{log 2}(γᵢ 0)` (Hv-1). -/
theorem coneRadialFlowLocalHalf_of_children (huniq : HomothetyFlowCurveUniqueStatement)
    (hconf : HomothetyFlowConformalStatement)
    (hlip : RiemannianConformalLocalLipschitzStatement) :
    ConeRadialFlowLocalHalfStatement := by
  intro n M _ _ _ _ g f hhess γ hγ
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨hopen, hD⟩ := hconf M g f hhess (Real.log 2) hlog
  have h4 : Real.exp (-2 * Real.log 2) = (1 / 2 : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; push_cast; ring, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  obtain ⟨V, hV, hVlip⟩ := hlip M g (1 / 2) (by norm_num) _ _ hopen
    (fun a ha => ⟨(hD a ha).1, fun v w => by rw [(hD a ha).2 v w, h4]⟩) (γ 0) ⟨γ, rfl, hγ⟩
  refine ⟨V, hV, fun γ₁ γ₂ h₁ h₂ hγ₁ hγ₂ => ?_⟩
  rw [← homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hlog hγ₁,
    ← homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hlog hγ₂]
  calc _ ≤ ENNReal.ofReal (1 / 2) * riemannianEDistOf (I := 𝓡 n) g (γ₁ 0) (γ₂ 0) :=
        hVlip _ h₁ _ h₂
    _ = _ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv,
          mul_comm]

end RicciFlow.Bamler.Structure
