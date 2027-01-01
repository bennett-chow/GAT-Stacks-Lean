/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamSmoothLocal

/-! # The squared coordinate distance from a smooth inverse exponential map

`CoordDistSqSmoothStatement` (the child of G1) is reduced here to one Riemannian child,
`CoordDistSqExpInvStatement`: near `q₀ = (s₀, x₀)` there is a jointly `C^∞` map
`V (s, y, p)` (the inverse exponential map `exp_{s,p}⁻¹ y` of the slice metric `G (s, ·)`) with
`d_s(y, p)² = G (s, p) (V (s, y, p)) (V (s, y, p))`, `V (s, p, p) = 0` and
`∂_y V (s, ·, p) (p) = id`. The rest is Euclidean calculus:
`d²` is a composition of smooth maps, and the Hessian of `y ↦ B (W y) (W y)` at a zero `p` of
`W` with `W' p = id` is `2 B` for a symmetric `B`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-- **Child: a smooth inverse exponential map representing the squared slice distance.** For a
`C^∞` family `G` of coordinate metrics on an open `Ω ⊆ P × E` and `q₀ ∈ Ω` there are `r > 0`
and `V : P × E × E → E`, `C^∞` on `B(s₀, r) × B(x₀, r) × B(x₀, r)`, with
`d_s(y, p)² = G (s, p) (V (s, y, p)) (V (s, y, p))`, `V (s, p, p) = 0` and
`∂_y V (s, ·, p) (p) = id` there.

True: `V (s, y, p) = exp_{s,p}⁻¹ y` for the exponential map of `G (s, ·)`. For small `r` the
slice distance is local (paths leaving a fixed small ball are long), short geodesics minimise,
so `d_s(y, p) = |exp_{s,p}⁻¹ y|_{G(s,p)}`; the exponential map depends smoothly on `(s, p, w)`
(geodesic ODE with parameters), and `d exp_{s,p}` at `0` is `id`, so the inverse function
theorem gives `V`, `C^∞` near the diagonal uniformly in `s`, with `∂_y V = (d exp_{s,p})⁻¹ = id`
at `y = p`. -/
def CoordDistSqExpInvStatement : Prop :=
  ∀ (E P : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ω : Set (P × E)), IsOpen Ω → ∀ G : P × E → E →L[ℝ] E →L[ℝ] ℝ, IsCoordMetricOn Ω G →
    ∀ q₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ⊆ Ω ∧
      ∃ V : P × E × E → E,
        ContDiffOn ℝ ∞ V (Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ×ˢ Metric.ball q₀.2 r) ∧
        (∀ s ∈ Metric.ball q₀.1 r, ∀ y ∈ Metric.ball q₀.2 r, ∀ p ∈ Metric.ball q₀.2 r,
          coordDistSq Ω G s y p = G (s, p) (V (s, y, p)) (V (s, y, p))) ∧
        ∀ s ∈ Metric.ball q₀.1 r, ∀ p ∈ Metric.ball q₀.2 r,
          V (s, p, p) = 0 ∧ fderiv ℝ (fun y => V (s, y, p)) p = ContinuousLinearMap.id ℝ E

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the quadratic form `y ↦ B (W y) (W y)` of a symmetric `B`. -/
theorem hasFDerivAt_quadForm (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    {W : E → E} {y : E} (hW : DifferentiableAt ℝ W y) :
    HasFDerivAt (fun y => B (W y) (W y)) ((2 : ℝ) • (B (W y)).comp (fderiv ℝ W y)) y := by
  have hc : HasFDerivAt (fun y => B (W y)) (B.comp (fderiv ℝ W y)) y :=
    B.hasFDerivAt.comp y hW.hasFDerivAt
  have h := hc.clm_apply hW.hasFDerivAt
  convert h using 1
  ext h
  simp only [_root_.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    _root_.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hB (fderiv ℝ W y h) (W y)]
  ring

/-- The Hessian of `y ↦ B (W y) (W y)` at a zero `p` of `W` with `W' p = id` is `2 B`. -/
theorem hessian_quadForm (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    {W : E → E} {p : E} (hW : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ W y)
    (hW2 : DifferentiableAt ℝ (fderiv ℝ W) p) (hp : W p = 0)
    (hd : fderiv ℝ W p = ContinuousLinearMap.id ℝ E) :
    fderiv ℝ (fderiv ℝ fun y => B (W y) (W y)) p = (2 : ℝ) • B := by
  have hev : fderiv ℝ (fun y => B (W y) (W y)) =ᶠ[𝓝 p]
      fun y => (2 : ℝ) • (B (W y)).comp (fderiv ℝ W y) := by
    filter_upwards [hW] with y hy using (hasFDerivAt_quadForm B hB hy).fderiv
  rw [hev.fderiv_eq]
  have hc : HasFDerivAt (fun y => B (W y)) (B.comp (fderiv ℝ W p)) p :=
    B.hasFDerivAt.comp p hW.self_of_nhds.hasFDerivAt
  have h : HasFDerivAt (fun y => (2 : ℝ) • (B (W y)).comp (fderiv ℝ W y)) _ p :=
    (hc.clm_comp hW2.hasFDerivAt).const_smul (2 : ℝ)
  rw [h.fderiv]
  ext v w
  simp [hp, hd]

end Hessian

/-- **`CoordDistSqSmoothStatement` from the inverse exponential child.** -/
theorem coordDistSqSmooth_of_expInv (hV : CoordDistSqExpInvStatement) :
    CoordDistSqSmoothStatement := by
  intro E P _ _ _ _ _ _ Ω hΩ G hG q₀ hq₀
  obtain ⟨r, hr, hsub, V, hVs, hVd, hV0⟩ := hV E P Ω hΩ G hG q₀ hq₀
  set T := Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r ×ˢ Metric.ball q₀.2 r with hT
  have hTo : IsOpen T := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  refine ⟨r, hr, hsub, ?_, ?_⟩
  · have hGc : ContDiffOn ℝ ∞ (fun z : P × E × E => G (z.1, z.2.2)) T := by
      refine hG.1.comp (by fun_prop) ?_
      rintro z ⟨hs, -, hp⟩
      exact hsub ⟨hs, hp⟩
    refine ((hGc.clm_apply hVs).clm_apply hVs).congr ?_
    rintro z ⟨hs, hy, hp⟩
    exact hVd z.1 hs z.2.1 hy z.2.2 hp
  · intro s hs p hp
    have hmem : ∀ y ∈ Metric.ball q₀.2 r, (s, y, p) ∈ T := fun y hy => ⟨hs, hy, hp⟩
    let W : E → E := fun y => V (s, y, p)
    have hWc : ∀ y ∈ Metric.ball q₀.2 r, ContDiffAt ℝ ∞ W y := fun y hy =>
      (hVs.contDiffAt (hTo.mem_nhds (hmem y hy))).comp y (by fun_prop)
    have hball : Metric.ball q₀.2 r ∈ 𝓝 p := Metric.isOpen_ball.mem_nhds hp
    have hf : (fun y => coordDistSq Ω G s y p) =ᶠ[𝓝 p] fun y => G (s, p) (W y) (W y) := by
      filter_upwards [hball] with y hy using hVd s hs y hy p hp
    rw [(hf.fderiv).fderiv_eq]
    refine hessian_quadForm (G (s, p)) (hG.2.1 (s, p) (hsub ⟨hs, hp⟩)) ?_ ?_
      (hV0 s hs p hp).1 (hV0 s hs p hp).2
    · filter_upwards [hball] with y hy using (hWc y hy).differentiableAt (by simp)
    · exact ((hWc p hp).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

end RicciFlow.Analysis.Manifold
