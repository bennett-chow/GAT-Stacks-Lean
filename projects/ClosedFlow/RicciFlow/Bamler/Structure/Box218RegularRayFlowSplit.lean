/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RegularConeCosineLawSplit
import RicciFlow.Bamler.Structure.HomothetyFlowCurveUniqueProof

/-! # Box 2.18, child (Cl-2) `Box218RegularRayFlowStatement`, over one named child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, behind l.770 (`∇²(r²/2) = g_X`).
(Cl-2) is frozen in `Box218RegularConeCosineLawSplit.lean`: under `∇²f = g_X / 2`,
`f = c + d(x₀, ·)² / 4` on `ℛ_X`, a dilation family `δ` about `x₀` and the eikonal identity
(Cl-1) `|∇f|² = f - c`, the flow `Φ_τ` of `W = -2∇f` is defined on all of `ℛ_X` for `τ ≥ 0` and
`ι(Φ_τ a) = δ_{e^{-τ}}(ι a)`.

*Split.* The `δ`-ray `r(t) = ι⁻¹ δ_{e^{-t}}(ι a)` (defined for every `t ∈ ℝ`, as `δ_λ`
preserves `range ι` and `ι` is injective) is a global integral curve of `W`:

* (Ry-D, child) `Box218RegularRayDerivStatement`: at `t = 0` a `δ`-ray has velocity `W(r 0)`
  (two-sided `HasMFDerivAt`; first-order identification with the gradient line, see its
  docstring);
* (glue, PROVED here, `box218RegularRayFlow_of_rayDeriv`) the group law
  `δ_{e^{-h}} δ_{e^{-t}} = δ_{e^{-(h + t)}}` moves (Ry-D) to every time `t` (base point `r t`,
  curve `h ↦ r(h + t)`, composed with `s ↦ s - t`), so `r` is an integral curve of `W` on
  `[0, τ]` from `a`; hence `a ∈ D_τ`, and (Hv-1) `homothetyFlowCurveUnique` (J505) identifies
  the chosen flow line with `r` on `[0, τ]`, so `ι(Φ_τ a) = ι(r τ) = δ_{e^{-τ}}(ι a)`.

No Myers–Steenrod and no Rademacher theorem are needed: (Ry-D) differentiates the ray at one
point, where it is pinned to first order by two exact metric identities.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Child -/

/-- **Child (Ry-D): the `δ`-ray is tangent to `W = -2∇f`.** Under the hypotheses of (Cl-2)
(`∇²f = g_X / 2`, `f = c + d(x₀, ·)² / 4` on `ℛ_X`, a dilation family `δ` about `x₀`, and (Cl-1)
`|∇f|² = f - c`): for `b ∈ ℛ_X` and any curve `r : ℝ → ℛ_X` with `ι(r h) = δ_{e^{-h}}(ι b)` for
all `h`, `r` is differentiable at `h = 0` (two-sided) with velocity `W(r 0)` (`r 0 = b`).

*TeX.* Let `ρ = d(x₀, ι ·)`, `u_h = φ(r h) - φ(b)` in a chart `φ` at `b`. Then
`d(ι r_h, ι b) = |e^{-h} - 1| ρ(b)` (ray identity with `δ_1 = id`) and
`ρ(r_h) = e^{-h} ρ(b)` (homothety and `δ_λ x₀ = x₀`).
*Why true.* If `ρ(b) = 0` then `ι b = x₀`, `r ≡ b`, and
`|∇f(b)|² = f(b) - c = 0` gives `W(b) = 0`. If `ρ(b) > 0`: `r h → b` in `ℛ_X` (`ι` is an open
embedding); clause 3 (`edist_eq`) gives `d = d_g` on `ℛ_X`, and in a chart
`d_g(b, z) = |φ z - φ b|_{g_b} + o(|φ z - φ b|)` (upper bound: chart segment; lower bound: a
curve either stays in a small chart ball, where `g ≥ (1 - ε) g_b`, or leaves it and is long).
So `|u_h / h|_{g_b} → ρ(b)`. Near `b`,
`ρ = 2√(f - c)` is smooth with `|∇ρ| = 1` by (Cl-1), and `ρ(r_h) - ρ(b) = -h ρ(b) + O(h²)` gives
`dρ_b(u_h / h) → -ρ(b)`. As `W = -2∇f = -ρ∇ρ`,
`|u_h / h - W(b)|²_{g_b} = |u_h / h|² + 2ρ(b) dρ_b(u_h / h) + ρ(b)² → ρ² - 2ρ² + ρ² = 0`
(equality case of Cauchy–Schwarz), i.e. `u_h / h → W(b)` for `h → 0` from both sides.
*Model.* `ℝⁿ`, `f = |x|²/4`, `δ_λ x = λ x`: `r h = e^{-h} b`, `r'(0) = -b = W(b)`.
*Size.* 250–400 lines; split next into (Ry-D1) the generic first-order chart comparison
`d_g(b, z) = |φ z - φ b|_{g_b} + o(|φ z - φ b|)` (riemannianEDistOf, 150–250, check the DG
library first), (Ry-D2) continuity of `r` at `0` and `ρ(b) = 0` case (40–80), (Ry-D3) the
Cauchy–Schwarz limit (100–150). -/
def Box218RegularRayDerivStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    IsConeDilationFamily reg.ι x₀ δ →
    (∀ a : reg.R, reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) = f a - c) →
    ∀ (b : reg.R) (r : ℝ → reg.R), (∀ h : ℝ, reg.ι (r h) = δ (Real.exp (-h)) (reg.ι b)) →
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) r 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (coneRadialHomothetyField reg.g f (r 0)))

/-! ## Glue -/

/-- **(Cl-2) `Box218RegularRayFlowStatement`** over (Ry-D): the `δ`-ray is a global integral
curve of `W`, and (Hv-1) `homothetyFlowCurveUnique` identifies it with the chosen flow line. -/
theorem box218RegularRayFlow_of_rayDeriv (hD : Box218RegularRayDerivStatement) :
    Box218RegularRayFlowStatement := by
  intro n _ X _ reg f x₀ c δ hhess hf hδ heik a τ hτ
  have hinj : Function.Injective reg.ι := reg.singular.isOpenEmbedding.injective
  choose r hr using fun t : ℝ => hδ.2.2.2.2.1 (Real.exp (-t)) (Real.exp_pos _) a
  have hr0 : r 0 = a := hinj (by rw [hr, neg_zero, Real.exp_zero, hδ.2.2.1])
  have hderiv : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) r t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (coneRadialHomothetyField reg.g f (r t))) := by
    intro t
    have hshift : ∀ h : ℝ, reg.ι (r (h + t)) = δ (Real.exp (-h)) (reg.ι (r t)) := by
      intro h
      rw [hr, hr, hδ.2.2.2.1 _ _ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add]
      congr 2
      ring
    have h0 := hD X reg f x₀ c δ hhess hf hδ heik (r t) (fun h => r (h + t)) hshift
    have hgen : ∀ y : ℝ, y = 0 → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun h => r (h + t)) y
        ((1 : ℝ →L[ℝ] ℝ).smulRight (coneRadialHomothetyField reg.g f (r (y + t)))) := by
      rintro y rfl
      exact h0
    have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id t).sub_const t)
    have hcomp := HasMFDerivAt.comp (f := fun s : ℝ => s - t) t (hgen (t - t) (sub_self t)) hsub
    have hfun : (fun h => r (h + t)) ∘ (fun s : ℝ => s - t) = r := by
      funext s
      simp only [Function.comp_apply, sub_add_cancel]
    rw [hfun] at hcomp
    have hfin : ∀ p : reg.R, p = r t → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) r t
        (((1 : ℝ →L[ℝ] ℝ).smulRight (coneRadialHomothetyField reg.g f p)).comp
          (ContinuousLinearMap.id ℝ ℝ)) →
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) r t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (coneRadialHomothetyField reg.g f (r t))) := by
      rintro p rfl h
      exact h.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
    exact hfin _ (by rw [sub_add_cancel]) hcomp
  have hcurve : IsMIntegralCurveOn (I := 𝓡 n) r (coneRadialHomothetyField reg.g f)
      (Icc 0 τ) := fun t _ => (hderiv t).hasMFDerivWithinAt
  have hex : ∃ γ : ℝ → reg.R, γ 0 = a ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 τ) :=
    ⟨r, hr0, hcurve⟩
  refine ⟨hex, ?_⟩
  have hspec := hex.choose_spec
  have heq := homothetyFlowCurveUnique reg.R reg.g f τ hex.choose r hspec.2 hcurve 0
    ⟨le_rfl, hτ⟩ (hspec.1.trans hr0.symm) ⟨hτ, le_rfl⟩
  have hmap : homothetyFlowMap reg.g f τ a = hex.choose τ := by
    unfold homothetyFlowMap
    rw [dite_eq_left hex]
  rw [hmap, heq, hr]

/-- **(Co-3a) `Box218RegularConeCosineLawStatement`** over (Cl-1), (Ry-D), (Cl-3a), (Cl-3b). -/
theorem box218RegularConeCosineLaw_of_rayDeriv (heik : Box218RegularPotentialEikonalStatement)
    (hD : Box218RegularRayDerivStatement) (hlow : Box218RegularConeLowerStatement)
    (hup : Box218RegularConeUpperStatement) : Box218RegularConeCosineLawStatement :=
  box218RegularConeCosineLaw_of_children heik (box218RegularRayFlow_of_rayDeriv hD) hlow hup

end RicciFlow.Bamler.Structure
