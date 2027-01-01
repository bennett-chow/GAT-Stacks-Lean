/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusBackwardExistenceProof
import RicciFlow.Bamler.Structure.ChartGradientFlowProof

/-! # (FL-b) uniform backward existence of chart gradient flow lines, over three generic children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the ODE step of TeX l.5723 (Theorem 15.69,
"Next, suppose that `Δ ≥ 3`"). This file proves `ChartGradientFlowUniformStatement`
(`Thm1569SlabRadiusBackwardExistenceProof.lean`) as `chartGradientFlowUniform_of_children` over
three generic children, none of which mentions Bamler data:

* (FL-b1) `TimeDepUniformLocalFlowStatement`: a time-dependent field that is `C¹` near every point
  of a slab `(a, b) × M` has a uniform local existence time `r` for initial data in
  `[a', b'] × K`, `K` compact, `a < a' ≤ b' < b`;
* (FL-b2) `TimeDepBackwardChainStatement`: backward continuation, by gluing uniform local
  solutions, as long as every partial backward solution through `(σ, p)` stays in `K`;
* (FL-b3) `RiemannianSpeedConfinementStatement`: a `C¹` curve ending at `p` whose speed is at most
  `V` while it is in `B_h(p, ρ)` stays in the closed ball `B̄_h(p, ρ/2)` over a time `≤ ρ/(2V)`.

The glue takes `δ = min (δ₀/2) (ρ/(2V))`, `K = closure B_{g_σ}(p, ρ)` and the field
`X s = -∇_{g_s} F(s, ·)` (jointly `C¹` on the slab by `negGradient_contMDiffAt`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (FL-b1): uniform local existence over a compact set** (generic time-dependent ODE on
a manifold). If `(s, x) ↦ X s x` is `C¹` near every point of `(a, b) × M`, then for
`a < a'`, `b' < b` and compact `K` there is `r > 0` such that every `(e, x) ∈ [a', b'] × K` has an
integral curve `W` of `X` with `W e = x` on `(e - r, e + r)`.

*Why true.* Picard–Lindelöf in a chart around each `(e₀, x₀)` with uniform bounds on a closed
coordinate ball gives one existence time for all initial data in a neighbourhood of `(e₀, x₀)`;
finitely many such neighbourhoods cover the compact `[a', b'] × K` (compare the closed-manifold
`exists_uniformRadius_local_flow_cover_of_compact_Icc`). Estimated 100–150 lines. -/
def TimeDepUniformLocalFlowStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (a b : ℝ),
    (∀ s ∈ Ioo a b, ∀ x : M, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (s, x)) →
    ∀ a' b' : ℝ, a < a' → b' < b → ∀ K : Set M, IsCompact K →
    ∃ r : ℝ, 0 < r ∧ ∀ e ∈ Icc a' b', ∀ x ∈ K, ∃ W : ℝ → M, W e = x ∧
      ∀ t ∈ Ioo (e - r) (e + r), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t)))

/-- **Child (FL-b2): backward continuation under confinement** (generic; no regularity of `X`).
Suppose every `(e, x) ∈ [τ, σ] × K` has an integral curve of `X` through it on `(e - r, e + r)`,
`p ∈ K`, and every integral curve on `(τ', σ + ε)`, `τ ≤ τ' < σ`, through `(σ, p)` stays in `K`
on `(τ', σ]`. Then there is an integral curve through `(σ, p)` on `(τ, σ + ε)` for some `ε > 0`.

*Why true.* Start with the local curve at `(σ, p)` on `(σ - r, σ + r)`. If the current curve lives
on `(s, σ + r)` with `τ < s`, put `e = s + r/2 < σ`; confinement gives `γ e ∈ K`; the local curve
`W` at `(e, γ e)` is glued (`W` on `(-∞, e]`, `γ` on `(e, ∞)`; the one-sided derivatives at `e`
agree) to a curve on `(s - r/2, σ + r)`. Finitely many steps reach `τ`; `γ σ = p` is untouched
since every junction is `< σ`. No uniqueness is used. Estimated 80–120 lines (compare the forward
`existsForwardIntegralCurveUpTo_chain`). -/
def TimeDepBackwardChainStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (τ σ r : ℝ),
    τ < σ → 0 < r → ∀ (p : M) (K : Set M), p ∈ K →
    (∀ e ∈ Icc τ σ, ∀ x ∈ K, ∃ W : ℝ → M, W e = x ∧
      ∀ t ∈ Ioo (e - r) (e + r), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t)))) →
    (∀ τ' ∈ Ico τ σ, ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ → M, γ σ = p →
      (∀ s ∈ Ioo τ' (σ + ε), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))) → ∀ s ∈ Ioc τ' σ, γ s ∈ K) →
    ∃ ε > 0, ∃ γ : ℝ → M, γ σ = p ∧ ∀ s ∈ Ioo τ (σ + ε), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))

/-- **Child (FL-b3): speed confinement in a Riemannian ball** (generic). Let `γ` be differentiable
on `[τ, σ]` with velocity `X u (γ u)` continuous in the tangent bundle, `γ σ = p`, and
`|γ'(u)|_h ≤ V` whenever `γ u ∈ B_h(p, ρ)`. If `0 ≤ V` and `V (σ - τ) ≤ ρ/2`, then
`γ [τ, σ] ⊆ B̄_h(p, ρ/2)`.

*Why true.* Let `S = {u ∈ [τ, σ] : γ [u, σ] ⊆ B_h(p, ρ)}`, an interval containing `σ`. For
`u ∈ S`, `d_h(p, γ u) ≤ L_h(γ|[u, σ]) ≤ V (σ - u) ≤ ρ/2` (`riemannianEDist_le_pathELength`; the
speed is continuous, so the bound also holds at `inf S`). Hence `γ (inf S) ∈ B̄(p, ρ/2) ⊆ B(p, ρ)`,
and openness of the Riemannian ball forces `inf S = τ`. Estimated 80–120 lines. -/
def RiemannianSpeedConfinementStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (h : SmoothRiemannianMetric (𝓡 d) M)
    (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (p : M) (ρ V τ σ : ℝ), 0 < ρ → 0 ≤ V → τ ≤ σ →
    V * (σ - τ) ≤ ρ / 2 → ∀ γ : ℝ → M, γ σ = p →
    ContinuousOn (fun u => (⟨γ u, X u (γ u)⟩ : TangentBundle (𝓡 d) M)) (Icc τ σ) →
    (∀ u ∈ Icc τ σ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) →
    (∀ u ∈ Icc τ σ, γ u ∈ riemannianBallOf h p ρ →
      h.inner (γ u) (X u (γ u)) (X u (γ u)) ≤ V ^ 2) →
    ∀ u ∈ Icc τ σ, γ u ∈ riemannianClosedBallOf h p (ρ / 2)

/-- **(FL-b) over (FL-b1), (FL-b2), (FL-b3)**: uniform Picard–Lindelöf for a time-dependent
gradient flow, with `δ = min (δ₀/2) (ρ/(2V))`. -/
theorem chartGradientFlowUniform_of_children
    (h1 : TimeDepUniformLocalFlowStatement.{u}) (h2 : TimeDepBackwardChainStatement.{u})
    (h3 : RiemannianSpeedConfinementStatement.{u}) :
    ChartGradientFlowUniformStatement.{u} := by
  intro ρ δ₀ V hρ hδ₀ hV
  have hδ : 0 < min (δ₀ / 2) (ρ / (2 * V)) := lt_min (by positivity) (by positivity)
  have hδ₀' : min (δ₀ / 2) (ρ / (2 * V)) ≤ δ₀ / 2 := min_le_left _ _
  have hδV : V * min (δ₀ / 2) (ρ / (2 * V)) ≤ ρ / 2 := by
    calc V * min (δ₀ / 2) (ρ / (2 * V)) ≤ V * (ρ / (2 * V)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hV.le
      _ = ρ / 2 := by field_simp
  refine ⟨min (δ₀ / 2) (ρ / (2 * V)), hδ, by linarith, ?_⟩
  intro d M _ _ _ _ g σ ε₀ hε₀ hg F hF p hK hspeed
  set δ := min (δ₀ / 2) (ρ / (2 * V)) with hδdef
  have hsm : ∀ s ∈ Ioo (σ - δ₀) (σ + ε₀), ∀ x : M, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, -gradientFun (g z.1) (F z.1) z.2⟩ : TangentBundle (𝓡 d) M))
      (s, x) :=
    fun s hs x => negGradient_contMDiffAt hg hF hs x
  have hpK : p ∈ closure (riemannianBallOf (g σ) p ρ) := by
    refine subset_closure ?_
    change riemannianEDistOf (g σ) p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  obtain ⟨r, hr, hW⟩ := h1 d M (fun s x => -gradientFun (g s) (F s) x) (σ - δ₀) (σ + ε₀) hsm
    (σ - δ) σ (by linarith) (by linarith) _ hK
  refine h2 d M (fun s x => -gradientFun (g s) (F s) x) (σ - δ) σ r (by linarith) hr p _ hpK
    hW ?_
  intro τ' hτ' ε _ γ hγσ hγ s hs
  have hIcc : Icc s σ ⊆ Ioo τ' (σ + ε) := fun u hu =>
    ⟨lt_of_lt_of_le hs.1 hu.1, by linarith [hu.2]⟩
  have hIcc' : Icc s σ ⊆ Ioo (σ - δ₀) (σ + ε₀) := fun u hu =>
    ⟨by linarith [hs.1, hu.1, hτ'.1], by linarith [hu.2]⟩
  have hVs : V * (σ - s) ≤ ρ / 2 := by
    have : σ - s ≤ δ := by linarith [hs.1, hτ'.1]
    nlinarith
  have hcl := h3 d M (g σ) (fun s x => -gradientFun (g s) (F s) x) p ρ V s σ hρ hV.le hs.2 hVs
    γ hγσ
    (fun u hu => (ContinuousAt.comp (f := fun v : ℝ => (v, γ v))
      (hsm u (hIcc' hu) (γ u)).continuousAt
      (continuousAt_id.prodMk (hγ u (hIcc hu)).continuousAt)).continuousWithinAt)
    (fun u hu => hγ u (hIcc hu))
    (fun u hu hball => by
      simp only [map_neg, neg_apply, neg_neg]
      exact hspeed u ⟨(hIcc' hu).1, hu.2⟩ (γ u) hball)
    s ⟨le_rfl, hs.2⟩
  refine subset_closure ?_
  exact lt_of_le_of_lt hcl ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith))

end RicciFlow.Bamler.Structure
