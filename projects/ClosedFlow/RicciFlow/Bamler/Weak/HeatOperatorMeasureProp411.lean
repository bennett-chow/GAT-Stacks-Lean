/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.HeatOperatorMeasureUnique
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

/-! # Bamler III, Proposition 4.11: the weak heat operator

Source: Bamler, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.11 (`Prop_weak_square`).

Let `(M, (g_t)_{t ∈ J})` be a Ricci flow on a compact manifold and `u ∈ C⁰(M × J)` weakly twice
differentiable. Then
(a) `∇u` exists almost everywhere on `M × J`, and for every time `t` and vector field `X`,
    `∫_M X · ∇u dg_t = -∫_M (div X) u dg_t` (`eq_weak_nabla_duality`);
(b) there is a unique signed measure `μ_{□u}` of locally finite total variation with the first
    equality of `eq_weak_square_duality` for all `φ ∈ C²_c(M × [t₁, t₂])`;
(c) the second equality: the same quantity is `∫_{t₁}^{t₂} ∫_M (∂ₜu φ + ∇u · ∇φ) dg_t dt`;
(d) `dμ_{□u} = (□u) dg_t dt` wherever `u` is `C²`.

`weakSquare` assembles (a)-(d). Uniqueness in (b) is proved in `HeatOperatorMeasureUnique`; the
other parts are the statement-only children below, and `weakSquare_of_children` assembles
the proposition over them.

Scope (see `HeatOperatorMeasure`): `J` is open, because Definition 4.6 is drafted only for
boundaryless models; vector fields in (a) are smooth, the domain of `divergenceG`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Function
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pointwise heat operator `□u = ∂ₜu - Δ_{g_t} u` at `z = (t, x)`. -/
def spacetimeHeatOperator (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (z : ℝ × M) : ℝ :=
  deriv (fun s => u s z.2) z.1 - laplacian (LeviCivita (g z.1)) (g z.1) (u z.1) z.2

/-- **Proposition 4.11 (a), spacetime part**: the spatial differential of `u` exists at almost
every point of each slab, for the measure `dg_t dt`. -/
def AeMDifferentiableAtSlabStatement : Prop :=
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (_ : RicciFlow.Geometry.IsRicciFlowOn g J) (_ : IsOpen J) {u : ℝ → M → ℝ}
    (_ : SpacetimeWeaklyTwiceDifferentiableOn I (J ×ˢ (univ : Set M)) u)
    {a b : ℝ} (_ : a ∈ J) (_ : b ∈ J),
    ∀ᵐ z ∂slabVolume g a b, MDifferentiableAt I 𝓘(ℝ, ℝ) (u z.1) z.2

/-- **Proposition 4.11 (a), `eq_weak_nabla_duality`**: at every time `t ∈ J`, `u t` is
differentiable `dg_t`-almost everywhere and `∫_M du(X) dg_t = -∫_M (div X) u dg_t`. -/
def NablaDualityStatement : Prop :=
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (_ : RicciFlow.Geometry.IsRicciFlowOn g J) (_ : IsOpen J) {u : ℝ → M → ℝ}
    (_ : SpacetimeWeaklyTwiceDifferentiableOn I (J ×ˢ (univ : Set M)) u)
    {t : ℝ} (_ : t ∈ J),
    (∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) (g t),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x) ∧
    ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∫ x, (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (u t) x (X x))
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
        -∫ x, divergenceG (I := I) (g t) X x * u t x
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)

/-- **Proposition 4.11 (b), existence** of the Jordan pair of `μ_{□u}`. -/
def ExistsIsHeatOperatorMeasureStatement : Prop :=
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (_ : RicciFlow.Geometry.IsRicciFlowOn g J) (_ : IsOpen J) {u : ℝ → M → ℝ}
    (_ : SpacetimeWeaklyTwiceDifferentiableOn I (J ×ˢ (univ : Set M)) u),
    ∃ μp μn : Measure (ℝ × M), IsHeatOperatorMeasure g J u μp μn

/-- **Proposition 4.11 (c), the second equality of `eq_weak_square_duality`**. -/
def HeatDualityFunctionalEqIntegralStatement : Prop :=
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (_ : RicciFlow.Geometry.IsRicciFlowOn g J) (_ : IsOpen J) {u : ℝ → M → ℝ}
    (_ : SpacetimeWeaklyTwiceDifferentiableOn I (J ×ˢ (univ : Set M)) u)
    {a b : ℝ} (_ : a ∈ J) (_ : b ∈ J) (_ : a ≤ b) {φ : ℝ → M → ℝ}
    (_ : IsSpacetimeC2 (I := I) φ),
    heatDualityFunctional g u φ a b =
      ∫ z, (deriv (fun s => u s z.2) z.1 * φ z.1 z.2 +
          (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (u z.1) z.2 (gradientFun (g z.1) (φ z.1) z.2)))
        ∂slabVolume g a b

/-- **Proposition 4.11 (d)**: on an open set `W` where `u` is `C²`, `dμ_{□u} = (□u) dg_t dt`,
i.e. `μ₊` and `μ₋` restricted to `W` are `(□u)₊ dg_t dt` and `(□u)₋ dg_t dt`. -/
def RestrictEqWithDensityStatement : Prop :=
  ∀ {g : ℝ → SmoothRiemannianMetric I M}
    {J : Set ℝ} (_ : RicciFlow.Geometry.IsRicciFlowOn g J) (_ : IsOpen J) {u : ℝ → M → ℝ}
    (_ : SpacetimeWeaklyTwiceDifferentiableOn I (J ×ˢ (univ : Set M)) u)
    {μp μn : Measure (ℝ × M)} (_ : IsHeatOperatorMeasure g J u μp μn)
    {W : Set (ℝ × M)} (_ : IsOpen W) (_ : W ⊆ J ×ˢ (univ : Set M))
    (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry u) W)
    {a b : ℝ} (_ : a ∈ J) (_ : b ∈ J),
    μp.restrict (W ∩ slab (M := M) a b) = ((slabVolume g a b).restrict W).withDensity
        (fun z => ENNReal.ofReal (spacetimeHeatOperator g u z)) ∧
      μn.restrict (W ∩ slab (M := M) a b) = ((slabVolume g a b).restrict W).withDensity
        (fun z => ENNReal.ofReal (-spacetimeHeatOperator g u z))

/-- **Bamler III, Proposition 4.11**, assembled from (a)-(d) over the statement-only children. -/
theorem weakSquare_of_children
    (h1 : AeMDifferentiableAtSlabStatement (I := I) (M := M))
    (h2 : NablaDualityStatement (I := I) (M := M))
    (h3 : ExistsIsHeatOperatorMeasureStatement (I := I) (M := M))
    (h4 : HeatDualityFunctionalEqIntegralStatement (I := I) (M := M))
    (h5 : RestrictEqWithDensityStatement (I := I) (M := M))
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) (hJ : IsOpen J) {u : ℝ → M → ℝ}
    (hu : SpacetimeWeaklyTwiceDifferentiableOn I (J ×ˢ (univ : Set M)) u) :
    (∀ a ∈ J, ∀ b ∈ J, ∀ᵐ z ∂slabVolume g a b, MDifferentiableAt I 𝓘(ℝ, ℝ) (u z.1) z.2) ∧
    (∀ t ∈ J, (∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) (g t),
        MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x) ∧
      ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
        (∫ x, (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (u t) x (X x))
            ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
          -∫ x, divergenceG (I := I) (g t) X x * u t x
            ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ∧
    (∃ μp μn : Measure (ℝ × M), IsHeatOperatorMeasure g J u μp μn ∧
      ∀ νp νn : Measure (ℝ × M), IsHeatOperatorMeasure g J u νp νn → νp = μp ∧ νn = μn) ∧
    (∀ a ∈ J, ∀ b ∈ J, a ≤ b → ∀ φ : ℝ → M → ℝ, IsSpacetimeC2 (I := I) φ →
      heatDualityFunctional g u φ a b =
        ∫ z, (deriv (fun s => u s z.2) z.1 * φ z.1 z.2 +
            (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (u z.1) z.2 (gradientFun (g z.1) (φ z.1) z.2)))
          ∂slabVolume g a b) ∧
    (∀ μp μn : Measure (ℝ × M), IsHeatOperatorMeasure g J u μp μn →
      ∀ W : Set (ℝ × M), IsOpen W → W ⊆ J ×ˢ (univ : Set M) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry u) W →
        ∀ a ∈ J, ∀ b ∈ J,
          μp.restrict (W ∩ slab (M := M) a b) = ((slabVolume g a b).restrict W).withDensity
              (fun z => ENNReal.ofReal (spacetimeHeatOperator g u z)) ∧
            μn.restrict (W ∩ slab (M := M) a b) = ((slabVolume g a b).restrict W).withDensity
              (fun z => ENNReal.ofReal (-spacetimeHeatOperator g u z))) := by
  obtain ⟨μp, μn, hμ⟩ := h3 hg hJ hu
  exact ⟨fun a ha b hb => h1 hg hJ hu ha hb,
    fun t ht => h2 hg hJ hu ht,
    ⟨μp, μn, hμ, fun νp νn hν => hν.unique hJ hμ⟩,
    fun a ha b hb hab φ hφ => h4 hg hJ hu ha hb hab hφ,
    fun νp νn hν W hW hWJ huW a ha b hb =>
      h5 hg hJ hu hν hW hWJ huW ha hb⟩

end RicciFlow.Bamler.Weak
