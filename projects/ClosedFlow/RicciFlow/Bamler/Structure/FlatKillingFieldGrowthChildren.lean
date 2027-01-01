/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingActionGrowthChildren
import RicciFlow.Bamler.Structure.FlatIsometricActionGeneratorChildren

/-! # Children of (β1a-2-i): the growth of a Killing generator on a flat manifold

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138
(the flow-out of the level set, lines 7140–7144). The frozen (β1a-2-i)
`FlatKillingFieldGrowthStatement` (`FlatKillingActionGrowthChildren.lean`) is closed by
`flatKillingFieldGrowth_of_children` over the shared route child (β1a-1a)
`FlatChartDistanceStatement` (flat charts in which `d` is Euclidean) and four new children:

* (β1a-2-i-a) `FlatChartMetricNormStatement`: in a chart where `d` is Euclidean, `g` is the
  Euclidean metric, `|v|_g = |dΨ v|`;
* (β1a-2-i-b) `FlatChartKillingAffineStatement`: in such a chart with convex image, the
  generator of an isometric flow is affine, `dΨ X = S Ψ + b`;
* (β1a-2-i-c) `FlatChartTransitionNormStatement`: two such charts meeting at a point give linear
  parts of equal operator norm (the transition is an affine isometry near the point);
* (β1a-2-i-d) `RiemannianLocalLipschitzChainStatement`: a function locally `κ`-Lipschitz for
  the Riemannian distance, with `κ` locally constant, is `κ(x₀)`-Lipschitz from `x₀` on the
  component of `x₀` (chain along a `C¹` path of almost minimal length).

(β1a-2-i-b) and (β1a-2-i-c) are to be proved over the shared route child (β1a-1b)
`LocalMazurUlamStatement`. The assembly takes `κ(x) = ‖S‖` for the chosen flat chart at `x`.

## Refutation pass

* (a): `Ψ` and `Ψ⁻¹` are smooth; `|t| d(Ψ⁻¹ u, Ψ⁻¹(u + w / t)) = |w|` for large `t`, and the
  left side tends to `|dΨ⁻¹ w|_g` (`tendsto_riemannianEDistOf_ray`).
* (b): for `|t|` small and `u` in a small ball, `Ψ ψ_t Ψ⁻¹` is distance-preserving, hence an
  affine isometry `L_t u + c_t` there; differentiating at `t = 0` makes `dΨ X` locally affine,
  hence affine on the convex image. Rotations of `ℝ²` (`S = J`, `b = 0`) show it is not vacuous.
* (c): `Ψ₂ Ψ₁⁻¹ = O u + c` near `Ψ₁ y`, so `S₂ O = O S₁` and `‖S₂‖ = ‖S₁‖`.
* (d): on `[0, 1]`, a Lebesgue number for the neighbourhoods and the additivity of the length
  give the bound with `κ(x₀)`; the pieces stay in the component of `x₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (β1a-2-i-a): a chart in which `d` is Euclidean is a Riemannian isometry.** If the
Riemannian distance equals the Euclidean distance on the source of a smooth chart `Ψ`, then
`|v|_g = |dΨ v|` for every tangent vector at a point of the source.

*Route.* `tendsto_riemannianEDistOf_ray` for `u = Ψ⁻¹` at `Ψ y`, and `dΨ⁻¹ dΨ = id`.
Size: 60–100.

*Refute verdict.* True; not vacuous (the identity chart of `ℝ^d`). -/
def FlatChartMetricNormStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞),
    (∀ y ∈ Ψ.source, ∀ y' ∈ Ψ.source, riemannianEDistOf g y y' = edist (Ψ y) (Ψ y')) →
    ∀ y ∈ Ψ.source, ∀ v : TangentSpace (𝓡 d) y,
      Real.sqrt (g.inner y v v) =
        ‖(mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y v : EuclideanSpace ℝ (Fin d))‖

/-- **Child (β1a-2-i-b): an isometric flow has an affine generator in a Euclidean chart.** Let
`Ψ` be a smooth chart with convex image in which the Riemannian distance is Euclidean, and let
`ψ` be a continuous flow by distance-preserving maps whose orbits are integral curves of `X`.
Then `dΨ X = S Ψ + b` on the source of `Ψ`, for a linear `S` and a vector `b`.

*Route.* Near `y₀`, for `|t| < ε` and `u` in a ball `B`, `Ψ ψ_t Ψ⁻¹` is distance-preserving on
`B`, hence (`LocalMazurUlamStatement`) `u ↦ L_t u + c_t`. The orbits through `Ψ⁻¹ (u₀ + r eᵢ)`
make `t ↦ L_t` differentiable at `0`, so `dΨ X = S u + b` on `B`; locally affine on the convex
(connected) image means affine. Size: 300–400.

*Refute verdict.* True; the group law is not needed. Not vacuous (rotations of `ℝ²`). -/
def FlatChartKillingAffineStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞),
    Convex ℝ Ψ.target →
    (∀ y ∈ Ψ.source, ∀ y' ∈ Ψ.source, riemannianEDistOf g y y' = edist (Ψ y) (Ψ y')) →
    ∀ ψ : M × ℝ → M, Continuous ψ → (∀ x, ψ (x, 0) = x) →
      (∀ x x' t, riemannianEDistOf g (ψ (x, t)) (ψ (x', t)) = riemannianEDistOf g x x') →
    ∀ X : (x : M) → TangentSpace (𝓡 d) x,
      (∀ x, IsMIntegralCurve (fun t : ℝ => ψ (x, t)) X) →
    ∃ S : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      ∃ b : EuclideanSpace ℝ (Fin d), ∀ y ∈ Ψ.source,
        (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ y (X y) : EuclideanSpace ℝ (Fin d)) =
          S (Ψ y) + b

/-- **Child (β1a-2-i-c): the linear parts in two Euclidean charts have equal norm.** Let `Ψ₁`,
`Ψ₂` be smooth charts in which the Riemannian distance is Euclidean, and let a field `X` be
affine in both, `dΨᵢ X = Sᵢ Ψᵢ + bᵢ`. If the sources meet, then `‖S₁‖ = ‖S₂‖`.

*Route.* Near `Ψ₁ y`, `Ψ₂ Ψ₁⁻¹` is distance-preserving on a ball, hence
(`LocalMazurUlamStatement`) `u ↦ O u + c`; the chain rule gives `S₂ (O u + c) + b₂ = O (S₁ u + b₁)`
on the ball, so `S₂ O = O S₁`, and `O` is a linear isometry equivalence. Size: 120–200.

*Refute verdict.* True; no smoothness of `X` is used. -/
def FlatChartTransitionNormStatement : Prop :=
  ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (Ψ₁ Ψ₂ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
      (EuclideanSpace ℝ (Fin d)) ∞),
    (∀ y ∈ Ψ₁.source, ∀ y' ∈ Ψ₁.source, riemannianEDistOf g y y' = edist (Ψ₁ y) (Ψ₁ y')) →
    (∀ y ∈ Ψ₂.source, ∀ y' ∈ Ψ₂.source, riemannianEDistOf g y y' = edist (Ψ₂ y) (Ψ₂ y')) →
    ∀ (X : (x : M) → TangentSpace (𝓡 d) x)
      (S₁ S₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b₁ b₂ : EuclideanSpace ℝ (Fin d)),
    (∀ y ∈ Ψ₁.source, (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ₁ y (X y) :
      EuclideanSpace ℝ (Fin d)) = S₁ (Ψ₁ y) + b₁) →
    (∀ y ∈ Ψ₂.source, (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ψ₂ y (X y) :
      EuclideanSpace ℝ (Fin d)) = S₂ (Ψ₂ y) + b₂) →
    ∀ y ∈ Ψ₁.source, y ∈ Ψ₂.source → ‖S₁‖ = ‖S₂‖

/-- **Child (β1a-2-i-d, generic): local Lipschitz bounds chain along paths.** If every point
`x` at finite distance from `x₀` has a neighbourhood `U` on which `κ` equals `κ(x)` and
`F z ≤ F y + κ(x) d(y, z)`, with `κ ≥ 0`, then `F x ≤ F x₀ + κ(x₀) d(x₀, x)` wherever
`d(x₀, x) < ⊤`.

*Route.* A `C¹` path from `x₀` to `x` of length `< d(x₀, x) + ε`
(`exists_lt_of_riemannianEDist_lt`); a Lebesgue number on `[0, 1]`; on each short step
`d ≤ pathELength`, and the lengths add. Size: 120–200.

*Refute verdict.* True; points of the path are at finite distance from `x₀`. -/
def RiemannianLocalLipschitzChainStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) M) (F κ : M → ℝ) (x₀ : M),
    (∀ x, 0 ≤ κ x) →
    (∀ x, riemannianEDistOf g x₀ x ≠ ⊤ → ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      κ y = κ x ∧ ∀ z ∈ U, F z ≤ F y + κ x * (riemannianEDistOf g y z).toReal) →
    ∀ x, riemannianEDistOf g x₀ x ≠ ⊤ →
      F x ≤ F x₀ + κ x₀ * (riemannianEDistOf g x₀ x).toReal

/-- **(β1a-2-i) over its children.** The growth constant is `|X(x₀)|` plus `‖S‖` times the
distance, for the linear part `S` in a flat chart at `x₀`. -/
theorem flatKillingFieldGrowth_of_children (hchart : FlatChartDistanceStatement.{u})
    (haff : FlatChartKillingAffineStatement.{u}) (hnorm : FlatChartTransitionNormStatement.{u})
    (hmet : FlatChartMetricNormStatement.{u})
    (hchain : RiemannianLocalLipschitzChainStatement.{u}) :
    FlatKillingFieldGrowthStatement.{u} := by
  intro d _ M _ _ _ _ g hflat ψ hψ h0 _ hiso X _ hint x₀
  choose Ψ hxΨ hconv hdist using hchart d M g hflat
  choose S b hSb using fun x =>
    haff d M g (Ψ x) (hconv x) (hdist x) ψ hψ h0 hiso X hint
  refine ⟨Real.sqrt (g.inner x₀ (X x₀) (X x₀)), ‖S x₀‖, fun x hx => ?_⟩
  refine hchain d M g (fun x => Real.sqrt (g.inner x (X x) (X x))) (fun x => ‖S x‖) x₀
    (fun x => norm_nonneg _) ?_ x hx
  intro x _
  refine ⟨(Ψ x).source, (Ψ x).open_source.mem_nhds (hxΨ x), fun y hy => ⟨?_, fun z hz => ?_⟩⟩
  · exact hnorm d M g (Ψ y) (Ψ x) (hdist y) (hdist x) X (S y) (S x) (b y) (b x) (hSb y)
      (hSb x) y (hxΨ y) hy
  · have hF : ∀ w ∈ (Ψ x).source,
        Real.sqrt (g.inner w (X w) (X w)) = ‖S x (Ψ x w) + b x‖ := fun w hw =>
      (hmet d M g (Ψ x) (hdist x) w hw (X w)).trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖) (hSb x w hw))
    have hd : (riemannianEDistOf g y z).toReal = ‖Ψ x z - Ψ x y‖ := by
      rw [hdist x y hy z hz, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_comm,
        dist_eq_norm]
    change Real.sqrt (g.inner z (X z) (X z)) ≤
      Real.sqrt (g.inner y (X y) (X y)) + ‖S x‖ * (riemannianEDistOf g y z).toReal
    rw [hF y hy, hF z hz, hd]
    calc ‖S x (Ψ x z) + b x‖ = ‖(S x (Ψ x y) + b x) + S x (Ψ x z - Ψ x y)‖ := by
          rw [map_sub]
          congr 1
          abel
      _ ≤ ‖S x (Ψ x y) + b x‖ + ‖S x (Ψ x z - Ψ x y)‖ := norm_add_le _ _
      _ ≤ ‖S x (Ψ x y) + b x‖ + ‖S x‖ * ‖Ψ x z - Ψ x y‖ := by
          gcongr
          exact (S x).le_opNorm _

end RicciFlow.Bamler.Structure
