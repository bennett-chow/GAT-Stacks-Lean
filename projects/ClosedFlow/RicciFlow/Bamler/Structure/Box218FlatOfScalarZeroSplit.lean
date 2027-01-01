/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfScalarZeroSplit

/-! # Box 2.18, child `hflat` (the flat case of Theorem 2.46), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.46 (`Thm_dim4_intro`),
second sentence (l.1148–1149), with l.770 (cone or `R > 0`) and l.7655 (`R ≥ 0` on `ℛ`).

`Box218FlatOfScalarZeroStatement` (`Box218ChildrenProof.lean`, frozen) is closed here over the
sibling `Box218ScalarNonnegStatement` (R1), the sibling `Box218ConeOfScalarZeroStatement`
(`hrigid`, itself closed over R1, R2, R5, R6a, R6b in `Box218ConeOfScalarZeroSplit.lean`), and
three metric-geometry children:

* (F-1r) `SingularRegularAlmostFlatStatement`: at a regular point, `X` is almost Euclidean at
  small scales (normal coordinates of `g_X`, with `d|_{ℛ_X} = d_{g_X}`);
* (F-1o) `IsolatedOrbifoldAlmostFlatStatement`: at a singular point `p` of an isolated
  4-orbifold, `X` is almost `ℝ⁴/Γ` at small scales (the orbifold chart, `h(0)` made Euclidean);
* (F-2) `MetricConeAlmostFlatVertexStatement`: a complete metric cone that is almost `ℝ⁴/Γ`
  at small scales about its vertex is `ℝ⁴/Γ` (the cone is its own tangent cone at the vertex).

*Route.* The source's argument (and the docstring of the frozen statement) passes through
`Ric ≡ 0`, a smooth link `Σ³` with `Ric_Σ = 2 g_Σ`, and the space-form classification of `Σ`.
The route here is shorter and needs neither: `R_X(a) ≤ 0` and `R_X ≥ 0` give `R_X(a) = 0`, so
`X` is a metric cone with vertex `x₀` (`hrigid`); the tangent cone of `X` at `x₀` is `ℝ⁴/Γ`
(`Γ = 1` if `x₀` is regular, the orbifold group otherwise); and a metric cone is isometric to its
tangent cone at the vertex (the dilations are exact). No curvature enters after `hrigid`.

*Models checked.* `X = ℝ⁴/Γ`, `x₀ = [0]`: (F-1o) holds with the quotient map, error `0`; (F-1r)
at `[p]`, `p ≠ 0`, with `π a = [p + a]` and `ρ₀ < min_{γ ≠ 1} |p - γ p| / 4`, error `0`; (F-2)
with `Y = S³/Γ`. `X = ℝ⁴` (`Γ = 1`): every point is regular, (F-1r) with `π a = p + a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-- **An `ε`-flat chart of `X` at `x` at scale `ρ`, modelled on `ℝ⁴/Γ`**: a map `π : ℝ⁴ → X`
with `π 0 = x`, whose image of the ball `B(0, ρ)` is `ε ρ`-dense in `B(x, ρ)`, and which distorts
the quotient distance `min_{γ ∈ Γ} |a - γ b|` by at most `ε ρ` on `B(0, ρ)` (a pointed
`ε ρ`-Gromov–Hausdorff approximation at scale `ρ`). -/
def IsAlmostFlatChart4 {X : Type} [MetricSpace X] (x : X)
    (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (ε ρ : ℝ) (π : 𝔼⁴ → X) : Prop :=
  π 0 = x ∧ (∀ y ∈ ball x ρ, ∃ a ∈ ball (0 : 𝔼⁴) ρ, dist (π a) y ≤ ε * ρ) ∧
    ∀ a ∈ ball (0 : 𝔼⁴) ρ, ∀ b ∈ ball (0 : 𝔼⁴) ρ,
      |dist (π a) (π b) - ⨅ γ : Γ, dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)| ≤ ε * ρ

/-- **`X` is almost `ℝ⁴/Γ` at small scales about `x`**: for every `ε > 0` there is `ρ₀ > 0`
such that every scale `ρ ∈ (0, ρ₀]` carries an `ε`-flat chart at `x` modelled on `ℝ⁴/Γ`. -/
def IsInfinitesimallyFlat4 {X : Type} [MetricSpace X] (x : X)
    (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ π : 𝔼⁴ → X, IsAlmostFlatChart4 x Γ ε ρ π

/-! ## Children -/

/-- **Child (F-1r): regular points are infinitesimally Euclidean.** For every singular space
structure of dimension `4` on `X` and every `a ∈ ℛ_X`, `X` is almost `ℝ⁴` at small scales about
`ι a` (`Γ = 1`).
*Source:* Definition 2.15 (clause 3, `d|_{ℛ_X} = d_{g_X}`), used throughout the source.
*Why true:* `ι` is an open embedding, so a small ball `B(ι a, 3ρ₀)` lies in `ι(ℛ_X)`. Take
`π = ι ∘ exp_a ∘ A` with `A : ℝ⁴ → T_a ℛ_X` a `g_X(a)`-orthonormal frame. In normal coordinates
`(1 - Cρ) |v - w| ≤ d_{g_X}(exp v, exp w) ≤ (1 + Cρ) |v - w|` for `|v|, |w| < ρ`, and
`d(ι ·, ι ·) = d_{g_X}` (clause 3), so the distortion is `≤ 2Cρ² ≤ ερ` for `ρ ≤ ε / (2C)`.
Points of `B(ι a, ρ)` are regular and joined to `ι a` by `g_X`-curves of length `< ρ`, so they are
`exp_a v` with `|v| < ρ` (`ρ` below the injectivity and convexity radius at `a`), so the
covering is exact.
*Model:* `ℝ⁴` (`π a = p + a`, error `0`); `ℝ⁴/Γ` at `[p]`, `p ≠ 0`.
*Size:* 300–500 lines (normal coordinates and their distance distortion). -/
def SingularRegularAlmostFlatStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X) (a : reg.R),
    IsInfinitesimallyFlat4 (reg.ι a) ⊥

/-- **Child (F-1o): isolated orbifold points are infinitesimally flat cones.** For every
singular space structure of dimension `4` on `X` such that `X` is an isolated 4-orbifold with
regular part `ℛ_X`, every singular point `p ∉ ℛ_X` has a finite `Γ ⊂ O(4)`, free on
`ℝ⁴ ∖ {0}`, with `X` almost `ℝ⁴/Γ` at small scales about `p`.
*Source:* Theorem 2.46, first sentence (l.1144–1146), in chart form (`IsIsolatedOrbifold4`).
*Why true:* take the chart `(Γ, h, r, π)` at `p`. `Γ` preserves `h₀ = h(0)`; with
`A = h₀^{1/2}` (relative to the Euclidean product), `Γ' = A Γ A⁻¹ ⊂ O(4)` is finite and free on
`ℝ⁴ ∖ {0}`, and `π' = π ∘ A⁻¹` is the candidate. Away from `0`, `π` is a local isometry from `h`
onto regular points (isolatedness, fibres = `Γ`-orbits); `X` is a length space and `d|_{ℛ_X}` is
the length metric, and short curves lift through the covering `B(0, r) ∖ 0 → π(B(0, r)) ∖ p`
(pushed off `0` at no cost since `4 ≥ 2`), so `d(π a, π b) = min_γ d_h(a, γ b)` for small `a, b`.
`h` is within `ε` of `h₀` on small balls, which gives distortion `≤ ε ρ`; a point of `B(p, ρ)`
is `π' a` with `|a| ≤ (1 + ε) ρ`, and `π'((1 - ε) a / |a| ⋅ ρ)` is within `3 ε ρ` of it.
(`π` is a local homeomorphism away from `0`: a distance-preserving map between Riemannian
4-manifolds is a smooth local isometry (Myers–Steenrod), hence open.)
*Model:* `ℝ⁴/Γ` at `[0]` with the quotient map, error `0`.
*Size:* 500–900 lines (openness of the chart, chart to length metric, the linear change `A`;
split first). -/
def IsolatedOrbifoldAlmostFlatStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
      ∃ Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴), IsFreeFiniteO4 Γ ∧ IsInfinitesimallyFlat4 p Γ

/-- **Child (F-2): a metric cone is its own tangent cone at the vertex.** A complete metric
space that is a metric cone with vertex `x₀` and is almost `ℝ⁴/Γ` at small scales about `x₀`,
for a finite `Γ ⊂ O(4)` free on `ℝ⁴ ∖ {0}`, is isometric to `ℝ⁴/Γ`.
*Source:* standard (Cheeger–Colding tangent cones); implicit in Theorem 2.46, l.1148–1149.
*Why true:* the cone dilations `δ_λ` (`EuclideanCone.dilate`, `dist_dilate`) and the linear
scalings of `ℝ⁴` (commuting with `Γ`) carry an `ε`-flat chart at scale `ρ` to one at scale `1`,
so for every `ε` there is an `ε`-flat chart `π_ε` at scale `1`. Hence `B(x₀, 1)` is totally
bounded, and relatively compact (`X` complete). Along `ε_k → 0`, a diagonal subsequence of
`π_{ε_k}` converges on a countable dense set of `B(0, 1)` and extends (by uniform continuity and
completeness) to `Φ` with `d(Φ a, Φ b) = min_γ |a - γ b|` on `B̄(0, 1)`; every `y ∈ B(x₀, 1)` is
a limit of `Φ`-images (the `ε_k`-density), so `y ∈ Φ(B̄(0, 1))` (compact), with `|a| = d(x₀, y)`.
Segments from `[0]` in `ℝ⁴/Γ` and from the tip of a Euclidean cone are unique (midpoint
computation), so `Φ(t a) = δ_t Φ(a)` for `t ∈ [0, 1]`; then `π(a) = δ_R Φ(a / R)` (any `R > |a|`)
is well defined, surjective, and `d(π a, π b) = min_γ |a - γ b|`.
*Model:* `X = ℝ⁴/Γ = C(S³/Γ)`, `π` the quotient map.
*Size:* 400–600 lines (scaling, compactness, limit map, ray compatibility). -/
def MetricConeAlmostFlatVertexStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (x₀ : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)),
    IsMetricCone x₀ → IsFreeFiniteO4 Γ → IsInfinitesimallyFlat4 x₀ Γ → IsFlatQuotient4 X

/-! ## Proved pieces -/

/-- The trivial subgroup of `O(4)` is finite and free on `ℝ⁴ ∖ {0}`. -/
theorem isFreeFiniteO4_bot : IsFreeFiniteO4 (⊥ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) := by
  refine ⟨Finite.of_injective (fun _ => ()) fun a b _ => Subtype.ext ?_, ?_⟩
  · exact (Subgroup.mem_bot.mp a.2).trans (Subgroup.mem_bot.mp b.2).symm
  · intro γ hγ hne
    exact (hne (Subgroup.mem_bot.mp hγ)).elim

/-- **(F-1)** Every point of an isolated 4-orbifold singular space is infinitesimally `ℝ⁴/Γ` for
some finite `Γ ⊂ O(4)` free on `ℝ⁴ ∖ {0}`: regular points by (F-1r) with `Γ = 1`, singular points
by (F-1o). -/
theorem isolatedOrbifold_infinitesimallyFlat_of_children
    (hreg : SingularRegularAlmostFlatStatement) (horb : IsolatedOrbifoldAlmostFlatStatement)
    (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X)
    (hiso : IsIsolatedOrbifold4 X (range reg.ι)) (x : X) :
    ∃ Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴), IsFreeFiniteO4 Γ ∧ IsInfinitesimallyFlat4 x Γ := by
  by_cases hx : x ∈ range reg.ι
  · obtain ⟨a, rfl⟩ := hx
    exact ⟨⊥, isFreeFiniteO4_bot, hreg X reg a⟩
  · exact horb X reg hiso x hx

/-! ## Glue -/

/-- **`Box218FlatOfScalarZeroStatement`** (Theorem 2.46, second sentence, for 2.18) over
`R_X ≥ 0` (R1), cone rigidity (`hrigid`), and the metric-geometry children (F-1r), (F-1o),
(F-2): `R_X(a) ≤ 0 ≤ R_X(a)` gives `R_X(a) = 0`, so `X` is a metric cone with vertex `x₀`;
`X` is infinitesimally `ℝ⁴/Γ` at `x₀`; a complete cone is its tangent cone at the vertex. -/
theorem box218FlatOfScalarZero_of_children (hnonneg : Box218ScalarNonnegStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) (hreg : SingularRegularAlmostFlatStatement)
    (horb : IsolatedOrbifoldAlmostFlatStatement) (hcone : MetricConeAlmostFlatVertexStatement) :
    Box218FlatOfScalarZeroStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet h4 hiso a ha
  have h0 := le_antisymm ha (hnonneg L W hW hI X Sm reg hiff hmet a)
  obtain ⟨x₀, hx₀⟩ := hrigid L W hW hI X Sm reg hiff hmet a h0
  subst h4
  have : CompleteSpace X := reg.singular.complete
  obtain ⟨Γ, hΓ, hflat⟩ := isolatedOrbifold_infinitesimallyFlat_of_children hreg horb X reg hiso x₀
  exact hcone X x₀ Γ hx₀ hΓ hflat

/-- **`Box218FlatOfScalarZeroStatement`** over `R_X ≥ 0` (R1), the open children of `hrigid`
((R2), (R5), (R6a), (R6b); (R3), (R4) proved), and (F-1r), (F-1o), (F-2). -/
theorem box218FlatOfScalarZero_of_openChildren (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hrad : Box218ConeRadialPotentialStatement)
    (hdil : Box218ConeDilationStatement) (hconeD : Box218ConeOfDilationStatement)
    (hreg : SingularRegularAlmostFlatStatement) (horb : IsolatedOrbifoldAlmostFlatStatement)
    (hcone : MetricConeAlmostFlatVertexStatement) : Box218FlatOfScalarZeroStatement :=
  box218FlatOfScalarZero_of_children hnonneg
    (box218ConeOfScalarZero_of_openChildren hnonneg hpot hrad hdil hconeD) hreg horb hcone

end RicciFlow.Bamler.Structure
