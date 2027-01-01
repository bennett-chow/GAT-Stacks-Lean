/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218Closure

/-! # Box 2.18: the cone/`R > 0` dichotomy and Theorem 2.46, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), last sentence (l.770) "`(X, d)` is either a metric
cone or `R > 0` on `ℛ_X`"; its proof (l.7649–7661), in particular l.7655 "Due to selfsimilarity
of `ℛ` and the fact that `R` is bounded from below, we must have `R ≥ 0` on `ℛ`"; and
Theorem 2.46 (`Thm_dim4_intro`, l.1144–1150).

Two frozen children of `bamStruct_thm_2_18_of_children` (`Box218Closure.lean`) are closed here:

1. `Box218ConeOrPositiveStatement` over
   * `Box218ScalarNonnegStatement`: `R_X ≥ 0` on `ℛ_X` (l.7655);
   * `Box218ConeOfScalarZeroStatement`: if `R_X` vanishes at one point of `ℛ_X`, then `(X, d)`
     is a metric cone (rigidity behind l.770).
2. `Box218OrbifoldStatement` over
   * `Box218OrbifoldChartStatement`: the first sentence of Theorem 2.46 for Theorem 2.18;
   * `Box218FlatOfScalarZeroStatement`: in dimension 4, an isolated orbifold `X` on which `R_X`
     is `≤ 0` somewhere is `ℝ⁴/Γ` (second sentence of Theorem 2.46).

The glue is a case split on `∀ a, 0 < R_X(a)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (`R ≥ 0` on `ℛ_X`).** Under the hypothesis of Theorem 2.18, for every soliton model
and every singular space structure on `X` with 2.18(b), (c): `scalarCurv g_X ≥ 0` on `ℛ_X`.
*Source:* proof of 2.18, l.7655.
*Why true:* by (c), `R_{g_t} = |t|⁻¹ R_X` on `ℛ_t ≅ ℛ_X`. The rows are Ricci flows on
`(-T_i, 0)`, so `R ≥ -n / (2(t + T_i))` (maximum principle), which passes to the smooth limit on
`ℛ`: `R_X(x) ≥ -n|t| / (2(t + T_∞))` for all `t ∈ (-T_∞, 0)` (with `-n|t|/(2(t+T_∞))` read as
`0` for `T_∞ = ∞`, where `R ≥ 0` directly). Letting `t ↗ 0` gives `R_X(x) ≥ 0`. Since `g_X` is
determined locally by the distances in (c), the bound holds for every such `reg`. -/
def Box218ScalarNonnegStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ a : reg.R, 0 ≤ scalarCurv reg.g a

/-- **Child (cone rigidity).** Under the hypothesis of Theorem 2.18, for every soliton model and
every singular space structure on `X` with 2.18(b), (c): if `R_X(a) = 0` at one point
`a ∈ ℛ_X`, then `(X, d)` is a metric cone.
*Source:* l.770 (stated without separate proof); the soliton identities (2.19), l.750–752.
*Why true:* on `ℛ` the shrinker satisfies `□R = 2|Ric|²` (with the drift `∇f` in the
self-similar frame), and `R ≥ 0` (l.7655). `ℛ_X` is connected (its complement has codimension
`4`, `dim_𝓜 𝒮_X ≤ n - 4`, and `X` is a length space), so the strong maximum principle and
`R_X(a) = 0` give `R ≡ 0`, hence `Ric ≡ 0` and `∇²f' = g_X / 2` on `ℛ_X`. Then
`r = 2 √(f' - min f')` is a distance function with `∇²(r²/2) = g_X`, and `X`, the completion of
`(ℛ_X, d_{g_X})`, is the Euclidean cone over the level set `{r = 1}` with vertex at the minimum
(Cheeger–Colding cone rigidity on the singular space). -/
def Box218ConeOfScalarZeroStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ a : reg.R, scalarCurv reg.g a = 0 → ∃ x : X, IsMetricCone x

/-- **Child (Theorem 2.46, first sentence, for 2.18).** For `n = 4`, every soliton model and
every singular space structure on `X` with 2.18(b), (c): `(X, d)` is the length space of a
smooth 4-orbifold with isolated singularities whose regular part is `ℛ_X`.
*Source:* Theorem 2.46, l.1144–1146 (proved in Section 23 of the source).
*Why true:* Theorem 2.46 (an outside input, proved in Section 23 of the source): in dimension
`4`, `𝒮_X` is discrete and the tangent cones at its points are Ricci-flat cones `ℝ⁴/Γ`
(2.18 imports 2.16(e), l.769), which Bamler upgrades to smooth orbifold charts. Discreteness
is part of the conclusion of Theorem 2.46; it does not follow from `dim_𝓜 𝒮_X ≤ 0` alone
(`{0} ∪ {2⁻ᵏ}` has Minkowski dimension `0` and is not discrete). The condition depends only
on `(X, d)` and `range reg.ι`, which (b) fixes. -/
def Box218OrbifoldChartStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      n = 4 → IsIsolatedOrbifold4 X (range reg.ι)

/-- **Child (flat case of Theorem 2.46).** For `n = 4`, every soliton model and every singular
space structure on `X` with 2.18(b), (c), if `X` is an isolated 4-orbifold with regular part
`ℛ_X` and `R_X(a) ≤ 0` at one point `a ∈ ℛ_X`, then `X ≅ ℝ⁴/Γ`.
*Source:* Theorem 2.46, second sentence (l.1148–1149), with l.770 and l.7655.
*Why true:* `R_X ≥ 0` (l.7655), so `R_X(a) = 0`; as for the cone rigidity child, the strong
maximum principle gives `Ric ≡ 0` and `∇²f' = g_X / 2` on the connected `ℛ_X`, so `X` is a
Ricci-flat Euclidean cone over a link `Σ³`. The cone's singular set is a union of rays from the
vertex, and it is discrete by the isolated-orbifold hypothesis, so `Σ` is a smooth closed
3-manifold with `Ric_Σ = 2 g_Σ`, hence a space form `S³/Γ` with `Γ ⊂ O(4)` finite acting
freely on `S³`. So `X = C(S³/Γ) = ℝ⁴/Γ` isometrically, with `d(π a, π b) = min_γ |a - γ b|`. -/
def Box218FlatOfScalarZeroStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      n = 4 → IsIsolatedOrbifold4 X (range reg.ι) →
      ∀ a : reg.R, scalarCurv reg.g a ≤ 0 → IsFlatQuotient4 X

/-! ## Proved closures -/

/-- **`Box218ConeOrPositiveStatement`** (l.770) over `R_X ≥ 0` and cone rigidity: if `R_X > 0`
fails at some `a`, then `R_X(a) = 0` and `X` is a metric cone. -/
theorem box218ConeOrPositive_of_children (hnonneg : Box218ScalarNonnegStatement)
    (hrigid : Box218ConeOfScalarZeroStatement) : Box218ConeOrPositiveStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet
  by_cases hpos : ∀ a : reg.R, 0 < scalarCurv reg.g a
  · exact Or.inr hpos
  · push Not at hpos
    obtain ⟨a, ha⟩ := hpos
    have h0 := hnonneg L W hW hI X Sm reg hiff hmet a
    exact Or.inl (hrigid L W hW hI X Sm reg hiff hmet a (le_antisymm ha h0))

/-- **`Box218OrbifoldStatement`** (Theorem 2.46 for 2.18) over the orbifold charts and the flat
case: if `R_X > 0` fails at some `a`, the flat child applies at `a`. -/
theorem box218Orbifold_of_children (hchart : Box218OrbifoldChartStatement)
    (hflat : Box218FlatOfScalarZeroStatement) : Box218OrbifoldStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet h4
  have horb := hchart L W hW hI X Sm reg hiff hmet h4
  refine ⟨horb, ?_⟩
  by_cases hpos : ∀ a : reg.R, 0 < scalarCurv reg.g a
  · exact Or.inl hpos
  · push Not at hpos
    obtain ⟨a, ha⟩ := hpos
    exact Or.inr (hflat L W hW hI X Sm reg hiff hmet h4 horb a ha)

end RicciFlow.Bamler.Structure
