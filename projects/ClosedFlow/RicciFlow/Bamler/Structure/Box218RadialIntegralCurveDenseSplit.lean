/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeRadialDescentSplit
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Box 2.18, (D-2b): dense starting points of regular radial curves, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771) and
Definition 2.15 (l.690–702). The target is (D-2b) `Box218RadialIntegralCurveDenseStatement'`
(`Box218ConeRadialDescentSplit.lean`): every `a ∈ ℛ_X` is approximated by `a' ∈ ℛ_X` having
an integral curve of `V = -∇r` (`radialUnitField`) in `ℛ_X` on all of `[0, r(a'))`,
`r = 2√(f - c)`.

*Properness (J456 caveat, J464 check).* `SingularSpaceData` (`NoncollapsedRFLimit.lean:443`)
carries `SingularSpaceStructure` (`SingularSpace.lean:105`): complete (`complete`), length
space (`isLengthSpace`), and clause 4 (`volume_bounds`), exactly Definition 2.15 (l.690–702);
neither the definition nor the structure states local compactness or properness. Properness
is nevertheless *derivable* from clause 4 and clause 1 (child (Db-1) below, split into
(Db-1a) local compactness and (Db-1b) Hopf–Rinow–Cohn-Vossen); no binder of `hrigid` is
needed for it.

*Route.* Call `a'` *good* if it has an integral curve of `V` on `[0, r(a'))`
(`Box218RadialGoodStart`), and say that `a'` *escapes* if an integral curve of `V` from `a'`
on `[0, t₀)`, `0 < t₀ < r(a')`, converges in `X` to a point of `𝒮_X = (range ι)ᶜ` as
`t → t₀⁻` (`Box218RadialEscapes`).

* (Db-1, over (Db-1a), (Db-1b), proved here) `X` is proper.
* (Db-2a, child) a point that is not good escapes.
* (Db-2b, child) in a proper `X`, the escaping points form a `g_X`-volume-null set.
* (Db-3, proved here from `riemannianVolumeMeasure_isOpenPosMeasure`) nonempty open subsets
  of `ℛ_X` have positive volume, so the good points are dense: the preimage of a ball
  `B(ι a, δ)` is open, contains `a`, and is not contained in the null set of non-good points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Definitions -/

/-- **A good starting point** `a'` for `r = 2√(f - c)`: it has an integral curve of the unit
radial field `V = -∇r` on all of `[0, r(a'))`. -/
def Box218RadialGoodStart {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ) (a' : reg.R) : Prop :=
  ∃ γ : ℝ → reg.R, γ 0 = a' ∧
    IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField reg.g f c)
      (Ico 0 (2 * Real.sqrt (f a' - c)))

/-- **An escaping starting point** `a'`: an integral curve of `V = -∇r` from `a'` on
`[0, t₀)`, `0 < t₀ < r(a')`, whose image in `X` converges to a singular point `s ∉ range ι`
as `t → t₀⁻`. -/
def Box218RadialEscapes {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ) (a' : reg.R) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 2 * Real.sqrt (f a' - c) ∧
    ∃ γ : ℝ → reg.R, γ 0 = a' ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (radialUnitField reg.g f c) (Ico 0 t₀) ∧
      ∃ s ∈ (range reg.ι)ᶜ, Tendsto (fun t => reg.ι (γ t)) (𝓝[<] t₀) (𝓝 s)

/-! ## Children -/

/-- **Child (Db-1a): a singular space is locally compact.** Generic in Definition 2.15.
*Why true:* if no closed ball `B̄(z, ε)` is compact, then (complete) for each `ε_j → 0` it is not
totally bounded, so it contains an infinite `δ_j`-separated family `y_{j,i}`. The disjoint balls
`B(y_{j,i}, δ_j / 2) ⊆ B(z, 2ε_j)` have total regular volume `< κ₂({z}) (2ε_j)ⁿ < ∞`
(clause 4), so their volumes tend to `0` in `i`; pick `y_j := y_{j,i}` with
`|B(y_j, δ_j / 2) ∩ ℛ_X| < (δ_j / 2)ⁿ / j`. Then `K = {z} ∪ {y_j}` is compact (`y_j → z`) and
the lower bound of clause 4 on `K` fails at radii `δ_j / 2`.
*Size:* 100–150 lines (greedy separated sequence, `tsum` of disjoint measures, convergent
sequence compact). -/
def SingularSpaceLocallyCompactStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X], SingularSpaceData n X → LocallyCompactSpace X

/-- **Child (Db-1b): Hopf–Rinow–Cohn-Vossen.** A complete, locally compact length space is
proper (Burago–Burago–Ivanov, Prop. 2.5.22). Generic.
*Why true:* the set of `ρ` with `B̄(x, ρ)` compact is open in `[0, ∞)` by local compactness
and a finite cover of the compact sphere region; it is closed because, in a length space,
`B̄(x, ρ)` lies in the `ε`-neighbourhood of `B̄(x, ρ - ε)`, so it is totally bounded, hence
compact by completeness.
*Size:* 150–250 lines. -/
def CompleteLengthLocallyCompactProperStatement : Prop :=
  ∀ (X : Type) [MetricSpace X], CompleteSpace X → IsLengthSpace X → LocallyCompactSpace X →
    ProperSpace X

/-- **(Db-1): a singular space is proper.** Proved from (Db-1a) and (Db-1b)
(`singularSpaceProper_of_children`). -/
def SingularSpaceProperStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X], SingularSpaceData n X → ProperSpace X

/-- **Child (Db-2a): a starting point that is not good escapes to `𝒮_X`.**
*Source:* behind l.770.
*Why true:* if `r(a') = 0` the interval `[0, r(a'))` is empty and `a'` is good. Otherwise
`F = f - c > 0` at `a'`, `V` is smooth on the open set `{F > 0}`, and along an integral curve
`(F ∘ γ)' = dF(V) = -|∇f|² / √F = -√F`, so `r(γ t) = r(a') - t`, while `|V|² = 1`. Take the
maximal integral curve on `[0, T*)` (local existence and uniqueness, Mathlib
`IntegralCurve.ExistUnique`). Not good means `T* < r(a')`; by unit speed and clause 3
(`edist_eq`) `ι ∘ γ` is Cauchy as `t → T*`, so it converges in the complete `X` to some `s`. If
`s = ι b`, then `γ t → b` (`ι` is an open embedding), `F(b) = (r(a') - T*)² / 4 > 0`, and the
uniform local existence time of the smooth `V` near `b` extends `γ` past `T*`, contradicting
maximality. So `s ∉ range ι`, and `t₀ := T* > 0`.
*Size:* 150–250 lines. -/
def Box218RadialEscapeDichotomyStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ a' : reg.R, ¬ Box218RadialGoodStart reg f c a' → Box218RadialEscapes reg f c a'

/-- **Child (Db-2b): the escaping starting points are volume-null.** In a proper singular
space with `dim_𝓜 𝒮_X ≤ n - 4`, if `∇²f = g_X / 2` and `|∇f|² = f - c` on `ℛ_X`, the set of
escaping `a'` has `g_X`-volume `0` (outer measure; no measurability is claimed).
*Source:* behind l.770; `dim_𝓜 𝒮_X ≤ n - 4` is 2.16(d) for `X` (l.769).
*Why true:* by σ-compactness of `ℛ_X` and countable additivity, restrict to `a'` in a compact
`Q ⊆ ℛ_X` with `r(a') ∈ [ρ₁, ρ₂]`, `ρ₁ > 0`, and limiting value `r(a') - t₀ ≥ η > 0`. The hit
points lie in the compact (properness) `K = B̄(ι Q, ρ₂)`. The flow `Φ_τ` of `-∇(r² / 2) = -2∇f`
satisfies `Φ_τ^* g_X = e^{-2τ} g_X` (`∇²(2f) = g_X`), and reparametrises the unit-speed curves
by `r(Φ_τ a') = e^{-τ} r(a')`; so `{a' : Φ_τ a' ∈ A}` has volume `≤ e^{nτ} |A|` and the
relevant `τ` are bounded by `log(ρ₂ / η)`. Cover `𝒮_X ∩ K` by `≲ ε^{-d'}` balls
`B(s_i, ε)`, `d' ∈ (n - 4, n - 1)`; a curve converging to a point of `B(s_i, ε)` spends
`Φ`-time `≳ ε / ρ₂` in `B(s_i, 3ε)`, so its start lies in `Φ_{τ_k}⁻¹(B(s_i, 3ε) ∩ ℛ_X)` for
one of `≲ 1 / ε` grid times `τ_k`; by clause 4 each such set has volume `≲ εⁿ`. The total is
`≲ ε^{-d'} · ε^{-1} · εⁿ → 0`.
*Size:* 300–450 lines; split next (localisation to bands, volume scaling of `Φ_τ`, the tube
count from clause 4 and the Minkowski bound). -/
def Box218RadialEscapeNullStatement' : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] [ProperSpace X] (reg : SingularSpaceData n X),
    HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
    ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    riemannianVolumeMeasure (𝓡 n) reg.R reg.g {a' | Box218RadialEscapes reg f c a'} = 0

/-! ## Glue -/

/-- **(Db-1)** A singular space is proper, from (Db-1a) and (Db-1b). -/
theorem singularSpaceProper_of_children (hloc : SingularSpaceLocallyCompactStatement)
    (hHR : CompleteLengthLocallyCompactProperStatement) : SingularSpaceProperStatement := by
  intro n X _ reg
  have : LocallyCompactSpace X := hloc reg
  exact hHR X reg.singular.complete reg.singular.isLengthSpace this

/-- **(D-2b) from its children.** Properness (Db-1), the escape dichotomy (Db-2a) and the null
escape set (Db-2b) give density of good starting points, since nonempty open subsets of `ℛ_X`
have positive volume. -/
theorem box218RadialIntegralCurveDense'_of_children (hproper : SingularSpaceProperStatement)
    (hesc : Box218RadialEscapeDichotomyStatement) (hnull : Box218RadialEscapeNullStatement') :
    Box218RadialIntegralCurveDenseStatement' := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hreg hchart hmink f c hhess hgrad a δ hδ
  have : ProperSpace X := hproper reg
  have hbad : riemannianVolumeMeasure (𝓡 n) reg.R reg.g
      {a' | ¬ Box218RadialGoodStart reg f c a'} = 0 :=
    measure_mono_null (fun a' ha' => hesc reg f c hgrad a' ha')
      (hnull reg hmink f c hhess hgrad)
  have hU : IsOpen (reg.ι ⁻¹' ball (reg.ι a) δ) :=
    isOpen_ball.preimage reg.singular.isOpenEmbedding.continuous
  have haU : a ∈ reg.ι ⁻¹' ball (reg.ι a) δ := by simpa using hδ
  have : (riemannianVolumeMeasure (𝓡 n) reg.R reg.g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure reg.g
  have hpos : riemannianVolumeMeasure (𝓡 n) reg.R reg.g (reg.ι ⁻¹' ball (reg.ι a) δ) ≠ 0 :=
    (hU.measure_pos _ ⟨a, haU⟩).ne'
  obtain ⟨a', ha'U, γ, hγ0, hγ⟩ : ∃ a' ∈ reg.ι ⁻¹' ball (reg.ι a) δ,
      Box218RadialGoodStart reg f c a' := by
    by_contra hcon
    exact hpos (measure_mono_null (fun x hx hg => hcon ⟨x, hx, hg⟩) hbad)
  refine ⟨a', ?_, γ, hγ0, hγ⟩
  rw [dist_comm]
  exact ha'U

end RicciFlow.Bamler.Structure
