/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeRadialPotentialSplit

/-! # Box 2.18, `hrigid` / (R5): the codimension bound is a sibling child, not a new input

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.746–772): "the metric space
`(X, d)` satisfies Assertions (d)–(f) of Theorem 2.16" (l.769), in particular
`dim_𝓜 𝒮_X ≤ n - 4` (2.16(d), l.726), and "`(X, d)` is either a metric cone or `R > 0` on
`ℛ_X`" (l.770).

*Statement-level check (J449).* The children (C5-3) `Box218ConeRadialDescentStatement` and
(C5-4) `Box218ConeRadialZeroUniqueStatement` of (R5) `Box218ConeRadialPotentialStatement`, and
`hrigid` = `Box218ConeOfScalarZeroStatement`, fail for general singular spaces of Definition 2.15
(the exterior of a disk, the slit plane; see `Box218ConeRadialPotentialSplit.lean`). They are not
stated for general singular spaces: all carry the binders `L : NoncollapsedRFLimit`, the soliton
model `Sm`, `reg : SingularSpaceData n X`, 2.18(b) (`regular_iff`) and 2.18(c). For these
binders the bound `dim_𝓜 (X ∖ ℛ_X) ≤ n - 4` is the frozen sibling child
`Box218MinkowskiStatement` of the 2.18 box (`Box218Closure.lean`, same binders without 2.18(c)),
which every assembly that consumes `hrigid` (`bamStruct_thm_2_18_of_children`,
`bamStruct_thm_2_18e_of_children` and the sweeps) already takes or derives. So:

* `Box218SingularCodimStatement` (the bound, with the binders of `hrigid`) is proved from
  `Box218MinkowskiStatement` (`box218SingularCodim_of_minkowski`).
* The toys are not soliton models of any `L`: their singular sets (a circle, a segment) have
  dimension `1 > n - 4 = -2`, contradicting 2.18(d). The frozen `hrigid`, (R5), (C5-3) and (C5-4)
  are therefore not refuted by them; they are true as stated if Theorem 2.18(d) is.
* For a Lean proof, the codimension bound reaches (C5-3), (C5-4) only as a hypothesis. The
  add-only siblings `Box218ConeRadialDescentStatement'` and
  `Box218ConeRadialZeroUniqueStatement'` carry it as an explicit binder; the frozen (C5-3), (C5-4),
  (R5), `hrigid` and `Box218ConeOrPositiveStatement` are closed over them and
  `Box218MinkowskiStatement` (`box218ConeOrPositive_of_codimChildren`).

*What the proofs of (C5-3), (C5-4) use.* Only `dim_𝓜 𝒮_X < n - 2` (descent: the exit set of the
homothety flow of `∇f'` is a cone over `𝒮_X ∩ {s ≤ r ≤ t}`, of dimension `< n`; uniqueness: the
two-parameter sweep of a curve in `ℛ_X` by that flow misses `𝒮_X` after a perturbation). The
primed siblings take the bound `n - 4` of 2.18(d), which is what the consumers supply.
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

/-- **The codimension bound for `hrigid`.** Under the hypothesis of Theorem 2.18, for every
soliton model and every singular space structure on `X` with 2.18(b), (c):
`dim_𝓜 (X ∖ ℛ_X) ≤ n - 4`.
*Source:* l.769 (Assertion (d) of Theorem 2.16 for `X`).
*Proof:* the frozen 2.18 child `Box218MinkowskiStatement`
(`box218SingularCodim_of_minkowski`). -/
def Box218SingularCodimStatement : Prop :=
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
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4)

/-- **`Box218SingularCodimStatement` from the 2.18 child `Box218MinkowskiStatement`** (the
2.18(c) binder is not used). -/
theorem box218SingularCodim_of_minkowski (hmink : Box218MinkowskiStatement) :
    Box218SingularCodimStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff _
  exact hmink L W hW hI X Sm reg hiff

/-- **(C5-3′) descent to the zero set of `r`, with the codimension bound as a binder.** As
(C5-3) `Box218ConeRadialDescentStatement`, with `dim_𝓜 (X ∖ ℛ_X) ≤ n - 4` added.
*Source:* behind l.770, with l.769 (2.16(d) for `X`).
*Why true:* the proof sketched at (C5-3); the codimension bound makes the set of starting points
whose `-∇r` integral curve meets `𝒮_X` null (it is a cone over `𝒮_X ∩ {s ≤ r ≤ t}` under the
homothety flow of `∇f'`). *Size:* as (C5-3), 400–700 lines; split next. -/
def Box218ConeRadialDescentStatement' : Prop :=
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
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ a : reg.R, ∃ x : X, dist x (reg.ι a) ≤ 2 * Real.sqrt (f a - c) ∧
        ∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε

/-- **(C5-4′) the zero set of `r` is at most one point, with the codimension bound as a
binder.** As (C5-4) `Box218ConeRadialZeroUniqueStatement`, with `dim_𝓜 (X ∖ ℛ_X) ≤ n - 4` added.
*Source:* behind l.770, with l.769 (2.16(d) for `X`).
*Why true:* the proof sketched at (C5-4); alternatively, the homothety flow of `∇f'` contracts
`d_{g_X}` by `λ`, and the bound lets a near-minimising curve in `ℛ_X` between points near `x`
and `y` be perturbed so that its sweep stays in `ℛ_X`; letting `λ → 0` gives `d(x, y) = 0`.
*Size:* as (C5-4), 300–500 lines; split next. -/
def Box218ConeRadialZeroUniqueStatement' : Prop :=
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
      HasMinkowskiDimLE (range reg.ι)ᶜ ((n : ℝ) - 4) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
        (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
      ∀ x y : X,
        (∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist x (reg.ι b) < ε ∧ f b - c < ε) →
        (∀ ε : ℝ, 0 < ε → ∃ b : reg.R, dist y (reg.ι b) < ε ∧ f b - c < ε) → x = y

/-! ## Glue -/

/-- **(C5-3)** from (C5-3′) and the codimension bound. -/
theorem box218ConeRadialDescent_of_codim (hdesc : Box218ConeRadialDescentStatement')
    (hcodim : Box218SingularCodimStatement) : Box218ConeRadialDescentStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet
  exact hdesc L W hW hI X Sm reg hiff hmet (hcodim L W hW hI X Sm reg hiff hmet)

/-- **(C5-4)** from (C5-4′) and the codimension bound. -/
theorem box218ConeRadialZeroUnique_of_codim (huniq : Box218ConeRadialZeroUniqueStatement')
    (hcodim : Box218SingularCodimStatement) : Box218ConeRadialZeroUniqueStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet
  exact huniq L W hW hI X Sm reg hiff hmet (hcodim L W hW hI X Sm reg hiff hmet)

/-- **(R5) `Box218ConeRadialPotentialStatement`** over (C5-2), (C5-3′), (C5-4′) and the 2.18
child `Box218MinkowskiStatement`. -/
theorem box218ConeRadialPotential_of_codimChildren (hlip : GradNormSqrtLipschitzStatement)
    (hdesc : Box218ConeRadialDescentStatement') (huniq : Box218ConeRadialZeroUniqueStatement')
    (hmink : Box218MinkowskiStatement) : Box218ConeRadialPotentialStatement :=
  box218ConeRadialPotential_of_openChildren hlip
    (box218ConeRadialDescent_of_codim hdesc (box218SingularCodim_of_minkowski hmink))
    (box218ConeRadialZeroUnique_of_codim huniq (box218SingularCodim_of_minkowski hmink))

/-- **`hrigid` = `Box218ConeOfScalarZeroStatement`** over (R1), (R2), (C5-2), (C5-3′), (C5-4′),
(R6a), (R6b) and the 2.18 child `Box218MinkowskiStatement`. -/
theorem box218ConeOfScalarZero_of_codimChildren (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hlip : GradNormSqrtLipschitzStatement)
    (hdesc : Box218ConeRadialDescentStatement') (huniq : Box218ConeRadialZeroUniqueStatement')
    (hdil : Box218ConeDilationStatement) (hcone : Box218ConeOfDilationStatement)
    (hmink : Box218MinkowskiStatement) : Box218ConeOfScalarZeroStatement :=
  box218ConeOfScalarZero_of_openChildren hnonneg hpot
    (box218ConeRadialPotential_of_codimChildren hlip hdesc huniq hmink) hdil hcone

/-- **`Box218ConeOrPositiveStatement`** (the `hcone` input of `bamStruct_thm_2_18_of_children`,
which also takes `hmink`) over the same children. -/
theorem box218ConeOrPositive_of_codimChildren (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hlip : GradNormSqrtLipschitzStatement)
    (hdesc : Box218ConeRadialDescentStatement') (huniq : Box218ConeRadialZeroUniqueStatement')
    (hdil : Box218ConeDilationStatement) (hcone : Box218ConeOfDilationStatement)
    (hmink : Box218MinkowskiStatement) : Box218ConeOrPositiveStatement :=
  box218ConeOrPositive_of_children hnonneg
    (box218ConeOfScalarZero_of_codimChildren hnonneg hpot hlip hdesc huniq hdil hcone hmink)

end RicciFlow.Bamler.Structure
