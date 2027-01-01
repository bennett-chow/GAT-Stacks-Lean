/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeOfDilationSplit
import RicciFlow.Bamler.Structure.HomothetyFlowVolumeSplit

/-! # Box 2.18, child (Co-3a) `Box218RegularConeCosineLawStatement`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, behind l.770 (Cheeger–Colding:
`∇²(r²/2) = g` gives a cone). (Co-3a) is frozen in `Box218ConeOfDilationSplit.lean`: for a
singular space `X` with regular part `(ℛ_X, g_X)`, `∇²f = g_X / 2`, `f = c + d(x₀, ·)² / 4` on
`ℛ_X` and a dilation family `δ` about `x₀`, the sphere cosine law
`d(y, δ_λ z)² = (1 - λ)² + λ d(y, z)²` holds for `y, z ∈ S ∩ ℛ_X`, `S = {d(x₀, ·) = 1}`.

*Truth check.* Clause 3 (`edist_eq`) says `d|_{ℛ_X}` is the length metric `d_g` of `(ℛ_X, g_X)`:
every competitor curve for `d(y, δ_λ z)` may be taken inside `ℛ_X`, and `δ` preserves `ℛ_X`.
So the singular set does not enter either inequality below, and no codimension or Minkowski
input is needed: the lower bound ranges over curves in `ℛ_X` (through `x₀` they have length
`≥ 1 + λ`), and the upper bound is realised by curves `u ↦ δ_{λ(u)} σ(u)` with `σ` in
`Σ = S ∩ ℛ_X`, which stay in `ℛ_X`.

*Split.* With `θ(y, z) = min(π, d_Σ(y, z))`, `d_Σ` the intrinsic distance of `Σ`
(`regularSphereAngle`):
* (Cl-1) `Box218RegularPotentialEikonalStatement`: `|∇f|² = f - c` (so `|∇ρ| = 1`, `ρ = d(x₀, ·)`);
* (Cl-2) `Box218RegularRayFlowStatement`: the flow of `W = -2∇f` is complete on `ℛ_X` and is the
  contraction `δ_{e^{-τ}}` (the ray identification);
* (Cl-3a) `Box218RegularConeLowerStatement`, (Cl-3b) `Box218RegularConeUpperStatement`: the two
  inequalities of the cone formula `d(y, δ_t z)² = 1 + t² - 2 t cos θ(y, z)` (warped product
  `dρ² + ρ² g_Σ` along the homothety flow, then Burago–Burago–Ivanov Prop. 3.6.17);
* (Cl-4) the planar algebra from the cone formula to (CL) (proved here,
  `coneSphereCosineLaw_of_angle`).

Glue: `box218RegularConeCosineLaw_of_children`; and (R6b) over the leaves,
`box218ConeOfDilation_of_regularChildren`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The intrinsic angle on the regular unit sphere -/

/-- **The intrinsic extended distance of `Σ = S ∩ ℛ_X`**, measured with `d`: the infimum of the
`d`-lengths (`eVariationOn`) of curves `[0, 1] → X`, continuous on `[0, 1]`, from `y` to `z`,
staying in `range ι` at distance `1` from `x₀` (`⊤` if there is none). -/
def regularSphereEDist {X R : Type} [MetricSpace X] (ι : R → X) (x₀ y z : X) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (_ : ContinuousOn γ (Icc 0 1)) (_ : γ 0 = y) (_ : γ 1 = z)
    (_ : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ range ι ∧ dist x₀ (γ u) = 1), eVariationOn γ (Icc 0 1)

/-- **The cone angle** `θ(y, z) = min(π, d_Σ(y, z)) ∈ [0, π]` on the regular unit sphere. -/
def regularSphereAngle {X R : Type} [MetricSpace X] (ι : R → X) (x₀ y z : X) : ℝ :=
  (min (regularSphereEDist ι x₀ y z) (ENNReal.ofReal Real.pi)).toReal

/-! ## (Cl-4) The planar cosine-law algebra (proved) -/

/-- **(Cl-4)** If `d(y, δ_t z)² = 1 + t² - 2 t cos θ(y, z)` for all `t > 0` (the Euclidean cone
formula over the unit sphere, base point at radius `1`), then the sphere cosine law (CL) holds:
at `t = 1` (`δ_1 = id`) `d(y, z)² = 2 - 2 cos θ`, and
`1 + λ² - 2 λ cos θ = (1 - λ)² + λ (2 - 2 cos θ)`. -/
theorem coneSphereCosineLaw_of_angle {X : Type} [MetricSpace X] {A : Set X} {x₀ : X}
    {δ : ℝ → X → X} (θ : X → X → ℝ)
    (h : ∀ y ∈ A, ∀ z ∈ A, dist x₀ y = 1 → dist x₀ z = 1 → ∀ t : ℝ, 0 < t →
      dist y (δ t z) ^ 2 = 1 + t ^ 2 - 2 * t * Real.cos (θ y z))
    (h1 : ∀ x : X, δ 1 x = x) : ConeSphereCosineLaw A x₀ δ := by
  intro y hy z hz hy1 hz1 lam hlam
  have e1 := h y hy z hz hy1 hz1 1 one_pos
  rw [h1] at e1
  rw [h y hy z hz hy1 hz1 lam hlam, e1]
  ring

/-! ## Children -/

/-- **Child (Cl-1): the eikonal identity `|∇f|² = f - c`.** For a singular space `X` with
`∇²f = g_X / 2` and `f = c + d(x₀, ·)² / 4` on `ℛ_X`: `g_X(∇f, ∇f) = f - c` on `ℛ_X`
(equivalently `|∇ρ| = 1` where `ρ = d(x₀, ·) > 0`).
*Why true (no Rademacher):* `d|∇f|² = 2∇²f(∇f, ·) = df`, so `|∇f|² - f` is locally constant;
`ℛ_X` is connected (clause 3: `d_g = d < ∞`), so `|∇f|² = f + C`. `C ≥ -c`: `|∇f|² ≥ 0` and
`inf f = c`, as `d(x₀, ι a)` takes arbitrarily small values (`DenseRange ι`). `C ≤ -c`: `ρ` is
`1`-Lipschitz for `d = d_g` (clause 3), so `|dρ| ≤ 1` where `ρ = 2√(f - c) > 0` is smooth,
i.e. `|∇f| = (ρ/2)|∇ρ| ≤ √(f - c)`; such points exist when `ℛ_X ≠ ∅` (`ι` injective, `n ≥ 1`).
*Model:* `ℝⁿ`, `f = |x|²/4`, `|∇f|² = |x|²/4`. *Size:* 150–250 lines; split into (Cl-1a)
`|∇f|² - f` locally constant + connectedness, (Cl-1b) `|dρ| ≤ 1` from the `1`-Lipschitz bound
(chart comparison of `d_g` with `g`), (Cl-1c) the two constants. -/
def Box218RegularPotentialEikonalStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    ∀ a : reg.R, reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) = f a - c

/-- **Child (Cl-2): the ray identification.** Under the hypotheses of (Co-3a) and (Cl-1), the
homothety flow `Φ_τ` of `W = -2∇f` (`homothetyFlowMap`) is defined on all of `ℛ_X` for every
`τ ≥ 0`, and `ι(Φ_τ a) = δ_{e^{-τ}}(ι a)`.
*Why true:* along `W`, `(f - c)' = -2|∇f|² = -2(f - c)` (Cl-1), so `ρ` scales by `e^{-τ}` and the
flow line has speed `|W| = ρ`. The `δ`-curve `γ(λ) = ι⁻¹ δ_λ(ι a)`, `λ ∈ [e^{-τ}, 1]`, lies in
`ℛ_X` (`δ` preserves `range ι`), is `d = d_g`-Lipschitz with metric speed `ρ(a)` and
`ρ(γ(λ)) = λ ρ(a)` ((Co-1)). At a.e. `λ` (Rademacher in charts) `|γ'| ≤ ρ(a) = dρ(γ')`, and
`|∇ρ| = 1` forces `γ' = ρ(a)∇ρ = -W(γ)/λ`, i.e. `τ ↦ γ(e^{-τ})` solves `W` a.e.; by
uniqueness for absolutely continuous solutions (Grönwall in charts) it is the flow line, which
therefore exists on `[0, τ]`. At `ρ(a) = 0`: `∇f(a) = 0`, the constant curve, `δ_λ x₀ = x₀`.
*Model:* `ℝⁿ`, `W = -x`, `Φ_τ x = e^{-τ} x`. *Size:* 200–400 lines. -/
def Box218RegularRayFlowStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    IsConeDilationFamily reg.ι x₀ δ →
    (∀ a : reg.R, reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) = f a - c) →
    ∀ (a : reg.R) (τ : ℝ), 0 ≤ τ →
      a ∈ homothetyFlowDomain reg.g f τ ∧
        reg.ι (homothetyFlowMap reg.g f τ a) = δ (Real.exp (-τ)) (reg.ι a)

/-- **Child (Cl-3a): the lower cone bound on regular points.** Under the hypotheses of (Co-3a),
(Cl-1) and (Cl-2), for `y, z ∈ Σ = S ∩ ℛ_X` and `t > 0`:
`1 + t² - 2 t cos θ(y, z) ≤ d(y, δ_t z)²`, `θ = min(π, d_Σ)` (`regularSphereAngle`).
*Why true:* `d(y, δ_t z) = d_g` is an infimum of lengths of curves `κ` in `ℛ_X` (clause 3). If
`κ` meets `x₀` its length is `≥ 1 + t`, and `(1 + t)² ≥` the right side. Otherwise write
`κ = δ_{ρ(κ)} σ` with `σ = δ_{1/ρ(κ)} κ` in `Σ` ((Co-1); continuous as `δ` is jointly continuous).
By (Cl-2) and (Hv-2) (`Φ_τ^* g = e^{-2τ} g`) with the Gauss lemma (`∇ρ ⊥ Σ`, `|∇ρ| = 1`),
`g = dρ² + ρ² g_Σ` along `(ρ, σ)`, so `L(κ) ≥ ∫ √(ρ'² + ρ² |σ'|²)`, the length of the planar
curve with polar coordinates `(ρ, ∫|σ'|)`, which is `≥` the planar distance from `(1, 0)` to
`(t, min(π, L(σ)))`, and `L(σ) ≥ d_Σ(y, z)` (BBI 3.6.17, lower half).
*Size:* 250–400 lines; split next into the warped-product length inequality and the planar step. -/
def Box218RegularConeLowerStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    IsConeDilationFamily reg.ι x₀ δ →
    (∀ a : reg.R, reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) = f a - c) →
    (∀ (a : reg.R) (τ : ℝ), 0 ≤ τ →
      a ∈ homothetyFlowDomain reg.g f τ ∧
        reg.ι (homothetyFlowMap reg.g f τ a) = δ (Real.exp (-τ)) (reg.ι a)) →
    ∀ y ∈ range reg.ι, ∀ z ∈ range reg.ι, dist x₀ y = 1 → dist x₀ z = 1 → ∀ t : ℝ, 0 < t →
      1 + t ^ 2 - 2 * t * Real.cos (regularSphereAngle reg.ι x₀ y z) ≤ dist y (δ t z) ^ 2

/-- **Child (Cl-3b): the upper cone bound on regular points.** Under the hypotheses of (Co-3a),
(Cl-1) and (Cl-2), for `y, z ∈ Σ` and `t > 0`:
`d(y, δ_t z)² ≤ 1 + t² - 2 t cos θ(y, z)`.
*Why true:* if `d_Σ(y, z) ≥ π` the right side is `(1 + t)² ≥ d(y, δ_t z)²` (triangle inequality
through `x₀`, (Co-1)). Otherwise take `σ` in `Σ` from `y` to `z` with `L(σ) < π`, parametrised
by arclength, and the planar segment from `(1, 0)` to `(t, L(σ))` in polar coordinates
`(λ(u), φ(u))`; the curve `u ↦ δ_{λ(u)} σ(φ(u))` lies in `ℛ_X` (`δ` preserves `range ι`) and,
by the warped-product form `dρ² + ρ² g_Σ` ((Cl-2), (Hv-2)), has length the segment length
`√(1 + t² - 2 t cos L(σ))`; let `L(σ) ↓ d_Σ(y, z)` (BBI 3.6.17, upper half).
*Size:* 200–350 lines. -/
def Box218RegularConeUpperStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type) [MetricSpace X] (reg : SingularSpaceData n X)
    (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
    IsConeDilationFamily reg.ι x₀ δ →
    (∀ a : reg.R, reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) = f a - c) →
    (∀ (a : reg.R) (τ : ℝ), 0 ≤ τ →
      a ∈ homothetyFlowDomain reg.g f τ ∧
        reg.ι (homothetyFlowMap reg.g f τ a) = δ (Real.exp (-τ)) (reg.ι a)) →
    ∀ y ∈ range reg.ι, ∀ z ∈ range reg.ι, dist x₀ y = 1 → dist x₀ z = 1 → ∀ t : ℝ, 0 < t →
      dist y (δ t z) ^ 2 ≤ 1 + t ^ 2 - 2 * t * Real.cos (regularSphereAngle reg.ι x₀ y z)

/-! ## Glue -/

/-- **(Co-3a) `Box218RegularConeCosineLawStatement`** over (Cl-1), (Cl-2), (Cl-3a), (Cl-3b);
(Cl-4) is `coneSphereCosineLaw_of_angle`. -/
theorem box218RegularConeCosineLaw_of_children (heik : Box218RegularPotentialEikonalStatement)
    (hray : Box218RegularRayFlowStatement) (hlow : Box218RegularConeLowerStatement)
    (hup : Box218RegularConeUpperStatement) : Box218RegularConeCosineLawStatement := by
  intro n _ X _ reg f x₀ c δ hhess hf hδ
  have he := heik X reg f x₀ c hhess hf
  have hr := hray X reg f x₀ c δ hhess hf hδ he
  refine coneSphereCosineLaw_of_angle (regularSphereAngle reg.ι x₀)
    (fun y hy z hz hy1 hz1 t ht => ?_) hδ.2.2.1
  exact le_antisymm (hup X reg f x₀ c δ hhess hf hδ he hr y hy z hz hy1 hz1 t ht)
    (hlow X reg f x₀ c δ hhess hf hδ he hr y hy z hz hy1 hz1 t ht)

/-- **(R6b) `Box218ConeOfDilationStatement`** over (Co-2a), (Co-2b) and the leaves (Cl-1),
(Cl-2), (Cl-3a), (Cl-3b) of (Co-3a). -/
theorem box218ConeOfDilation_of_regularChildren (htri : ConeSphereAngleTriangleStatement)
    (hiso : ConeOfSphereCosineLawAngleStatement) (heik : Box218RegularPotentialEikonalStatement)
    (hray : Box218RegularRayFlowStatement) (hlow : Box218RegularConeLowerStatement)
    (hup : Box218RegularConeUpperStatement) : Box218ConeOfDilationStatement :=
  box218ConeOfDilation_of_openChildren htri hiso
    (box218RegularConeCosineLaw_of_children heik hray hlow hup)

end RicciFlow.Bamler.Structure
