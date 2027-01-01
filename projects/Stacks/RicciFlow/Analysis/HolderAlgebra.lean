/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Basic

/-! # Products, interpolation and composition of Hölder seminorms

Let `X` be a metric space and `0 ≤ r`. The `r`-Hölder seminorm of `f : X → Y` is
`[f]_r = sup_{x ≠ y} d(f x, f y) / d(x, y)^r`, a value in `[0, ∞]`. In Mathlib this is the
extended seminorm `eHolderNorm r f`, the infimum of the constants `C` with `HolderWith C r f`
(and `∞` if there is none). It is finite exactly when `MemHolder r f` holds, that is, when
`f` is `r`-Hölder with some constant.
The real-valued version is `nnHolderNorm r f`, defined as `(eHolderNorm r f).toNNReal`.
When `MemHolder r f` holds, it is the least Hölder constant. Otherwise it is `0`, because
`ENNReal.toNNReal` sends `∞` to `0`. For example, `x ↦ x²` on `ℝ` is not Lipschitz, so its
`eHolderNorm 1` is `∞`, while its `nnHolderNorm 1` is `0`. This is why the bounds on
`nnHolderNorm` below assume `MemHolder` for the functions involved.
We write `‖f‖_∞ ≤ A` for the pointwise bound `∀ x, ‖f x‖₊ ≤ A`.

This file proves the algebra of Hölder seminorms used in every Schauder argument of the
Differential Geometry Stacks Project (ricciflow.org: `starting-and-continuing-flow`,
sections *Parabolic Schauder estimate* and *Freezing coefficients*; `bundle-schauder`,
sections *Interpolation* and *Absorb leading*; `parabolic-systems`, section
*Parabolic Schauder estimate*).

* Product rule (`nnHolderNorm_mul_le`): for bounded Hölder `f, g` with values in a normed
  ring, `[f g]_r ≤ ‖f‖_∞ [g]_r + [f]_r ‖g‖_∞`. The same bound holds for `f • g` with `f`
  scalar and `g` vector valued (`holderWith_smul`).
* Interpolation (`nnHolderNorm_le_interpolate`): for `α ≤ β` and `‖f‖_∞ ≤ M`,
  `[f]_α ≤ 2^{1-α/β} M^{1-α/β} [f]_β^{α/β}`.
* Lipschitz functions are `β`-Hölder on bounded sets for `β ≤ 1`
  (`holderOnWith_of_lipschitzOnWith`).
* Composition (`nnHolderNorm_comp_le`): `[g ∘ f]_{s r} ≤ [g]_s [f]_r^s`.

The interpolation is Mathlib's `HolderWith.interpolate` applied to the `β`-Hölder bound and
the `0`-Hölder bound `d(f x, f y) ≤ 2M`; the composition bound is `HolderWith.comp`.
-/

namespace RicciFlow.Analysis.HolderAlgebra

open scoped NNReal ENNReal

/-- **Product rule for Hölder constants.** Let `f, g : X → 𝕜` take values in a seminormed
ring. If `f` is `(C_f, r)`-Hölder and `g` is `(C_g, r)`-Hölder, and `‖f‖ ≤ A`, `‖g‖ ≤ B`
pointwise, then `f g` is `(A C_g + C_f B, r)`-Hölder. The proof writes
`f(x)g(x) - f(y)g(y) = f(x)(g(x) - g(y)) + (f(x) - f(y))g(y)`; the bound `A` controls the
first factor `f(x)` and `B` controls the last factor `g(y)`. Boundedness cannot be
dropped: `x ↦ x` is Lipschitz on `ℝ` but `x ↦ x²` is not. -/
theorem holderWith_mul {X : Type*} [PseudoEMetricSpace X] {𝕜 : Type*} [SeminormedRing 𝕜]
    {f g : X → 𝕜} {r Cf Cg A B : ℝ≥0} (hf : HolderWith Cf r f) (hg : HolderWith Cg r g)
    (hA : ∀ x, ‖f x‖₊ ≤ A) (hB : ∀ x, ‖g x‖₊ ≤ B) :
    HolderWith (A * Cg + Cf * B) r (f * g) := by
  intro x y
  have key : edist ((f * g) x) ((f * g) y) ≤
      (A : ℝ≥0∞) * edist (g x) (g y) + edist (f x) (f y) * B := by
    simp only [Pi.mul_apply, edist_nndist, nndist_eq_nnnorm_sub]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    calc ‖f x * g x - f y * g y‖₊ = ‖f x * (g x - g y) + (f x - f y) * g y‖₊ := by
          congr 1; noncomm_ring
      _ ≤ ‖f x * (g x - g y)‖₊ + ‖(f x - f y) * g y‖₊ := nnnorm_add_le _ _
      _ ≤ ‖f x‖₊ * ‖g x - g y‖₊ + ‖f x - f y‖₊ * ‖g y‖₊ :=
          add_le_add (nnnorm_mul_le _ _) (nnnorm_mul_le _ _)
      _ ≤ A * ‖g x - g y‖₊ + ‖f x - f y‖₊ * B := by gcongr; exacts [hA x, hB y]
  calc _ ≤ _ := key
    _ ≤ (A : ℝ≥0∞) * (Cg * edist x y ^ (r : ℝ)) + (Cf * edist x y ^ (r : ℝ)) * B := by
        gcongr; exacts [hg x y, hf x y]
    _ = _ := by push_cast; ring

/-- **Product rule for a scalar times a vector.** Let `f : X → 𝕜` be scalar valued and
`g : X → E` vector valued, with `‖c • v‖ ≤ ‖c‖ ‖v‖`. If `f` is `(C_f, r)`-Hölder,
`g` is `(C_g, r)`-Hölder, `‖f‖ ≤ A` and `‖g‖ ≤ B` pointwise, then `f • g` is
`(A C_g + C_f B, r)`-Hölder. This is the form used for a Hölder coefficient multiplying
a Hölder tensor field. The proof is the same splitting as in `holderWith_mul`. -/
theorem holderWith_smul {X : Type*} [PseudoEMetricSpace X] {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : X → 𝕜} {g : X → E} {r Cf Cg A B : ℝ≥0} (hf : HolderWith Cf r f)
    (hg : HolderWith Cg r g) (hA : ∀ x, ‖f x‖₊ ≤ A) (hB : ∀ x, ‖g x‖₊ ≤ B) :
    HolderWith (A * Cg + Cf * B) r (f • g) := by
  intro x y
  have key : edist ((f • g) x) ((f • g) y) ≤
      (A : ℝ≥0∞) * edist (g x) (g y) + edist (f x) (f y) * B := by
    simp only [Pi.smul_apply', edist_nndist, nndist_eq_nnnorm_sub]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    calc ‖f x • g x - f y • g y‖₊ = ‖f x • (g x - g y) + (f x - f y) • g y‖₊ := by
          congr 1; rw [smul_sub, sub_smul]; abel
      _ ≤ ‖f x • (g x - g y)‖₊ + ‖(f x - f y) • g y‖₊ := nnnorm_add_le _ _
      _ ≤ ‖f x‖₊ * ‖g x - g y‖₊ + ‖f x - f y‖₊ * ‖g y‖₊ :=
          add_le_add (nnnorm_smul_le _ _) (nnnorm_smul_le _ _)
      _ ≤ A * ‖g x - g y‖₊ + ‖f x - f y‖₊ * B := by gcongr; exacts [hA x, hB y]
  calc _ ≤ _ := key
    _ ≤ (A : ℝ≥0∞) * (Cg * edist x y ^ (r : ℝ)) + (Cf * edist x y ^ (r : ℝ)) * B := by
        gcongr; exacts [hg x y, hf x y]
    _ = _ := by push_cast; ring

/-- **Bounded Hölder functions form an algebra.** If `f, g : X → 𝕜` are `r`-Hölder and
bounded by `A` and `B`, then `f g` is `r`-Hölder (by `holderWith_mul`). -/
theorem memHolder_mul {X : Type*} [MetricSpace X] {𝕜 : Type*} [NormedRing 𝕜] {r A B : ℝ≥0}
    {f g : X → 𝕜} (hf : MemHolder r f) (hg : MemHolder r g) (hA : ∀ x, ‖f x‖₊ ≤ A)
    (hB : ∀ x, ‖g x‖₊ ≤ B) : MemHolder r (f * g) :=
  (holderWith_mul hf.holderWith hg.holderWith hA hB).memHolder

/-- **Product rule for Hölder seminorms.** For `f, g : X → 𝕜` in a normed ring, both
`r`-Hölder, with `‖f‖_∞ ≤ A` and `‖g‖_∞ ≤ B`,
`[f g]_r ≤ A [g]_r + [f]_r B`.
Here `[·]_r = nnHolderNorm r ·` is the least `r`-Hölder constant. The hypotheses
`MemHolder` make `[f]_r` and `[g]_r` genuine Hölder constants (`MemHolder.holderWith`);
the bounds `A`, `B` are used as in `holderWith_mul`. -/
theorem nnHolderNorm_mul_le {X : Type*} [MetricSpace X] {𝕜 : Type*} [NormedRing 𝕜]
    {r A B : ℝ≥0} {f g : X → 𝕜} (hf : MemHolder r f) (hg : MemHolder r g)
    (hA : ∀ x, ‖f x‖₊ ≤ A) (hB : ∀ x, ‖g x‖₊ ≤ B) :
    nnHolderNorm r (f * g) ≤ A * nnHolderNorm r g + nnHolderNorm r f * B :=
  (holderWith_mul hf.holderWith hg.holderWith hA hB).nnholderNorm_le

/-- **Interpolation of Hölder constants against the oscillation.** Let `α ≤ β`. If `f` is
`(C, β)`-Hölder and its oscillation is bounded, `d(f x, f y) ≤ D`, then `f` is
`(C^{α/β} D^{1-α/β}, α)`-Hölder. Indeed
`d(f x, f y) = d^{α/β} d^{1-α/β} ≤ (C d(x,y)^β)^{α/β} D^{1-α/β}`.
When `β = 0` also `α = 0`, the exponent `α/β` is `0` in Lean, and the claim is the
oscillation bound itself. -/
theorem holderWith_interpolate {X : Type*} [PseudoEMetricSpace X] {Y : Type*}
    [PseudoEMetricSpace Y] {f : X → Y} {C D α β : ℝ≥0} (hαβ : α ≤ β)
    (hf : HolderWith C β f) (hD : ∀ x y, edist (f x) (f y) ≤ D) :
    HolderWith (C ^ ((α : ℝ) / β) * D ^ (1 - (α : ℝ) / β)) α f := by
  have h0 : HolderWith D 0 f := fun x y => by simpa using hD x y
  rcases eq_zero_or_pos β with rfl | hβ
  · obtain rfl : α = 0 := le_antisymm hαβ zero_le
    simpa using h0
  have hβ' : (0 : ℝ) < β := hβ
  have hαβ' : (α : ℝ) ≤ β := hαβ
  let θ₁ : ℝ≥0 := ⟨(α : ℝ) / β, by positivity⟩
  let θ₂ : ℝ≥0 := ⟨1 - (α : ℝ) / β, sub_nonneg.2 (div_le_one_of_le₀ hαβ' hβ'.le)⟩
  have hθ₁ : (θ₁ : ℝ) = α / β := rfl
  have hθ₂ : (θ₂ : ℝ) = 1 - α / β := rfl
  have hθ : θ₁ + θ₂ = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_add, hθ₁, hθ₂, NNReal.coe_one]
    ring
  have hθt : β * θ₁ + 0 * θ₂ = α := by
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hθ₁, NNReal.coe_zero, zero_mul,
      add_zero]
    field_simp
  have := hf.interpolate h0 hθ
  rw [hθt] at this
  exact this

/-- A function bounded by `M` in norm has oscillation at most `2M`:
`d(f x, f y) = ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ ≤ 2M`. -/
theorem edist_le_two_mul {X : Type*} {Y : Type*} [SeminormedAddCommGroup Y] {f : X → Y}
    {M : ℝ≥0} (hM : ∀ x, ‖f x‖₊ ≤ M) (x y : X) :
    edist (f x) (f y) ≤ ((2 * M : ℝ≥0) : ℝ≥0∞) := by
  rw [edist_nndist, nndist_eq_nnnorm_sub, ENNReal.coe_le_coe, two_mul]
  exact (nnnorm_sub_le _ _).trans (add_le_add (hM x) (hM y))

/-- A bounded `β`-Hölder function is `α`-Hölder for every `α ≤ β`, on any metric space.
Unlike `MemHolder.of_le`, the space `X` need not be bounded: boundedness of `f` is used
instead, through `holderWith_interpolate`. -/
theorem memHolder_of_le_of_bounded {X : Type*} [MetricSpace X] {Y : Type*}
    [NormedAddCommGroup Y] {α β M : ℝ≥0} {f : X → Y} (hαβ : α ≤ β) (hf : MemHolder β f)
    (hM : ∀ x, ‖f x‖₊ ≤ M) : MemHolder α f :=
  (holderWith_interpolate hαβ hf.holderWith (edist_le_two_mul hM)).memHolder

/-- **Interpolation inequality for Hölder seminorms.** Let `α ≤ β`, let `f : X → Y` be
`β`-Hölder with values in a normed group, and let `‖f‖_∞ ≤ M`. Then
`[f]_α ≤ 2^{1-α/β} M^{1-α/β} [f]_β^{α/β}`.
The factor `2M` bounds the oscillation of `f` (`edist_le_two_mul`); the exponents come from
writing `α = (α/β) β + (1 - α/β) 0` (`holderWith_interpolate`). For `0 < α < β` this is the
interpolation `[f]_α ≤ C ‖f‖_∞^{1-θ} [f]_β^θ`, `θ = α/β`, used to absorb intermediate
Hölder norms in Schauder estimates. -/
theorem nnHolderNorm_le_interpolate {X : Type*} [MetricSpace X] {Y : Type*}
    [NormedAddCommGroup Y] {α β M : ℝ≥0} {f : X → Y} (hαβ : α ≤ β) (hf : MemHolder β f)
    (hM : ∀ x, ‖f x‖₊ ≤ M) :
    nnHolderNorm α f ≤
      2 ^ (1 - (α : ℝ) / β) * M ^ (1 - (α : ℝ) / β) * nnHolderNorm β f ^ ((α : ℝ) / β) := by
  have h := (holderWith_interpolate hαβ hf.holderWith (edist_le_two_mul hM)).nnholderNorm_le
  rw [NNReal.mul_rpow] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Lipschitz functions are Hölder on bounded sets.** If `f` is `K`-Lipschitz on `s`,
the diameter bound `d(x, y) ≤ D` holds on `s`, and `β ≤ 1`, then `f` is
`(K D^{1-β}, β)`-Hölder on `s`: `d(f x, f y) ≤ K d(x,y) = K d(x,y)^{1-β} d(x,y)^β`.
The condition `β ≤ 1` is needed: `x ↦ x` is not `2`-Hölder on `[0, 1]`. -/
theorem holderOnWith_of_lipschitzOnWith {X : Type*} [PseudoEMetricSpace X] {Y : Type*}
    [PseudoEMetricSpace Y] {K D β : ℝ≥0} {f : X → Y} {s : Set X} (hβ : β ≤ 1)
    (hf : LipschitzOnWith K f s) (hD : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D) :
    HolderOnWith (K * D ^ (1 - (β : ℝ))) β f s := by
  have := (holderOnWith_one.2 hf).of_le hD hβ
  rwa [NNReal.coe_one] at this

/-- **Composition of Hölder functions.** If `f : X → Y` is `r`-Hölder and `g : Y → Z` is
`s`-Hölder, then `g ∘ f` is `s r`-Hölder with `[g ∘ f]_{s r} ≤ [g]_s [f]_r^s`, since
`d(g(f x), g(f y)) ≤ [g]_s d(f x, f y)^s ≤ [g]_s [f]_r^s d(x, y)^{s r}`.
With `s = 1` this bounds a Lipschitz function of a Hölder function. -/
theorem nnHolderNorm_comp_le {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y]
    {Z : Type*} [EMetricSpace Z] {r s : ℝ≥0} {f : X → Y} {g : Y → Z} (hf : MemHolder r f)
    (hg : MemHolder s g) :
    nnHolderNorm (s * r) (g ∘ f) ≤ nnHolderNorm s g * nnHolderNorm r f ^ (s : ℝ) :=
  (hg.holderWith.comp hf.holderWith).nnholderNorm_le

end RicciFlow.Analysis.HolderAlgebra
