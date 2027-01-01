/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The bracket test for integrability of an almost complex structure

Source: Differential Geometry Stacks Project, complex geometry, foundations,
`integrability.html` (sections `#nijenhuis-formula`, `#bracket-calculation`,
`#nijenhuis-tensoriality`, `#involutivity`, `#example`, `#adapted-coordinate-answer`).

Let `V` be a real vector space and `J : V → V` a real linear map with `J² = -1`. The page
proves that the `(0,1)`-vectors `X + i J X` are closed under the complexified bracket exactly
when the Nijenhuis tensor
`N_J(X, Y) = [J X, J Y] - [X, Y] - J [J X, Y] - J [X, J Y]` vanishes.
The decisive step is linear algebra:
`P^{1,0} [X + i J X, Y + i J Y] = - P^{1,0} N_J(X, Y)`, together with the fact that
`P^{1,0}` is injective on real vectors.

**Model of the complexification.** We write a complex vector `1 ⊗ u + i ⊗ v` of `ℂ ⊗[ℝ] V`
as the pair `(u, v) : V × V`. Multiplication by `i` is `iMul (u, v) = (-v, u)`, the
complex-linear extension of `J` is `complexJ J (u, v) = (J u, J v)`, and
`P^{1,0} W = (W - i J W) / 2`, `P^{0,1} W = (W + i J W) / 2`.
This pair model corresponds to the tensor model `ℂ ⊗[ℝ] V` of the linear complex structure
module (`LinearComplexStructure.lean`, the related development) through `(u, v) ↔ 1 ⊗ u + i ⊗ v`; that
bridge is not proved here and is left until that module is merged.

**The bracket.** The linear results hold for every real bilinear map `β : V × V → V`, extended
complex-bilinearly. On a manifold one takes `V` the real vector fields, `J` the almost complex
structure acting on them and `β` the Lie bracket, which is real bilinear; that specialization
(and the tensoriality of `N_J`) is not formalized here.

**The example on `ℂ²`.** In the formal Wirtinger calculus the four symbols
`z₁, z̄₁, z₂, z̄₂` are independent variables, here `X 0, X 1, X 2, X 3` of
`MvPolynomial (Fin 4) ℂ`, and `∂_{z₁}, ∂_{z̄₁}, ∂_{z₂}, ∂_{z̄₂}` are the partial derivatives
`pderiv 0, …, pderiv 3`. Vector fields are derivations of this ring. With
`W₁ = ∂_{z̄₁}` and `W₂ = ∂_{z̄₂} + z̄₁ ∂_{z₁}` we prove `[W₁, W₂] = ∂_{z₁}`, and with the
`(1,0)`-form `η = dz₁ - z̄₁ dz̄₂` (so `η(D) = D z₁ - z̄₁ D z̄₂`) we prove `η(W₁) = η(W₂) = 0`
and `dη(W₁, W₂) = -1`, so the span of `W₁, W₂` is not involutive. Replacing the coefficient
`z̄₁` by `z₁` gives commuting fields. The identification of these formal derivatives with
Wirtinger derivatives of functions on `ℂ²` is not proved here.
-/

noncomputable section

namespace RicciFlow.Complex.NijenhuisBracket

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Multiplication by `i` on the pair model of the complexification:
`i (u + i v) = -v + i u`, so `iMul (u, v) = (-v, u)`. -/
def iMul (W : V × V) : V × V := (-W.2, W.1)

/-- The complex-linear extension of a real linear map `J`:
`J (u + i v) = J u + i J v`, so `complexJ J (u, v) = (J u, J v)`. -/
def complexJ (J : V →ₗ[ℝ] V) (W : V × V) : V × V := (J W.1, J W.2)

/-- The projection `P^{1,0} W = (W - i J W) / 2` onto the `+i`-eigenspace of `J`
(the `(1,0)`-vectors). The factor `1/2` makes it idempotent when `J² = -1`. -/
def proj10 (J : V →ₗ[ℝ] V) (W : V × V) : V × V := (1 / 2 : ℝ) • (W - iMul (complexJ J W))

/-- The projection `P^{0,1} W = (W + i J W) / 2` onto the `-i`-eigenspace of `J`
(the `(0,1)`-vectors). -/
def proj01 (J : V →ₗ[ℝ] V) (W : V × V) : V × V := (1 / 2 : ℝ) • (W + iMul (complexJ J W))

/-- The complex-bilinear extension of a real bilinear map `β`:
`β (u₁ + i v₁, u₂ + i v₂) = β u₁ u₂ - β v₁ v₂ + i (β v₁ u₂ + β u₁ v₂)`. -/
def complexifyBilin (β : V →ₗ[ℝ] V →ₗ[ℝ] V) (W₁ W₂ : V × V) : V × V :=
  (β W₁.1 W₂.1 - β W₁.2 W₂.2, β W₁.2 W₂.1 + β W₁.1 W₂.2)

/-- The Nijenhuis expression of `J` built from a bilinear map `β`:
`N(X, Y) = β (J X) (J Y) - β X Y - J (β (J X) Y) - J (β X (J Y))`.
When `β` is the Lie bracket of vector fields this is the Nijenhuis tensor `N_J` with the sign
convention of the source page. -/
def nijenhuis (J : V →ₗ[ℝ] V) (β : V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y : V) : V :=
  β (J X) (J Y) - β X Y - J (β (J X) Y) - J (β X (J Y))

/-- Explicit formula: `P^{1,0} (A + i B) = ((A + J B) + i (B - J A)) / 2`.
No hypothesis on `J` is needed. -/
theorem proj10_apply (J : V →ₗ[ℝ] V) (A B : V) :
    proj10 J (A, B) = (1 / 2 : ℝ) • (A + J B, B - J A) := by
  simp only [proj10, iMul, complexJ]
  congr 1
  ext <;> simp [sub_eq_add_neg]

/-- Explicit formula: `P^{0,1} (A + i B) = ((A - J B) + i (B + J A)) / 2`. -/
private theorem proj01_apply (J : V →ₗ[ℝ] V) (A B : V) :
    proj01 J (A, B) = (1 / 2 : ℝ) • (A - J B, B + J A) := by
  simp only [proj01, iMul, complexJ]
  congr 1
  ext <;> simp [sub_eq_add_neg]

/-- Every complex vector splits as its `(1,0)` part plus its `(0,1)` part:
`P^{1,0} W + P^{0,1} W = W`. No hypothesis on `J` is needed. -/
theorem proj10_add_proj01 (J : V →ₗ[ℝ] V) (W : V × V) : proj10 J W + proj01 J W = W := by
  obtain ⟨u, v⟩ := W
  rw [proj10_apply, proj01_apply]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module

/-- `P^{1,0}` is idempotent. Uses `J² = -1`. -/
theorem proj10_proj10 {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    proj10 J (proj10 J W) = proj10 J W := by
  obtain ⟨u, v⟩ := W
  rw [proj10_apply, Prod.smul_mk, proj10_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, map_sub, hJ] <;> module

/-- `P^{0,1}` is idempotent. Uses `J² = -1`. -/
theorem proj01_proj01 {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    proj01 J (proj01 J W) = proj01 J W := by
  obtain ⟨u, v⟩ := W
  rw [proj01_apply, Prod.smul_mk, proj01_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, map_sub, hJ] <;> module

/-- A `(1,0)`-vector has no `(0,1)` part: `P^{0,1} P^{1,0} = 0`. Uses `J² = -1`. -/
theorem proj01_proj10 {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    proj01 J (proj10 J W) = 0 := by
  obtain ⟨u, v⟩ := W
  rw [proj10_apply, Prod.smul_mk, proj01_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, map_sub, hJ,
    Prod.fst_zero, Prod.snd_zero] <;> module

/-- A `(0,1)`-vector has no `(1,0)` part: `P^{1,0} P^{0,1} = 0`. Uses `J² = -1`. -/
theorem proj10_proj01 {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    proj10 J (proj01 J W) = 0 := by
  obtain ⟨u, v⟩ := W
  rw [proj01_apply, Prod.smul_mk, proj10_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, map_sub, hJ,
    Prod.fst_zero, Prod.snd_zero] <;> module

/-- The image of `P^{1,0}` has type `(1,0)`: `J` acts on it as multiplication by `i`.
Uses `J² = -1`. -/
theorem complexJ_proj10 {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    complexJ J (proj10 J W) = iMul (proj10 J W) := by
  obtain ⟨u, v⟩ := W
  rw [proj10_apply, Prod.smul_mk]
  simp only [complexJ, iMul, map_smul, map_add, map_sub, hJ]
  ext <;> module

/-- The image of `P^{0,1}` has type `(0,1)`: `J` acts on it as multiplication by `-i`.
Uses `J² = -1`. -/
theorem complexJ_proj01 {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    complexJ J (proj01 J W) = -iMul (proj01 J W) := by
  obtain ⟨u, v⟩ := W
  rw [proj01_apply, Prod.smul_mk]
  simp only [complexJ, iMul, map_smul, map_add, map_sub, hJ]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> module

/-- Multiplication by `i` commutes with the complex-linear extension of `J`. -/
theorem iMul_complexJ (J : V →ₗ[ℝ] V) (W : V × V) :
    iMul (complexJ J W) = complexJ J (iMul W) := by
  simp [iMul, complexJ]

omit [Module ℝ V] in
/-- Multiplication by `i` squares to `-1`. This holds on any additive commutative group: applying
`(u, v) ↦ (-v, u)` twice gives `(-u, -v)`. The originally frozen statement, with `[Module ℝ V]`,
is the specialization to a real vector space (kept in the checks file). -/
theorem iMul_iMul (W : V × V) : iMul (iMul W) = -W := by
  ext <;> simp [iMul]

/-- The complex-linear extension of `J` squares to `-1`. Uses `J² = -1`. -/
theorem complexJ_complexJ {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u) (W : V × V) :
    complexJ J (complexJ J W) = -W := by
  ext <;> simp [complexJ, hJ]

/-- Multiplication by `i` and the extension of `J` are different maps, although both square
to `-1`: on a nonzero real vector `x`, `i x = (0, x)` while `J x = (J x, 0)`. -/
theorem iMul_ne_complexJ (J : V →ₗ[ℝ] V) {x : V} (hx : x ≠ 0) :
    iMul (x, (0 : V)) ≠ complexJ J (x, 0) := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [iMul, complexJ, map_zero] at h2
  exact hx h2

/-- Bracket expansion: `β (X + i J X, Y + i J Y) = A + i B` with
`A = β X Y - β (J X) (J Y)` and `B = β (J X) Y + β X (J Y)`. No hypothesis on `J`. -/
theorem complexifyBilin_graph (J : V →ₗ[ℝ] V) (β : V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y : V) :
    complexifyBilin β (X, J X) (Y, J Y) = (β X Y - β (J X) (J Y), β (J X) Y + β X (J Y)) :=
  rfl

/-- The bracket test: `P^{1,0} β (X + i J X, Y + i J Y) = - P^{1,0} N(X, Y)`.
With `A, B` as in `complexifyBilin_graph`, one has `N = -A - J B`; both sides equal
`((A + J B) + i (B - J A)) / 2`. The second component uses `J² = -1` through `J (J B) = -B`. -/
theorem proj10_complexifyBilin_graph {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y : V) :
    proj10 J (complexifyBilin β (X, J X) (Y, J Y)) = -proj10 J (nijenhuis J β X Y, 0) := by
  rw [complexifyBilin_graph, proj10_apply, proj10_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, nijenhuis,
    map_add, map_sub, map_zero, hJ] <;> module

/-- `P^{1,0}` is injective on real vectors: `P^{1,0} (Z + i 0) = (Z - i J Z) / 2` vanishes only
for `Z = 0`. No hypothesis on `J`. -/
theorem proj10_real_eq_zero_iff (J : V →ₗ[ℝ] V) (Z : V) : proj10 J (Z, 0) = 0 ↔ Z = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    rw [proj10_apply] at h1
    simpa using h1
  · rintro rfl
    simp [proj10_apply]

/-- Involutivity criterion at the level of one pair: the bracket of the `(0,1)`-vectors
`X + i J X` and `Y + i J Y` has no `(1,0)` part exactly when `N(X, Y) = 0`.
Uses `J² = -1` (through `proj10_complexifyBilin_graph`). -/
theorem proj10_complexifyBilin_graph_eq_zero_iff {J : V →ₗ[ℝ] V} (hJ : ∀ u, J (J u) = -u)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y : V) :
    proj10 J (complexifyBilin β (X, J X) (Y, J Y)) = 0 ↔ nijenhuis J β X Y = 0 := by
  rw [proj10_complexifyBilin_graph hJ, neg_eq_zero, proj10_real_eq_zero_iff]

end Linear

section Example

open MvPolynomial

/-- The vector field `W₁ = ∂_{z̄₁}` on `ℂ²`, as the derivation `pderiv 1` of the formal
Wirtinger polynomial ring in `z₁, z̄₁, z₂, z̄₂` (variables `X 0, X 1, X 2, X 3`). -/
def w1 : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) := pderiv 1

/-- The vector field `W₂ = ∂_{z̄₂} + z̄₁ ∂_{z₁}`. Its coefficient `z̄₁` makes the span of
`W₁, W₂` non-involutive. -/
def w2 : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) :=
  pderiv 3 + (X 1 : MvPolynomial (Fin 4) ℂ) • pderiv 0

/-- The variant `W₂′ = ∂_{z̄₂} + z₁ ∂_{z₁}`, which commutes with `W₁`. -/
def w2Integrable : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) :=
  pderiv 3 + (X 0 : MvPolynomial (Fin 4) ℂ) • pderiv 0

/-- The `(1,0)`-form `η = dz₁ - z̄₁ dz̄₂` evaluated on a derivation `D`:
`η(D) = D z₁ - z̄₁ D z̄₂`, since `dz_j(D) = D z_j`. -/
def eta (D : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ)) :
    MvPolynomial (Fin 4) ℂ :=
  D (X 0) - X 1 * D (X 3)

/-- The exterior derivative of `η` on two fields, by the invariant formula
`dη(D, E) = D(η E) - E(η D) - η([D, E])` (no factor `1/2`). -/
def dEta (D E : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ)) :
    MvPolynomial (Fin 4) ℂ :=
  D (eta E) - E (eta D) - eta ⁅D, E⁆

/-- `[W₁, W₂] = ∂_{z₁}`: the bracket of the two `(0,1)`-fields is the `(1,0)`-field `Z₁`.
Checked on the four generators, since a derivation of a polynomial ring is determined by
its values on the variables. -/
theorem bracket_w1_w2 : ⁅w1, w2⁆ = pderiv 0 := by
  refine derivation_ext fun i => ?_
  fin_cases i <;>
    simp [Derivation.commutator_apply, w1, w2, pderiv_X]

/-- `η(W₁) = 0`. -/
theorem eta_w1 : eta w1 = 0 := by
  simp [eta, w1, pderiv_X]

/-- `η(W₂) = z̄₁ - z̄₁ = 0`. -/
theorem eta_w2 : eta w2 = 0 := by
  simp [eta, w2, pderiv_X]

/-- `η(∂_{z₁}) = 1`. -/
theorem eta_pderiv_zero : eta (pderiv 0) = 1 := by
  simp [eta, pderiv_X]

/-- `dη(W₁, W₂) = -1`: the two annihilated fields have a bracket outside the kernel of `η`.
Uses `η(W₁) = η(W₂) = 0`, `[W₁, W₂] = ∂_{z₁}` and `η(∂_{z₁}) = 1`. -/
theorem dEta_w1_w2 : dEta w1 w2 = -1 := by
  rw [dEta, eta_w1, eta_w2, bracket_w1_w2, eta_pderiv_zero]
  simp

/-- The integrable variant: `[W₁, W₂′] = 0` for `W₂′ = ∂_{z̄₂} + z₁ ∂_{z₁}`. -/
theorem bracket_w1_w2Integrable : ⁅w1, w2Integrable⁆ = 0 := by
  refine derivation_ext fun i => ?_
  fin_cases i <;>
    simp [Derivation.commutator_apply, w2Integrable, w1, pderiv_X]

end Example

/-- The adapted coordinate `w₁ = z₁ e^{-z̄₂}` for the integrable variant, with `z₁` and `z̄₂`
treated as independent complex variables: `∂_{z̄₂} w₁ + z₁ ∂_{z₁} w₁ = 0`, that is
`W₂′ w₁ = 0`. The two derivatives are `-z₁ e^{-z̄₂}` and `e^{-z̄₂}`; both functions are
differentiable, so `deriv` is the true derivative here. -/
theorem adapted_coordinate (z₁ s : ℂ) :
    deriv (fun t : ℂ => z₁ * Complex.exp (-t)) s +
      z₁ * deriv (fun z : ℂ => z * Complex.exp (-s)) z₁ = 0 := by
  have h1 : HasDerivAt (fun t : ℂ => z₁ * Complex.exp (-t))
      (z₁ * (Complex.exp (-s) * -1)) s :=
    ((hasDerivAt_neg' s).cexp).const_mul z₁
  have h2 : HasDerivAt (fun z : ℂ => z * Complex.exp (-s)) (1 * Complex.exp (-s)) z₁ :=
    (hasDerivAt_id' z₁).mul_const _
  rw [h1.deriv, h2.deriv]
  ring

end RicciFlow.Complex.NijenhuisBracket

end
