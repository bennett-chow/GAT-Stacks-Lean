/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # A quarter turn makes a real vector space complex

Let `V` be a real vector space and `J : V → V` a real-linear map with `J (J u) = -u` for every
`u`. The source calls such a `J` a *complex structure* on `V`: it is the analogue, before any
metric is chosen, of multiplication by `i` turning the plane through a quarter turn.

* **Complex scalars.** The rule `(a + i b) v = a v + b J v` makes `V` a complex vector space whose
  real scalars are the original ones. We put this `ℂ`-module structure on the type synonym
  `WithComplexStructure J hJ` (definitionally `V`), so that it never competes with another complex
  structure on `V` itself. The map `equiv J hJ : V ≃ₗ[ℝ] WithComplexStructure J hJ` is the identity;
  `smul_equiv` is the defining formula and `I_smul_equiv` says `i` acts by `J`.
* **Dimension.** `finrank ℝ V = 2 · finrank ℂ (WithComplexStructure J hJ)`, hence `finrank ℝ V` is
  even (`finrank_real_eq_two_mul`, `finrank_even`). For `v ≠ 0` the vectors `v, J v` are
  real-linearly independent (`linearIndependent_pair`). Mathlib's `finrank` is `0` for an
  infinite-dimensional space, so no finiteness hypothesis is needed; the statements have content
  in finite dimension.
* **Real-linear maps.** A real-linear `A` with `A ∘ J = J' ∘ A` is complex-linear
  (`complexLinearOfCommute`), and every complex-linear map commutes with the quarter turns
  (`commute_of_complexLinear`).
* **Types `(1,0)` and `(0,1)`.** On the complexification `ℂ ⊗[ℝ] V`, with `J` extended
  complex-linearly (`J.baseChange ℂ`), the `i` and `-i` eigenspaces are complementary. The
  projections are `P¹⁰ w = (w - i J w)/2` and `P⁰¹ w = (w + i J w)/2`
  (`complexification_isCompl`). Each eigenspace has complex dimension `finrank ℝ V / 2`
  (`finrank_eigenspace_baseChange`): `v ↦ (v - i J v)/2` is a complex-linear isomorphism from
  `(V, J)` onto the `i` eigenspace, and the `-i` eigenspace of `J` is the `i` eigenspace of `-J`.

Source: The Geometry and Topology Stacks Project, Complex Geometry, *What is a complex structure?*
(`threetheorems/complex-geometry/foundations/complex-structure.html`, sections
`#complex-structure` and `#complex-lines-real-plane`) and *Where do the (1,0) and (0,1) directions
come from?* (`threetheorems/complex-geometry/foundations/types.html#projections`).
The Lean statements and proofs here are the project team's adaptation of those passages.
-/

open TensorProduct

namespace RicciFlow.Complex.LinearComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The action of complex scalars on `V` determined by the quarter turn `J`: the real-algebra map
`ℂ → End_ℝ V` sending `a + i b` to `a · id + b · J`. It exists by the universal property
`Complex.lift` of `ℂ`, which needs exactly `J ∘ J = -id` (the hypothesis `hJ`). -/
noncomputable def complexAction (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) : ℂ →ₐ[ℝ] Module.End ℝ V :=
  Complex.lift ⟨J, by ext u; simp [Module.End.mul_apply, hJ]⟩

/-- The complex action is `(a + i b) v = a v + b J v`, with `a = re z` and `b = im z`. -/
theorem complexAction_apply (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (z : ℂ) (v : V) :
    complexAction J hJ z v = z.re • v + z.im • J v := by
  simp [complexAction, Complex.liftAux_apply, Module.algebraMap_end_apply]

/-- The real vector space `V`, viewed as a complex vector space through the quarter turn `J`.
It is a type synonym for `V`: its points and real-vector-space structure are those of `V`, and
`i` acts by `J`. The hypothesis `hJ : J ∘ J = -id` is recorded in the type because the complex
scalar action needs it. Using a synonym keeps this complex structure separate from any other
complex structure that `V` may already carry. -/
def WithComplexStructure (J : V →ₗ[ℝ] V) (_hJ : ∀ u, J (J u) = -u) : Type _ := V

namespace WithComplexStructure

variable (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)

/-- The additive group of `V`. -/
instance : AddCommGroup (WithComplexStructure J hJ) := inferInstanceAs (AddCommGroup V)

/-- The original real scalar multiplication of `V`. -/
instance : Module ℝ (WithComplexStructure J hJ) := inferInstanceAs (Module ℝ V)

/-- Complex scalars act by `(a + i b) v = a v + b J v` (pulled back along `complexAction`). The
module axioms come from the fact that `complexAction` is a ring map; multiplicativity is where
`J ∘ J = -id` is used. -/
noncomputable instance : Module ℂ (WithComplexStructure J hJ) :=
  (Module.compHom V (complexAction J hJ).toRingHom : Module ℂ V)

/-- The complex scalars restrict to the original real ones: `(r • z) • v = r • (z • v)`, because
`complexAction` is real-linear. -/
instance : IsScalarTower ℝ ℂ (WithComplexStructure J hJ) where
  smul_assoc r z v := by
    change complexAction J hJ (r • z) v = r • complexAction J hJ z v
    rw [map_smul]
    rfl

/-- The identity of `V`, as a real-linear equivalence onto `WithComplexStructure J hJ`. -/
def equiv : V ≃ₗ[ℝ] WithComplexStructure J hJ := LinearEquiv.refl ℝ V

/-- The defining formula of the complex structure: `(a + i b) · v = a v + b J v`, where
`a = re z`, `b = im z`, and the right side is computed in `V`. -/
theorem smul_equiv (z : ℂ) (v : V) :
    z • equiv J hJ v = equiv J hJ (z.re • v + z.im • J v) :=
  complexAction_apply J hJ z v

/-- Multiplication by `i` is the quarter turn: `i · v = J v`. -/
theorem I_smul_equiv (v : V) : Complex.I • equiv J hJ v = equiv J hJ (J v) := by
  simp [smul_equiv]

/-- The complex structure read back in `V`: the underlying vector of `z · v` is
`re z · v + im z · J v`. -/
theorem equiv_symm_smul (z : ℂ) (v : WithComplexStructure J hJ) :
    (equiv J hJ).symm (z • v) =
      z.re • (equiv J hJ).symm v + z.im • J ((equiv J hJ).symm v) := by
  have := smul_equiv J hJ z ((equiv J hJ).symm v)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, LinearEquiv.symm_apply_apply]

end WithComplexStructure

open WithComplexStructure

/-- One complex direction takes two real dimensions: `dim_ℝ V = 2 · dim_ℂ (V, J)`. This is the
tower law for `ℝ ⊆ ℂ` acting on `V`, with `dim_ℝ ℂ = 2`; `J ∘ J = -id` enters only through the
existence of the complex structure. Both sides are `0` when `V` is infinite-dimensional. -/
theorem finrank_real_eq_two_mul (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) :
    Module.finrank ℝ V = 2 * Module.finrank ℂ (WithComplexStructure J hJ) := by
  have h := Module.finrank_mul_finrank ℝ ℂ (WithComplexStructure J hJ)
  rw [Complex.finrank_real_complex] at h
  exact h.symm

/-- A real vector space carrying a quarter turn `J` (`J ∘ J = -id`) has even dimension. -/
theorem finrank_even (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) :
    Even (Module.finrank ℝ V) := by
  rw [finrank_real_eq_two_mul J hJ]
  exact even_two_mul _

/-- For `v ≠ 0`, the vectors `v` and `J v` are linearly independent over `ℝ`: a relation
`s v + t J v = 0` says `(s + i t) · v = 0` in the complex space, so `s + i t = 0`. Thus `v, J v`
is a real basis of the complex line `ℂ v`. -/
theorem linearIndependent_pair (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) {v : V} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, J v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h : (⟨s, t⟩ : ℂ) • equiv J hJ v = 0 := by
    rw [smul_equiv]
    exact (congrArg (equiv J hJ) hst).trans (map_zero _)
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  · exact absurd ((equiv J hJ).map_eq_zero_iff.1 h) hv

section ComplexLinear

variable {V' : Type*} [AddCommGroup V'] [Module ℝ V']
variable (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u) (J' : V' →ₗ[ℝ] V') (hJ' : ∀ u, J' (J' u) = -u)

/-- A real-linear map `A : V → V'` that intertwines the quarter turns, `A (J v) = J' (A v)`, is
complex-linear from `(V, J)` to `(V', J')`: `A ((a + i b) v) = a A v + b A (J v)
= a A v + b J' (A v) = (a + i b) A v`. The hypothesis `hA` is used in the last step. -/
def complexLinearOfCommute (A : V →ₗ[ℝ] V') (hA : ∀ v, A (J v) = J' (A v)) :
    WithComplexStructure J hJ →ₗ[ℂ] WithComplexStructure J' hJ' where
  toFun v := equiv J' hJ' (A ((equiv J hJ).symm v))
  map_add' v w := by simp
  map_smul' z v := by
    rw [equiv_symm_smul J hJ, RingHom.id_apply, smul_equiv, map_add, map_smul, map_smul, hA]

/-- On underlying vectors, `complexLinearOfCommute J hJ J' hJ' A hA` is `A`. -/
theorem complexLinearOfCommute_apply (A : V →ₗ[ℝ] V') (hA : ∀ v, A (J v) = J' (A v)) (v : V) :
    complexLinearOfCommute J hJ J' hJ' A hA (equiv J hJ v) = equiv J' hJ' (A v) :=
  rfl

/-- Conversely, a complex-linear map `f : (V, J) → (V', J')` intertwines the quarter turns:
`f (J v) = J' (f v)`, because `J` and `J'` are both multiplication by `i`. -/
theorem commute_of_complexLinear (f : WithComplexStructure J hJ →ₗ[ℂ] WithComplexStructure J' hJ')
    (v : V) :
    f (equiv J hJ (J v)) = equiv J' hJ' (J' ((equiv J' hJ').symm (f (equiv J hJ v)))) := by
  rw [← I_smul_equiv, map_smul, ← I_smul_equiv, LinearEquiv.apply_symm_apply]

end ComplexLinear

section Eigen

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- For a complex-linear `K` with `K ∘ K = -id`, the vector `(w - i K w)/2` lies in the
`i` eigenspace of `K`: applying `K` gives `(K w + i w)/2 = i (w - i K w)/2`. -/
theorem projPlus_mem (K : Module.End ℂ E) (hK : ∀ w, K (K w) = -w) (w : E) :
    (1 / 2 : ℂ) • (w - Complex.I • K w) ∈ Module.End.eigenspace K Complex.I := by
  rw [Module.End.mem_eigenspace_iff]
  simp only [map_smul, map_sub, hK, smul_sub, smul_neg, smul_smul]
  match_scalars
  · ring_nf
    simp [Complex.I_sq]
    ring
  · ring

/-- For a complex-linear `K` with `K ∘ K = -id`, the vector `(w + i K w)/2` lies in the
`-i` eigenspace of `K`. -/
theorem projMinus_mem (K : Module.End ℂ E) (hK : ∀ w, K (K w) = -w) (w : E) :
    (1 / 2 : ℂ) • (w + Complex.I • K w) ∈ Module.End.eigenspace K (-Complex.I) := by
  rw [Module.End.mem_eigenspace_iff]
  simp only [map_smul, map_add, hK, smul_add, smul_neg, smul_smul]
  match_scalars
  · ring_nf
    simp [Complex.I_sq]
    ring
  · ring

/-- For a complex-linear `K` with `K ∘ K = -id`, the `i` and `-i` eigenspaces are complementary.
They meet in `0` because `i ≠ -i`, and `w = (w - i K w)/2 + (w + i K w)/2` splits every vector. -/
theorem isCompl_eigenspace (K : Module.End ℂ E) (hK : ∀ w, K (K w) = -w) :
    IsCompl (Module.End.eigenspace K Complex.I) (Module.End.eigenspace K (-Complex.I)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [Module.End.mem_eigenspace_iff] at hx hx'
    have h : (2 * Complex.I) • x = 0 := by
      have h2 := hx.symm.trans hx'
      linear_combination (norm := module) h2
    rcases smul_eq_zero.1 h with h | h
    · simp at h
    · exact h
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro w
    refine ⟨_, _, projPlus_mem K hK w, projMinus_mem K hK w, ?_⟩
    module

end Eigen

section Complexification

variable (J : V →ₗ[ℝ] V) (hJ : ∀ u, J (J u) = -u)
include hJ

/-- The complex-linear extension `J_ℂ = J.baseChange ℂ` of `J` to the complexification
`ℂ ⊗[ℝ] V` still satisfies `J_ℂ ∘ J_ℂ = -id`. -/
theorem baseChange_sq (w : ℂ ⊗[ℝ] V) : J.baseChange ℂ (J.baseChange ℂ w) = -w := by
  have h : J ∘ₗ J = -LinearMap.id := by ext u; simp [hJ]
  have := congrArg (fun f : V →ₗ[ℝ] V => f.baseChange ℂ w) h
  simpa [LinearMap.baseChange_comp, LinearMap.baseChange_neg, LinearMap.baseChange_id] using this

/-- **The splitting into types `(1,0)` and `(0,1)`.** On the complexification `ℂ ⊗[ℝ] V`, with
`J` extended complex-linearly, the `i` eigenspace `T¹⁰` and the `-i` eigenspace `T⁰¹` are
complementary. The projection of `w` to `T¹⁰` is `(w - i J w)/2` and to `T⁰¹` is
`(w + i J w)/2`; these lie in the eigenspaces and sum to `w`, so by complementarity they are the
components of `w`. The hypothesis `J ∘ J = -id` is used through `baseChange_sq`. -/
theorem complexification_isCompl :
    IsCompl (Module.End.eigenspace (J.baseChange ℂ) Complex.I)
        (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) ∧
      ∀ w : TensorProduct ℝ ℂ V,
        (1 / 2 : ℂ) • (w - Complex.I • J.baseChange ℂ w) ∈
            Module.End.eigenspace (J.baseChange ℂ) Complex.I ∧
          (1 / 2 : ℂ) • (w + Complex.I • J.baseChange ℂ w) ∈
            Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) ∧
          (1 / 2 : ℂ) • (w - Complex.I • J.baseChange ℂ w) +
              (1 / 2 : ℂ) • (w + Complex.I • J.baseChange ℂ w) = w :=
  ⟨isCompl_eigenspace _ (baseChange_sq J hJ), fun w =>
    ⟨projPlus_mem _ (baseChange_sq J hJ) w, projMinus_mem _ (baseChange_sq J hJ) w, by module⟩⟩

omit hJ in
/-- In the complexification, a real scalar on the `V` factor is the same complex scalar:
`1 ⊗ r x = r · (1 ⊗ x)`. -/
theorem one_tmul_real_smul (r : ℝ) (x : V) :
    (1 : ℂ) ⊗ₜ[ℝ] (r • x) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
  rw [← smul_tmul, smul_tmul', smul_eq_mul, mul_one, Complex.real_smul, mul_one]

omit hJ in
/-- The real part `ℂ ⊗[ℝ] V → V`, `z ⊗ v ↦ (re z) v`. It is real-linear, not complex-linear. -/
def realPart : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap ∘ₗ TensorProduct.map Complex.reLm LinearMap.id

omit hJ in
/-- The real part of `z ⊗ v` is `(re z) v`. -/
theorem realPart_tmul (z : ℂ) (v : V) : realPart (z ⊗ₜ[ℝ] v) = z.re • v := by
  simp [realPart]

/-- The map `v ↦ (v - i J v)/2` from `(V, J)` into the complexification, that is, `P¹⁰`
applied to the real vector `1 ⊗ v`. It is complex-linear for the structure `i · v = J v`: since
`P¹⁰ (J v) = i P¹⁰ v`, the hypothesis `J ∘ J = -id` is used here. -/
noncomputable def plusMap : WithComplexStructure J hJ →ₗ[ℂ] ℂ ⊗[ℝ] V where
  toFun v := (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (equiv J hJ).symm v -
    Complex.I • J.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] (equiv J hJ).symm v))
  map_add' v w := by
    simp only [map_add, tmul_add]
    module
  map_smul' z v := by
    simp only [equiv_symm_smul, tmul_add, one_tmul_real_smul, map_add, map_smul,
      LinearMap.baseChange_tmul, hJ, tmul_neg, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im z]
    match_scalars
    · ring
    · linear_combination (z.im / 2 : ℂ) * Complex.I_mul_I

/-- The formula for `plusMap` on `v ∈ V`. -/
theorem plusMap_apply (v : V) :
    plusMap J hJ (equiv J hJ v) =
      (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v - Complex.I • J.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] v)) :=
  rfl

/-- `plusMap` is injective: the real part of `(v - i J v)/2` is `v/2`. -/
theorem plusMap_injective : Function.Injective (plusMap J hJ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h := congrArg realPart hv
  rw [← (equiv J hJ).apply_symm_apply v, plusMap_apply] at h
  simpa [smul_sub, smul_tmul', realPart_tmul] using h

/-- Every `(w - i J w)/2` is in the range of `plusMap`: for `w = z ⊗ v` it is the image of
`z · v`, and the general case follows by additivity. -/
theorem mem_range_plusMap (w : ℂ ⊗[ℝ] V) :
    (1 / 2 : ℂ) • (w - Complex.I • J.baseChange ℂ w) ∈ LinearMap.range (plusMap J hJ) := by
  induction w using TensorProduct.inductionOn with
  | tmul z v =>
    refine ⟨z • equiv J hJ v, ?_⟩
    rw [map_smul, plusMap_apply]
    have : z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul]
    module
  | add x y hx hy =>
    have := add_mem hx hy
    convert this using 1
    simp only [map_add]
    module

/-- The range of `plusMap` is the `i` eigenspace: a vector `w` there equals its own projection
`(w - i J w)/2`. -/
theorem range_plusMap :
    LinearMap.range (plusMap J hJ) = Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [← (equiv J hJ).apply_symm_apply v, plusMap_apply]
    exact projPlus_mem _ (baseChange_sq J hJ) _
  · intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw
    have h := mem_range_plusMap J hJ w
    rw [hw, smul_smul, Complex.I_mul_I] at h
    convert h using 1
    module

/-- The `i` eigenspace of the extended `J` has complex dimension `dim_ℝ V / 2`, since `plusMap`
identifies it with `(V, J)`. -/
theorem finrank_eigenspace_I :
    Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I) =
      Module.finrank ℝ V / 2 := by
  rw [← range_plusMap J hJ, LinearMap.finrank_range_of_inj (plusMap_injective J hJ),
    finrank_real_eq_two_mul J hJ]
  omega

omit hJ in
/-- The `-i` eigenspace of `J` is the `i` eigenspace of the opposite quarter turn `-J`. -/
theorem eigenspace_neg_I :
    Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) =
      Module.End.eigenspace ((-J).baseChange ℂ) Complex.I := by
  ext w
  simp only [Module.End.mem_eigenspace_iff, LinearMap.baseChange_neg, LinearMap.neg_apply,
    neg_smul]
  exact neg_eq_iff_eq_neg.symm

/-- **Each type has complex dimension `n`.** If `dim_ℝ V = 2n`, then the `i` and `-i`
eigenspaces of the complex-linear extension of `J` to `ℂ ⊗[ℝ] V` each have complex dimension `n`.
The `-i` case is the `i` case for `-J`, which also squares to `-id`. -/
theorem finrank_eigenspace_baseChange :
    Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I) =
        Module.finrank ℝ V / 2 ∧
      Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) =
        Module.finrank ℝ V / 2 := by
  have hJ' : ∀ u, (-J) ((-J) u) = -u := by simp [hJ]
  refine ⟨finrank_eigenspace_I J hJ, ?_⟩
  rw [eigenspace_neg_I J]
  exact finrank_eigenspace_I (-J) hJ'

end Complexification

end RicciFlow.Complex.LinearComplexStructure
