import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Fredholm projection from a universal linear constraint

For `U(e,p) = D e + B p`, restrict the parameter projection to `ker U`.
Its range is the inverse image under `B` of `range D`; its kernel is `ker D`.
If `U` is onto, its actual cokernel is canonically the cokernel of `D`.

These are the linear facts behind the curvature-only parameter map on the
universal harmonic-spinor manifold. No geometric transversality, Sobolev
regularity, or nonlinear manifold is assumed as a conclusion. A bounded right
inverse of `U` is needed for the manifold IFT but is not needed for this index
calculation once surjectivity is known.
-/

noncomputable section
namespace IndexTheory.Index.RestrictedParameter

open Set Topology

variable {𝕜 E F P : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- The actual block operator on the product Banach configuration space. -/
def augmentedMap (D : E →L[𝕜] F) (B : P →L[𝕜] F) : E × P →L[𝕜] F := D.coprod B

@[simp] theorem augmentedMap_apply (D : E →L[𝕜] F) (B : P →L[𝕜] F) (e : E) (p : P) :
    augmentedMap D B (e, p) = D e + B p := rfl

/-- Parameter projection on the actual kernel of the universal derivative. -/
def parameterProjection (D : E →L[𝕜] F) (B : P →L[𝕜] F) :
    (augmentedMap D B).ker →L[𝕜] P :=
  (ContinuousLinearMap.snd 𝕜 E P).domRestrict (augmentedMap D B).ker

@[simp] theorem parameterProjection_apply (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (x : (augmentedMap D B).ker) : parameterProjection D B x = (x : E × P).2 := rfl

/-- Membership in the projected range is exactly the finite-cokernel condition
that the parameter contribution lies in the original range. -/
theorem mem_range_parameterProjection (D : E →L[𝕜] F) (B : P →L[𝕜] F) (p : P) :
    p ∈ (parameterProjection D B).range ↔ B p ∈ D.range := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨-(x : E × P).1, ?_⟩
    have hx : D (x : E × P).1 + B (x : E × P).2 = 0 := x.property
    change D (-(x : E × P).1) = B (x : E × P).2
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_right hx
  · rintro ⟨e, he⟩
    refine ⟨⟨(-e, p), ?_⟩, rfl⟩
    change D e = B p at he
    change D (-e) + B p = 0
    rw [map_neg, he, neg_add_cancel]

/-- The projected range is a genuine closed-subspace inverse image. -/
theorem range_parameterProjection (D : E →L[𝕜] F) (B : P →L[𝕜] F) :
    (parameterProjection D B).range = D.range.comap B.toLinearMap := by
  ext p
  exact mem_range_parameterProjection D B p

theorem isClosed_range_parameterProjection (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hD : IsClosed (D.range : Set F)) :
    IsClosed ((parameterProjection D B).range : Set P) := by
  rw [range_parameterProjection]
  exact hD.preimage B.continuous

/-- A kernel element has no parameter component and is exactly an original
kernel element. No finiteness or surjectivity hypothesis is used. -/
def parameterKernelEquiv (D : E →L[𝕜] F) (B : P →L[𝕜] F) :
    (parameterProjection D B).ker ≃ₗ[𝕜] D.ker where
  toFun x := ⟨((x : (augmentedMap D B).ker) : E × P).1, by
    have hp : ((x : (augmentedMap D B).ker) : E × P).2 = 0 := x.property
    have hx : D ((x : (augmentedMap D B).ker) : E × P).1 +
        B ((x : (augmentedMap D B).ker) : E × P).2 = 0 := x.val.property
    simpa [hp] using hx⟩
  invFun e := ⟨⟨((e : E), 0), by
    change D (e : E) + B 0 = 0
    rw [show D (e : E) = 0 from e.property, map_zero, add_zero]⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact x.property.symm
  right_inv e := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel equivalence is an isometry for the product norm: the parameter
coordinate vanishes, so no arbitrary norm comparison is introduced. -/
def parameterKernelIsometry (D : E →L[𝕜] F) (B : P →L[𝕜] F) :
    (parameterProjection D B).ker ≃ₗᵢ[𝕜] D.ker where
  toLinearEquiv := parameterKernelEquiv D B
  norm_map' x := by
    have hp : ((x : (augmentedMap D B).ker) : E × P).2 = 0 := x.property
    change ‖((x : (augmentedMap D B).ker) : E × P).1‖ =
      ‖((x : (augmentedMap D B).ker) : E × P)‖
    rw [Prod.norm_def, hp, norm_zero, max_eq_left (norm_nonneg _)]

/-- A bounded kernel projection for D induces one for the restricted parameter
map. This uses the existing Fredholm complement, with no extra Hahn–Banach or
Hilbert orthogonality assumption on the configuration norm. -/
theorem parameterProjection_closedComplemented_ker
    (D : E →L[𝕜] F) (B : P →L[𝕜] F) (hD : D.ker.ClosedComplemented) :
    (parameterProjection D B).ker.ClosedComplemented := by
  obtain ⟨r, hr⟩ := hD
  let K := parameterKernelIsometry D B
  let Q : (augmentedMap D B).ker →L[𝕜] (parameterProjection D B).ker :=
    K.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (r.comp ((ContinuousLinearMap.fst 𝕜 E P).domRestrict (augmentedMap D B).ker))
  refine ⟨Q, ?_⟩
  intro x
  apply K.injective
  change K (K.symm (r (((x : (augmentedMap D B).ker) : E × P).1))) = K x
  rw [K.apply_symm_apply]
  exact hr (K x)

/-- The canonical map from parameters to the original algebraic cokernel. -/
def parameterToCoker (D : E →L[𝕜] F) (B : P →L[𝕜] F) : P →ₗ[𝕜] F ⧸ D.range :=
  D.range.mkQ.comp B.toLinearMap

theorem ker_parameterToCoker (D : E →L[𝕜] F) (B : P →L[𝕜] F) :
    (parameterToCoker D B).ker = (parameterProjection D B).range := by
  ext p
  change (Submodule.Quotient.mk (B p) : F ⧸ D.range) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_range_parameterProjection]

/-- Surjectivity of the full block map makes the induced cokernel map onto. -/
theorem parameterToCoker_surjective (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hU : Function.Surjective (augmentedMap D B)) :
    Function.Surjective (parameterToCoker D B) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨⟨e, p⟩, hep⟩ := hU y
    refine ⟨p, ?_⟩
    change D.range.mkQ (B p) = D.range.mkQ y
    have he : D.range.mkQ (D e) = 0 :=
      (Submodule.Quotient.mk_eq_zero D.range).mpr ⟨e, rfl⟩
    rw [← hep, augmentedMap_apply, map_add, he, zero_add]

/-- The actual cokernel equivalence, induced by p ↦ [Bp]. -/
def parameterCokerEquiv (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hU : Function.Surjective (augmentedMap D B)) :
    (P ⧸ (parameterProjection D B).range) ≃ₗ[𝕜] F ⧸ D.range :=
  (Submodule.quotEquivOfEq _ _ (ker_parameterToCoker D B).symm).trans
    ((parameterToCoker D B).quotKerEquivOfSurjective (parameterToCoker_surjective D B hU))

/-- The cokernel identification really sends the parameter class to its
contribution modulo the original Dirac range. -/
@[simp] theorem parameterCokerEquiv_apply_mk (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hU : Function.Surjective (augmentedMap D B)) (p : P) :
    parameterCokerEquiv D B hU (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (B p) := rfl

/-- The two actual algebraic indices agree; the Fredholm theorem below makes
the finiteness and topology needed for its analytic interpretation explicit. -/
theorem parameterProjection_index (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hU : Function.Surjective (augmentedMap D B)) :
    (parameterProjection D B).toLinearMap.index = D.toLinearMap.index := by
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (parameterKernelEquiv D B).finrank_eq, (parameterCokerEquiv D B hU).finrank_eq]

/-- The parameter derivative on the universal kernel is genuinely Fredholm.
Only the source configuration spaces need completeness; closed range of D
controls the topology of the projected range. -/
theorem isFredholm_parameterProjection [CompleteSpace E] [CompleteSpace P]
    (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hD : ContinuousLinearMap.IsFredholm D)
    (hU : Function.Surjective (augmentedMap D B)) :
    ContinuousLinearMap.IsFredholm (parameterProjection D B) := by
  let f := parameterProjection D B
  have hclosed : IsClosed (f.range : Set P) :=
    isClosed_range_parameterProjection D B hD.isClosed_range
  let : CompleteSpace f.range := hclosed.completeSpace_coe
  let : FiniteDimensional 𝕜 D.ker := hD.finite_ker
  let : FiniteDimensional 𝕜 f.ker := (parameterKernelEquiv D B).symm.finiteDimensional
  let : D.range.CoFG := hD.finite_coker
  let : FiniteDimensional 𝕜 (P ⧸ f.range) := (parameterCokerEquiv D B hU).symm.finiteDimensional
  refine ⟨?_, hclosed, inferInstance, inferInstance,
    parameterProjection_closedComplemented_ker D B hD.closedComplemented_ker⟩
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact f.rangeRestrict.isQuotientMap f.toLinearMap.surjective_rangeRestrict

/-- Regularity of the parameter projection, together with universal
surjectivity, forces surjectivity of the original operator. -/
theorem surjective_of_parameterProjection_surjective
    (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hU : Function.Surjective (augmentedMap D B))
    (hf : Function.Surjective (parameterProjection D B)) : Function.Surjective D := by
  intro y
  obtain ⟨⟨e, p⟩, hep⟩ := hU y
  obtain ⟨x, hx⟩ := hf p
  have hBp : B p ∈ D.range := (mem_range_parameterProjection D B p).mp ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hBp
  change D v = B p at hv
  refine ⟨e + v, ?_⟩
  rw [map_add, hv]
  exact hep

end IndexTheory.Index.RestrictedParameter
