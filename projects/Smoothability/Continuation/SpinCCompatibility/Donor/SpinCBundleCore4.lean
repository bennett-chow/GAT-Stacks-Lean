import Continuation.SpinCCompatibility.Donor.SpinCGroup4
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Chiral bundles from a genuine compatible spin-c cocycle

The input is a cocycle in the already constructed Clifford spin-c group on an
actual open cover. Smoothness is required only of its canonical matrices on
overlaps; no abstract Lie-group structure is needed. This is supplied global
cocycle data, not a theorem asserting its existence on an arbitrary manifold.

The two actual chiral eigenspaces give complex vector bundle cores. Restriction
of scalars retains exactly the same fiber bundle core, hence exactly the same
fibers, total-space topology, and atlas, while supplying real-base smoothness.
No covariant-derivative descent, Fredholmness, or index formula is an input.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private def projectedMatrixCLM
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [FiniteDimensional ℂ S]
    (p : SpinorFiber →ₗ[ℂ] S) (j : S →ₗ[ℂ] SpinorFiber) :
    SpinMatrix →L[ℝ] (S →L[ℂ] S) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun A => (p.comp (A.toEuclideanLin.comp j)).toContinuousLinearMap
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        change p ((A + B).toEuclideanLin (j v)) =
          p (A.toEuclideanLin (j v)) + p (B.toEuclideanLin (j v))
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro v
        change p ((a • A).toEuclideanLin (j v)) = a • p (A.toEuclideanLin (j v))
        simp only [map_smul, LinearMap.smul_apply] } :
      SpinMatrix →L[ℂ] (S →L[ℂ] S)).restrictScalars ℝ

/-- Real-linear extraction of the actual positive chiral action from its full
matrix. The map is defined on all matrices by projection, so its regularity
does not need a manifold structure on the spin-c carrier. -/
def positiveActionMatrixCLM : SpinMatrix →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors) :=
  projectedMatrixCLM (positiveSpinorEquiv.toLinearMap.comp positiveProjection)
    positiveSpinors.subtype

/-- The corresponding extraction on the actual negative chiral eigenspace. -/
def negativeActionMatrixCLM : SpinMatrix →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors) :=
  projectedMatrixCLM (negativeSpinorEquiv.toLinearMap.comp negativeProjection)
    negativeSpinors.subtype

theorem positiveActionMatrixCLM_spinC (g : CliffordSpinC4) :
    positiveActionMatrixCLM (spinCMatrixRepresentation g) =
      (spinCPositiveEquiv g).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change positiveSpinorEquiv (positiveProjection
    ((spinCMatrixRepresentation g : SpinMatrix).toEuclideanLin (v : SpinorFiber))) = _
  change positiveSpinorEquiv (positiveSpinorEquiv.symm (spinCPositiveEquiv g v)) = _
  exact positiveSpinorEquiv.apply_symm_apply _

theorem negativeActionMatrixCLM_spinC (g : CliffordSpinC4) :
    negativeActionMatrixCLM (spinCMatrixRepresentation g) =
      (spinCNegativeEquiv g).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change negativeSpinorEquiv (negativeProjection
    ((spinCMatrixRepresentation g : SpinMatrix).toEuclideanLin (v : SpinorFiber))) = _
  change negativeSpinorEquiv (negativeSpinorEquiv.symm (spinCNegativeEquiv g v)) = _
  exact negativeSpinorEquiv.apply_symm_apply _

private def bundleMatrixEntryCLM (i j : Fin 4) : SpinMatrix →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def determinantScalarCLM : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (ι : Type*)

set_option backward.isDefEq.respectTransparency false in
/-- A supplied genuine spin-c cocycle. The multiplication order follows actual
coordinate changes: first `i → j`, then `j → k`. Identifying its tangent
representation with the tangent frame transitions is a separate geometric
compatibility condition; it is not implied merely by this structure. -/
structure SpinCCocycle4 where
  baseSet : ι → Set M
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : M → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  transition : ι → ι → M → CliffordSpinC4
  transition_self : ∀ i, ∀ x ∈ baseSet i, transition i i x = 1
  transition_comp : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    transition j k x * transition i j x = transition i k x
  contMDiffOn_matrix : ∀ i j, ContMDiffOn I 𝓘(ℝ, SpinMatrix) ∞
    (fun x => (spinCMatrixRepresentation (transition i j x) : SpinMatrix))
    (baseSet i ∩ baseSet j)

variable {I M ι}

namespace SpinCCocycle4

variable (C : SpinCCocycle4 I M ι)

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of the actual positive action as a complex-linear operator,
with derivatives taken over the real base. -/
theorem contMDiffOn_positiveAction (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, positiveSpinors →L[ℂ] positiveSpinors) ∞
      (fun x =>
        (spinCPositiveEquiv (C.transition i j x)).toContinuousLinearEquiv.toContinuousLinearMap)
      (C.baseSet i ∩ C.baseSet j) := by
  have h : ContDiff ℝ ∞ positiveActionMatrixCLM := by
    apply ContinuousLinearMap.contDiff
  simpa only [Function.comp_def, positiveActionMatrixCLM_spinC] using
    h.contMDiff.comp_contMDiffOn (C.contMDiffOn_matrix i j)

set_option backward.isDefEq.respectTransparency false in
/-- The same real-base smoothness for the actual negative action. -/
theorem contMDiffOn_negativeAction (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, negativeSpinors →L[ℂ] negativeSpinors) ∞
      (fun x =>
        (spinCNegativeEquiv (C.transition i j x)).toContinuousLinearEquiv.toContinuousLinearMap)
      (C.baseSet i ∩ C.baseSet j) := by
  have h : ContDiff ℝ ∞ negativeActionMatrixCLM := by
    apply ContinuousLinearMap.contDiff
  simpa only [Function.comp_def, negativeActionMatrixCLM_spinC] using
    h.contMDiff.comp_contMDiffOn (C.contMDiffOn_matrix i j)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical determinant character is smooth because it is the
determinant of the actual positive matrix block. -/
theorem contMDiffOn_determinant (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun x => (spinCDeterminant (C.transition i j x) : ℂ))
      (C.baseSet i ∩ C.baseSet j) := by
  have he (a b : Fin 4) : ContDiff ℝ ∞ (bundleMatrixEntryCLM a b) := by
    apply ContinuousLinearMap.contDiff
  apply ((((he 0 0).mul (he 3 3)).sub ((he 0 3).mul (he 3 0))).contMDiff.comp_contMDiffOn
    (C.contMDiffOn_matrix i j)).congr
  intro x _
  rw [← (spinCMatrixRepresentation_chiral_det (C.transition i j x)).1]
  simp only [Function.comp_def, bundleMatrixEntryCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, positiveMatrix, Matrix.det_fin_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The complex positive spinor bundle core, glued by the genuine chiral
representation of the supplied spin-c cocycle. -/
def positiveCore : VectorBundleCore ℂ M positiveSpinors ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x :=
    (spinCPositiveEquiv (C.transition i j x)).toContinuousLinearEquiv.toContinuousLinearMap
  coordChange_self i x hx v := by
    apply Subtype.ext
    change spinCFiberRepresentation (C.transition i i x) (v : SpinorFiber) = v
    rw [C.transition_self i x hx, map_one]
    rfl
  continuousOn_coordChange := fun i j => (C.contMDiffOn_positiveAction i j).continuousOn
  coordChange_comp i j k x hx v := by
    apply Subtype.ext
    change spinCFiberRepresentation (C.transition j k x)
      (spinCFiberRepresentation (C.transition i j x) (v : SpinorFiber)) =
      spinCFiberRepresentation (C.transition i k x) v
    change (spinCFiberRepresentation (C.transition j k x) *
      spinCFiberRepresentation (C.transition i j x)) (v : SpinorFiber) = _
    rw [← map_mul, C.transition_comp i j k x hx]

/-- The complex negative spinor bundle core uses the same cover and cocycle. -/
def negativeCore : VectorBundleCore ℂ M negativeSpinors ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x :=
    (spinCNegativeEquiv (C.transition i j x)).toContinuousLinearEquiv.toContinuousLinearMap
  coordChange_self i x hx v := by
    apply Subtype.ext
    change spinCFiberRepresentation (C.transition i i x) (v : SpinorFiber) = v
    rw [C.transition_self i x hx, map_one]
    rfl
  continuousOn_coordChange := fun i j => (C.contMDiffOn_negativeAction i j).continuousOn
  coordChange_comp i j k x hx v := by
    apply Subtype.ext
    change spinCFiberRepresentation (C.transition j k x)
      (spinCFiberRepresentation (C.transition i j x) (v : SpinorFiber)) =
      spinCFiberRepresentation (C.transition i k x) v
    change (spinCFiberRepresentation (C.transition j k x) *
      spinCFiberRepresentation (C.transition i j x)) (v : SpinorFiber) = _
    rw [← map_mul, C.transition_comp i j k x hx]

/-- The actual complex line bundle core for the weight-two determinant
character of the very same spin-c cocycle. -/
def determinantCore : VectorBundleCore ℂ M ℂ ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := (spinCDeterminant (C.transition i j x) : ℂ) •
    ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x hx v := by
    simp [C.transition_self i x hx]
  continuousOn_coordChange i j :=
    (C.contMDiffOn_determinant i j).continuousOn.smul continuousOn_const
  coordChange_comp i j k x hx v := by
    change (spinCDeterminant (C.transition j k x) : ℂ) *
      ((spinCDeterminant (C.transition i j x) : ℂ) * v) =
      (spinCDeterminant (C.transition i k x) : ℂ) * v
    rw [← mul_assoc, ← Circle.coe_mul, ← map_mul, C.transition_comp i j k x hx]

end SpinCCocycle4

private def restrictComplexCore {B S κ : Type*} [TopologicalSpace B]
    [NormedAddCommGroup S] [NormedSpace ℂ S]
    (Z : VectorBundleCore ℂ B S κ) : VectorBundleCore ℝ B S κ where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := (Z.coordChange i j x).restrictScalars ℝ
  coordChange_self := Z.coordChange_self
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ).continuous.comp_continuousOn
      (Z.continuousOn_coordChange i j)
  coordChange_comp := Z.coordChange_comp

namespace SpinCCocycle4

variable (C : SpinCCocycle4 I M ι)

/-- Scalar restriction of the positive core; the underlying fiber bundle core
is definitionally the original one. -/
def positiveRealCore : VectorBundleCore ℝ M positiveSpinors ι :=
  restrictComplexCore C.positiveCore

/-- Scalar restriction of the negative core on precisely the same atlas. -/
def negativeRealCore : VectorBundleCore ℝ M negativeSpinors ι :=
  restrictComplexCore C.negativeCore

/-- The determinant line on the same atlas, viewed over the real base field. -/
def determinantRealCore : VectorBundleCore ℝ M ℂ ι :=
  restrictComplexCore C.determinantCore

theorem positiveRealCore_sameFiberBundleCore :
    C.positiveRealCore.toFiberBundleCore = C.positiveCore.toFiberBundleCore := rfl

theorem negativeRealCore_sameFiberBundleCore :
    C.negativeRealCore.toFiberBundleCore = C.negativeCore.toFiberBundleCore := rfl

theorem determinantRealCore_sameFiberBundleCore :
    C.determinantRealCore.toFiberBundleCore = C.determinantCore.toFiberBundleCore := rfl

instance positiveRealVectorBundle : VectorBundle ℝ positiveSpinors C.positiveCore.Fiber :=
  C.positiveRealCore.vectorBundle

instance negativeRealVectorBundle : VectorBundle ℝ negativeSpinors C.negativeCore.Fiber :=
  C.negativeRealCore.vectorBundle

instance determinantRealVectorBundle : VectorBundle ℝ ℂ C.determinantCore.Fiber :=
  C.determinantRealCore.vectorBundle

set_option backward.isDefEq.respectTransparency false in
instance positiveRealCoreIsContMDiff : C.positiveRealCore.IsContMDiff I ∞ where
  contMDiffOn_coordChange i j := by
    have h : ContDiff ℝ ∞
        (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ) := by
      apply ContinuousLinearMap.contDiff
    exact h.contMDiff.comp_contMDiffOn (C.contMDiffOn_positiveAction i j)

set_option backward.isDefEq.respectTransparency false in
instance negativeRealCoreIsContMDiff : C.negativeRealCore.IsContMDiff I ∞ where
  contMDiffOn_coordChange i j := by
    have h : ContDiff ℝ ∞
        (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ) := by
      apply ContinuousLinearMap.contDiff
    exact h.contMDiff.comp_contMDiffOn (C.contMDiffOn_negativeAction i j)

set_option backward.isDefEq.respectTransparency false in
instance determinantRealCoreIsContMDiff : C.determinantRealCore.IsContMDiff I ∞ where
  contMDiffOn_coordChange i j := by
    have h : ContDiff ℝ ∞ (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ) := by
      apply ContinuousLinearMap.contDiff
    have hs : ContDiff ℝ ∞ determinantScalarCLM := by
      apply ContinuousLinearMap.contDiff
    exact h.contMDiff.comp_contMDiffOn
      (hs.contMDiff.comp_contMDiffOn (C.contMDiffOn_determinant i j))

/-- The actual positive complex bundle is smooth over the real base, on its
original total-space topology and original trivialization atlas. -/
instance positiveContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ positiveSpinors C.positiveCore.Fiber I :=
  C.positiveRealCore.instContMDiffVectorBundle

/-- The same real-base smooth bundle structure for the negative chirality. -/
instance negativeContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ negativeSpinors C.negativeCore.Fiber I :=
  C.negativeRealCore.instContMDiffVectorBundle

/-- The actual determinant line is a smooth real-base complex line bundle. -/
instance determinantContMDiffVectorBundle :
    ContMDiffVectorBundle ∞ ℂ C.determinantCore.Fiber I :=
  C.determinantRealCore.instContMDiffVectorBundle

/-- Every positive fiber has complex dimension two. -/
theorem positiveFiber_finrank (x : M) : Module.finrank ℂ (C.positiveCore.Fiber x) = 2 :=
  finrank_positiveSpinors

/-- Every negative fiber has complex dimension two. -/
theorem negativeFiber_finrank (x : M) : Module.finrank ℂ (C.negativeCore.Fiber x) = 2 :=
  finrank_negativeSpinors

theorem determinantFiber_finrank (x : M) : Module.finrank ℂ (C.determinantCore.Fiber x) = 1 :=
  Module.finrank_self ℂ

instance positiveFiberNormedAddCommGroup (x : M) : NormedAddCommGroup (C.positiveCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup positiveSpinors)

instance negativeFiberNormedAddCommGroup (x : M) : NormedAddCommGroup (C.negativeCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup negativeSpinors)

instance positiveFiberInnerProductSpace (x : M) : InnerProductSpace ℂ (C.positiveCore.Fiber x) :=
  inferInstanceAs (InnerProductSpace ℂ positiveSpinors)

instance negativeFiberInnerProductSpace (x : M) : InnerProductSpace ℂ (C.negativeCore.Fiber x) :=
  inferInstanceAs (InnerProductSpace ℂ negativeSpinors)

/-- Actual positive bundle chart changes preserve the Hermitian inner product. -/
theorem positiveCore_coordChange_inner (i j : ι) (x : M) (v w : positiveSpinors) :
    inner ℂ (C.positiveCore.coordChange i j x v) (C.positiveCore.coordChange i j x w) =
      inner ℂ v w := by
  change inner ℂ (spinCFiberLinearEquiv (C.transition i j x) (v : SpinorFiber))
    (spinCFiberLinearEquiv (C.transition i j x) (w : SpinorFiber)) = _
  exact spinCFiberLinearEquiv_inner (C.transition i j x) v w

/-- Actual negative bundle chart changes preserve the Hermitian inner product. -/
theorem negativeCore_coordChange_inner (i j : ι) (x : M) (v w : negativeSpinors) :
    inner ℂ (C.negativeCore.coordChange i j x v) (C.negativeCore.coordChange i j x w) =
      inner ℂ v w := by
  change inner ℂ (spinCFiberLinearEquiv (C.transition i j x) (v : SpinorFiber))
    (spinCFiberLinearEquiv (C.transition i j x) (w : SpinorFiber)) = _
  exact spinCFiberLinearEquiv_inner (C.transition i j x) v w

/-- The determinant of the actual positive transition is the canonical
weight-two determinant character of the same spin-c cocycle. -/
theorem positiveCore_coordChange_det (i j : ι) (x : M) :
    LinearMap.det (C.positiveCore.coordChange i j x).toLinearMap =
      (spinCDeterminant (C.transition i j x) : ℂ) :=
  spinCPositiveEquiv_det (C.transition i j x)

/-- Both actual chiral determinant transitions are the same character. -/
theorem negativeCore_coordChange_det (i j : ι) (x : M) :
    LinearMap.det (C.negativeCore.coordChange i j x).toLinearMap =
      (spinCDeterminant (C.transition i j x) : ℂ) :=
  spinCNegativeEquiv_det (C.transition i j x)

/-- The determinant line's actual transition operator is multiplication by
the determinant of the positive spinor transition operator. This identifies
the transition cocycles; a separately packaged exterior-power bundle
isomorphism is not asserted here. -/
theorem determinantCore_coordChange_eq_positiveDet (i j : ι) (x : M) :
    C.determinantCore.coordChange i j x =
      LinearMap.det (C.positiveCore.coordChange i j x).toLinearMap •
        ContinuousLinearMap.id ℂ ℂ := by
  rw [C.positiveCore_coordChange_det]
  rfl

/-- The intrinsic positive Hermitian product is represented by the standard
one in every actual bundle chart. -/
theorem positiveLocalTriv_inner (i : ι) (x : M)
    (v w : C.positiveCore.Fiber x) :
    inner ℂ (C.positiveCore.localTriv i ⟨x, v⟩).2
      (C.positiveCore.localTriv i ⟨x, w⟩).2 = inner ℂ v w :=
  C.positiveCore_coordChange_inner (C.indexAt x) i x v w

/-- The intrinsic negative Hermitian product has the same chart invariance. -/
theorem negativeLocalTriv_inner (i : ι) (x : M)
    (v w : C.negativeCore.Fiber x) :
    inner ℂ (C.negativeCore.localTriv i ⟨x, v⟩).2
      (C.negativeCore.localTriv i ⟨x, w⟩).2 = inner ℂ v w :=
  C.negativeCore_coordChange_inner (C.indexAt x) i x v w

variable {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)]

/-- Exact compatibility with a supplied family of actual orthonormal
coframes. For the tangent bundle, this identifies the tangent representation
with its actual frame transitions; it is not a formal rank-four replacement. -/
def MatchesCoframes (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j,
    spinCTangentIsometry (C.transition i j x) = (q i x).symm.trans (q j x)

/-- Genuine Clifford covariance gives compatibility of the actual positive
symbol across bundle charts whose tangent transitions match the coframes. -/
theorem chiralSymbolPlus_overlap
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hq : C.MatchesCoframes q) (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (v : T x) (ψ : positiveSpinors) :
    C.negativeCore.coordChange i j x (chiralSymbolPlus (q i x v) ψ) =
      chiralSymbolPlus (q j x v) (C.positiveCore.coordChange i j x ψ) := by
  apply Subtype.ext
  change spinCFiberRepresentation (C.transition i j x) (fiberSymbol (q i x v) ψ) = _
  rw [spinCFiberRepresentation_covariance, hq i j x hx]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The corresponding overlap identity for the negative symbol. -/
theorem chiralSymbolMinus_overlap
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hq : C.MatchesCoframes q) (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (v : T x) (ψ : negativeSpinors) :
    C.positiveCore.coordChange i j x (chiralSymbolMinus (q i x v) ψ) =
      chiralSymbolMinus (q j x v) (C.negativeCore.coordChange i j x ψ) := by
  apply Subtype.ext
  change spinCFiberRepresentation (C.transition i j x) (fiberSymbol (q i x v) ψ) = _
  rw [spinCFiberRepresentation_covariance, hq i j x hx]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Actual fiberwise Clifford multiplication from the constructed positive
bundle into the constructed negative bundle. Its chart formula is proved
below from genuine spin-c covariance. -/
def bundleCliffordPlus
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : M) (v : T x) : C.positiveCore.Fiber x →ₗ[ℂ] C.negativeCore.Fiber x :=
  chiralSymbolPlus (q (C.indexAt x) x v)

/-- Actual fiberwise negative Clifford multiplication. -/
def bundleCliffordMinus
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : M) (v : T x) : C.negativeCore.Fiber x →ₗ[ℂ] C.positiveCore.Fiber x :=
  chiralSymbolMinus (q (C.indexAt x) x v)

/-- The constructed bundle operation has the expected Clifford symbol in
every chart, without a descent hypothesis. -/
theorem bundleCliffordPlus_localTriv
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hq : C.MatchesCoframes q) (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (v : T x) (ψ : C.positiveCore.Fiber x) :
    (C.negativeCore.localTriv i ⟨x, C.bundleCliffordPlus q x v ψ⟩).2 =
      chiralSymbolPlus (q i x v) (C.positiveCore.localTriv i ⟨x, ψ⟩).2 :=
  C.chiralSymbolPlus_overlap q hq (C.indexAt x) i x ⟨C.mem_baseSet_at x, hx⟩ v ψ

/-- Negative Clifford multiplication has the corresponding actual chart formula. -/
theorem bundleCliffordMinus_localTriv
    (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hq : C.MatchesCoframes q) (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (v : T x) (ψ : C.negativeCore.Fiber x) :
    (C.positiveCore.localTriv i ⟨x, C.bundleCliffordMinus q x v ψ⟩).2 =
      chiralSymbolMinus (q i x v) (C.negativeCore.localTriv i ⟨x, ψ⟩).2 :=
  C.chiralSymbolMinus_overlap q hq (C.indexAt x) i x ⟨C.mem_baseSet_at x, hx⟩ v ψ

end SpinCCocycle4

end
end IndexTheory.Index.Spin4
