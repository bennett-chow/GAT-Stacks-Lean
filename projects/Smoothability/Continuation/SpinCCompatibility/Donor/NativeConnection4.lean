import Continuation.SpinCCompatibility.Donor.SpinCBundleCore4
import Continuation.SpinCCompatibility.Donor.InfinitesimalSpin4
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Exact selected-chart donor connection definitions

Every geometric law in SpinCConnectionForms4 is retained. The generic proofs of
affine descent are outside this slice; the selected connection construction
retains its proved covariant-derivative laws and unchanged body.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

section Core

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]

/-- Section coordinates in a fixed actual bundle chart. The index is held
fixed when the base point varies. -/
def coreChartCoordinates (i : ι) (s : ∀ x, Z.Fiber x) (y : M) : F :=
  (Z.localTriv i ⟨y, s y⟩).2

/-- The coordinates of a genuine bundle section obey the core's actual
transition law. -/
theorem coreChartCoordinates_overlap (s : ∀ x, Z.Fiber x) (i j : ι) (x : M)
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
    Z.coordChange i j x (coreChartCoordinates Z i s x) = coreChartCoordinates Z j s x :=
  Z.coordChange_comp (Z.indexAt x) i j x ⟨⟨Z.mem_baseSet_at x, hx.1⟩, hx.2⟩ (s x)

/-- The selected chart is the identity on the model of its own fiber. -/
theorem coreChartCoordinates_selected (s : ∀ x, Z.Fiber x) (x : M) :
    coreChartCoordinates Z (Z.indexAt x) s x = s x :=
  Z.coordChange_self _ _ (Z.mem_baseSet_at x) _

/-- A section differentiable as an actual bundle section has differentiable
coordinates in each chart containing the point. -/
theorem mdifferentiableAt_coreChartCoordinates {s : ∀ x, Z.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, s y⟩ : TotalSpace F Z.Fiber)) x)
    (i : ι) (hx : x ∈ Z.baseSet i) :
    MDifferentiableAt I 𝓘(ℝ, F) (coreChartCoordinates Z i s) x := by
  let : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  exact ((Z.localTriv i).mdifferentiableAt_section_iff I s hx).mp hs

variable [∀ x, IsTopologicalAddGroup (Z.Fiber x)] [∀ x, ContinuousSMul ℝ (Z.Fiber x)]

/-- The selected-chart construction is an actual covariant derivative. Its
Leibniz rule follows from differentiating coordinates with the index fixed.
Affine coefficient compatibility is used below to prove independence from
the selected chart; it is not needed for this pointwise construction. -/
def coreChartCovariantDerivative
    (A : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F)) :
    CovariantDerivative I F Z.Fiber where
  toFun s x :=
    let L : TangentSpace I x →L[ℝ] F :=
      mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x +
        (ContinuousLinearMap.apply ℝ F (show F from s x)).comp (A (Z.indexAt x) x)
    show TangentSpace I x →L[ℝ] Z.Fiber x from L
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s t x hs ht _
      have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
      have ht' := mdifferentiableAt_coreChartCoordinates Z ht _ (Z.mem_baseSet_at x)
      have hadd : coreChartCoordinates Z (Z.indexAt x) (s + t) =
          coreChartCoordinates Z (Z.indexAt x) s + coreChartCoordinates Z (Z.indexAt x) t := by
        funext y
        exact map_add (Z.coordChange (Z.indexAt y) (Z.indexAt x) y) (s y) (t y)
      apply ContinuousLinearMap.ext
      intro X
      change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (s + t)) x X +
        A (Z.indexAt x) x X ((show F from s x) + (show F from t x)) =
        (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X + A (Z.indexAt x) x X (s x)) +
        (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) t) x X + A (Z.indexAt x) x X (t x))
      rw [hadd, mvfderiv_add hs' ht']
      rw [(A (Z.indexAt x) x X).map_add]
      simp only [add_apply]
      abel
    · intro s f x hs hf _
      have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
      have hsmul : coreChartCoordinates Z (Z.indexAt x) (f • s) =
          f • coreChartCoordinates Z (Z.indexAt x) s := by
        funext y
        exact map_smul (Z.coordChange (Z.indexAt y) (Z.indexAt x) y) (f y) (s y)
      apply ContinuousLinearMap.ext
      intro X
      change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (f • s)) x X +
        A (Z.indexAt x) x X (f x • (show F from s x)) =
        f x • (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
          A (Z.indexAt x) x X (s x)) + mvfderiv I f x X • (show F from s x)
      rw [hsmul, mvfderiv_smul hf hs']
      rw [(A (Z.indexAt x) x X).map_smul]
      rw [coreChartCoordinates_selected]
      change f x • mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
        mvfderiv I f x X • (show F from s x) + f x • A (Z.indexAt x) x X (s x) = _
      rw [smul_add]
      abel

/-- Explicit selected-chart expression for the constructed connection. -/
theorem coreChartCovariantDerivative_apply
    (A : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (s : ∀ x, Z.Fiber x) (x : M) (X : TangentSpace I x) :
    coreChartCovariantDerivative Z A s x X =
      mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
        A (Z.indexAt x) x X (s x) := rfl

end Core

private def positiveRealExtract : SpinMatrix →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
  (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ).comp
    positiveActionMatrixCLM

private def negativeRealExtract : SpinMatrix →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
  (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ).comp
    negativeActionMatrixCLM

/-- Compatible unitary spin-c connection coefficients on the actual cover.
These are geometric one-forms and their differentiated Cartan/determinant
overlap laws. The structure contains no descended operator or connection.
Producing its tangent part from Levi–Civita is a separate geometric adapter. -/
structure SpinCConnectionForms4 (C : SpinCCocycle4 I M ι) where
  tangentForm : ι → ∀ x : M, TangentSpace I x →L[ℝ]
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
  determinantForm : ι → ∀ x : M, TangentSpace I x →L[ℝ] ℂ
  tangent_skew : ∀ i, ∀ x ∈ C.baseSet i, ∀ X : TangentSpace I x,
    tangentForm i x X ∈ skewAdjoint.submodule ℝ _
  determinant_imaginary : ∀ i, ∀ x ∈ C.baseSet i, ∀ X : TangentSpace I x,
    star (determinantForm i x X) = -determinantForm i x X
  tangent_overlap : ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I x,
    tangentForm j x X = spinCTangentConjugate (C.transition i j x) (tangentForm i x X) -
      (mvfderiv I (fun y => spinCTangentCLM (C.transition i j y)) x X).comp
        (spinCTangentCLM (C.transition i j x)⁻¹)
  determinant_overlap : ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I x,
    determinantForm j x X = determinantForm i x X -
      (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X

namespace SpinCConnectionForms4

variable {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

/-- The actual full spinor connection matrix one-form, with determinant
coefficient one half through the existing `spinCMatrix`. -/
def matrixForm (i : ι) (x : M) : TangentSpace I x →L[ℝ] SpinMatrix :=
  spinCMatrixCLM.comp
    (((rotationCoefficients.comp (A.tangentForm i x))).prod (A.determinantForm i x))

/-- Restriction of the actual connection matrix to positive spinors. -/
def positiveForm (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
  positiveRealExtract.comp (A.matrixForm i x)

/-- Restriction to the negative spinor eigenspace. -/
def negativeForm (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
  negativeRealExtract.comp (A.matrixForm i x)

private instance positiveRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup positiveSpinors)

private instance negativeRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup negativeSpinors)

private instance positiveRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.positiveRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ positiveSpinors)

private instance negativeRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.negativeRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ negativeSpinors)

/-- The positive connection on the exact previously constructed bundle.
Its real Leibniz rule is part of the actual `CovariantDerivative` structure. -/
def positiveCovariantDerivative : CovariantDerivative I positiveSpinors C.positiveCore.Fiber :=
  coreChartCovariantDerivative C.positiveRealCore A.positiveForm

/-- The negative connection on the same supplied spin-c cocycle. -/
def negativeCovariantDerivative : CovariantDerivative I negativeSpinors C.negativeCore.Fiber :=
  coreChartCovariantDerivative C.negativeRealCore A.negativeForm


end SpinCConnectionForms4
end
end IndexTheory.Index.Spin4
