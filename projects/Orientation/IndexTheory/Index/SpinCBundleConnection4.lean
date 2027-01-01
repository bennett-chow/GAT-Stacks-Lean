import IndexTheory.Index.SpinCBundleCore4
import IndexTheory.Index.SpinCRotor4
import IndexTheory.Index.SpinLocalDirac4
import DifferentialGeometry.Bundle.PartialMfderiv.Composition
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Connections on the actual spin-c cocycle bundles

The chart used to differentiate a section is fixed at the evaluation point.
Actual affine overlap laws for the connection coefficients then imply the
same local formula in every chart. In particular, operator intertwining is a
proved conclusion, never a field of the geometric data.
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

/-- The explicit affine coefficient law implies the actual `d+A` formula in
every bundle chart. No operator covariance is assumed. -/
theorem coreChartCovariantDerivative_localFormula
    (A : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (hA : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ X : TangentSpace I x,
      mvfderiv I (Z.coordChange i j) x X + (A j x X).comp (Z.coordChange i j x) =
        (Z.coordChange i j x).comp (A i x X))
    {s : ∀ x, Z.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, s y⟩ : TotalSpace F Z.Fiber)) x)
    (i : ι) (hx : x ∈ Z.baseSet i) (X : TangentSpace I x) :
    Z.coordChange (Z.indexAt x) i x (coreChartCovariantDerivative Z A s x X) =
      mvfderiv I (coreChartCoordinates Z i s) x X +
        A i x X (coreChartCoordinates Z i s x) := by
  let k := Z.indexAt x
  have hxk : x ∈ Z.baseSet k := Z.mem_baseSet_at x
  have hcoord := mdifferentiableAt_coreChartCoordinates Z hs k hxk
  have hU : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (Z.coordChange k i) x :=
    ((Z.contMDiffOn_coordChange (n := ∞) I k i).contMDiffAt
      (((Z.isOpen_baseSet k).inter (Z.isOpen_baseSet i)).mem_nhds ⟨hxk, hx⟩)).mdifferentiableAt
        (by simp)
  have heq : (fun y => Z.coordChange k i y (coreChartCoordinates Z k s y)) =ᶠ[𝓝 x]
      coreChartCoordinates Z i s := by
    filter_upwards [(Z.isOpen_baseSet k).mem_nhds hxk, (Z.isOpen_baseSet i).mem_nhds hx]
      with y hyk hyi
    exact coreChartCoordinates_overlap Z s k i y ⟨hyk, hyi⟩
  have hd : mvfderiv I (coreChartCoordinates Z i s) x =
      (Z.coordChange k i x).comp (mvfderiv I (coreChartCoordinates Z k s) x) +
        (ContinuousLinearMap.apply ℝ F (coreChartCoordinates Z k s x)).comp
          (mvfderiv I (Z.coordChange k i) x) := by
    rw [← hU.mvfderiv_clm_apply hcoord]
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hcoeff := congrArg (fun L : F →L[ℝ] F => L (show F from s x))
    (hA k i x ⟨hxk, hx⟩ X)
  change mvfderiv I (Z.coordChange k i) x X (s x) +
    A i x X (Z.coordChange k i x (s x)) = Z.coordChange k i x (A k x X (s x)) at hcoeff
  rw [coreChartCovariantDerivative_apply, map_add, hd]
  change Z.coordChange k i x (mvfderiv I (coreChartCoordinates Z k s) x X) +
    Z.coordChange k i x (A k x X (s x)) =
    (Z.coordChange k i x (mvfderiv I (coreChartCoordinates Z k s) x X) +
      mvfderiv I (Z.coordChange k i) x X (coreChartCoordinates Z k s x)) +
        A i x X (coreChartCoordinates Z i s x)
  have hsel : coreChartCoordinates Z k s x = s x := coreChartCoordinates_selected Z s x
  rw [hsel]
  change _ = _ + A i x X (Z.coordChange k i x (s x))
  rw [add_assoc, hcoeff]

end Core

namespace SpinCCocycle4

set_option backward.isDefEq.respectTransparency false in
/-- Canonical tangent transitions are smooth functions on the actual base:
their coefficients are reconstructed polynomially from the supplied spinor
matrices, so no additional regularity field is required. -/
theorem contMDiffOn_tangentAction (C : SpinCCocycle4 I M ι) (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) ∞
      (fun y => spinCTangentCLM (C.transition i j y)) (C.baseSet i ∩ C.baseSet j) := by
  intro x hx
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  have hU := (C.contMDiffOn_matrix i j) x hx
  have ha : ContMDiffWithinAt I 𝓘(ℝ, SpinMatrix) ∞
      (fun y => (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix)ᴴ)
      (C.baseSet i ∩ C.baseSet j) x := by
    have h : ContDiff ℝ ∞ spinAdjointCLM := by apply ContinuousLinearMap.contDiff
    exact h.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hU
  have hmul : ContDiff ℝ ∞ (complexMatrixMulCLM 4) := by
    apply ContinuousLinearMap.contDiff
  have hl : ContMDiffWithinAt I 𝓘(ℝ, SpinMatrix) ∞ (fun y =>
      (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix) * symbol v)
      (C.baseSet i ∩ C.baseSet j) x :=
    (hmul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hU).clm_apply contMDiffWithinAt_const
  have hm : ContMDiffWithinAt I 𝓘(ℝ, SpinMatrix) ∞ (fun y =>
      (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix) * symbol v *
        (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix)ᴴ)
      (C.baseSet i ∩ C.baseSet j) x :=
    (hmul.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hl).clm_apply ha
  have hleft : ContDiff ℝ ∞ spinSymbolLeftInverse := by
    apply ContinuousLinearMap.contDiff
  simpa only [Function.comp_def, spinCTangentCLM_from_matrix] using
    hleft.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hm

end SpinCCocycle4

section ManifoldTransition

variable [I.Boundaryless]

private theorem differentiableAt_in_base_chart
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) :
    DifferentiableAt ℝ (fun z => f ((extChartAt I x).symm z)) ((extChartAt I x) x) := by
  simpa only [writtenInExtChartAt, mfld_simps, I.range_eq_univ,
    differentiableWithinAt_univ, Function.comp_def] using hf.differentiableWithinAt_writtenInExtChartAt

private theorem mvfderiv_in_base_chart
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, W) f x)
    (X : TangentSpace I x) :
    mvfderiv I f x X =
      fderiv ℝ (fun z => f ((extChartAt I x).symm z)) ((extChartAt I x) x)
        (tangentSpaceCastModel I x X) := by
  change mfderiv I 𝓘(ℝ, W) f x X = _
  rw [hf.mfderiv_abuse]
  simp only [writtenInExtChartAt, mfld_simps, I.range_eq_univ, fderivWithin_univ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The genuine differentiated spin-c connection transformation on an
arbitrary boundaryless real manifold. This transports the proved Cartan
moving-frame identity through an actual base chart. -/
theorem spinCMatrix_connection_transition_mvfderiv {g : M → CliffordSpinC4} {x : M}
    (hU : MDifferentiableAt I 𝓘(ℝ, SpinMatrix)
      (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => spinCTangentCLM (g y)) x)
    (hδ : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (spinCDeterminant (g y) : ℂ)) x)
    (X : TangentSpace I x)
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (a : ℂ) :
    mvfderiv I (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X +
      spinCMatrix (rotationCoefficients
        (spinCTangentConjugate (g x) T -
          (mvfderiv I (fun y => spinCTangentCLM (g y)) x X).comp (spinCTangentCLM (g x)⁻¹)),
        a - (spinCDeterminant (g x) : ℂ)⁻¹ *
          mvfderiv I (fun y => (spinCDeterminant (g y) : ℂ)) x X) *
        (spinCMatrixRepresentation (g x) : SpinMatrix) =
      (spinCMatrixRepresentation (g x) : SpinMatrix) * spinCMatrix (rotationCoefficients T, a) := by
  let g' : E → CliffordSpinC4 := fun z => g ((extChartAt I x).symm z)
  have hg : g' ((extChartAt I x) x) = g x := by
    dsimp only [g']
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have h := spinCMatrix_connection_transition
    (g := g') (differentiableAt_in_base_chart hU) (differentiableAt_in_base_chart hR)
    (tangentSpaceCastModel I x X) hT a
  rw [mvfderiv_in_base_chart hU, mvfderiv_in_base_chart hR, mvfderiv_in_base_chart hδ]
  simpa only [spinCTangentLogDerivative, spinCDeterminantLogDerivative, hg] using h

end ManifoldTransition

private theorem matrix_mem_chirality_eigenspace (A : SpinMatrix)
    (hA : chirality * A = A * chirality) (eigenvalue : ℂ) {ψ : SpinorFiber}
    (hψ : ψ ∈ fiberChirality.eigenspace eigenvalue) :
    A.toEuclideanLin ψ ∈ fiberChirality.eigenspace eigenvalue := by
  rw [Module.End.mem_eigenspace_iff] at hψ ⊢
  have h := congrArg (fun B : SpinMatrix => B.toEuclideanLin ψ) hA
  simp only [Matrix.toLpLin_mul_same] at h
  change fiberChirality (A.toEuclideanLin ψ) = A.toEuclideanLin (fiberChirality ψ) at h
  rw [h, hψ, map_smul]

private theorem positiveActionMatrixCLM_coe (A : SpinMatrix)
    (hA : chirality * A = A * chirality) (ψ : positiveSpinors) :
    (positiveActionMatrixCLM A ψ : SpinorFiber) = A.toEuclideanLin ψ := by
  let z : positiveSpinors := ⟨A.toEuclideanLin ψ,
    matrix_mem_chirality_eigenspace A hA 1 ψ.property⟩
  exact congrArg Subtype.val (positiveSpinorEquiv.apply_symm_apply z)

private theorem negativeActionMatrixCLM_coe (A : SpinMatrix)
    (hA : chirality * A = A * chirality) (ψ : negativeSpinors) :
    (negativeActionMatrixCLM A ψ : SpinorFiber) = A.toEuclideanLin ψ := by
  let z : negativeSpinors := ⟨A.toEuclideanLin ψ,
    matrix_mem_chirality_eigenspace A hA (-1) ψ.property⟩
  exact congrArg Subtype.val (negativeSpinorEquiv.apply_symm_apply z)

private def positiveRealExtract : SpinMatrix →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
  (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ).comp
    positiveActionMatrixCLM

private def negativeRealExtract : SpinMatrix →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
  (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ).comp
    negativeActionMatrixCLM

private theorem positiveRealExtract_mul (A B : SpinMatrix)
    (hB : chirality * B = B * chirality) :
    positiveRealExtract (A * B) = (positiveRealExtract A).comp (positiveRealExtract B) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change positiveSpinorEquiv (positiveProjection ((A * B).toEuclideanLin ψ)) =
    positiveSpinorEquiv (positiveProjection (A.toEuclideanLin
      (positiveActionMatrixCLM B ψ : SpinorFiber)))
  rw [positiveActionMatrixCLM_coe B hB, Matrix.toLpLin_mul_same]
  rfl

private theorem negativeRealExtract_mul (A B : SpinMatrix)
    (hB : chirality * B = B * chirality) :
    negativeRealExtract (A * B) = (negativeRealExtract A).comp (negativeRealExtract B) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change negativeSpinorEquiv (negativeProjection ((A * B).toEuclideanLin ψ)) =
    negativeSpinorEquiv (negativeProjection (A.toEuclideanLin
      (negativeActionMatrixCLM B ψ : SpinorFiber)))
  rw [negativeActionMatrixCLM_coe B hB, Matrix.toLpLin_mul_same]
  rfl

private theorem mvfderiv_clm_comp_apply
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : W →L[ℝ] Q) {f : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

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
  spinCMatrixCLM.comp (((rotationCoefficients.comp (A.tangentForm i x))).prod (A.determinantForm i x))

/-- Restriction of the actual connection matrix to positive spinors. -/
def positiveForm (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
  positiveRealExtract.comp (A.matrixForm i x)

/-- Restriction to the negative spinor eigenspace. -/
def negativeForm (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
  negativeRealExtract.comp (A.matrixForm i x)

variable [I.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
/-- The actual spinor coefficient transition law follows from the supplied
Cartan and determinant overlap laws. -/
theorem matrixForm_overlap (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix)) x X +
      A.matrixForm j x X * (spinCMatrixRepresentation (C.transition i j x) : SpinMatrix) =
      (spinCMatrixRepresentation (C.transition i j x) : SpinMatrix) * A.matrixForm i x X := by
  have hnhds := ((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx
  have hU := ((C.contMDiffOn_matrix i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hR := ((C.contMDiffOn_tangentAction i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hδ := ((C.contMDiffOn_determinant i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  change _ + spinCMatrix (rotationCoefficients (A.tangentForm j x X), A.determinantForm j x X) * _ = _
  rw [A.tangent_overlap i j x hx X, A.determinant_overlap i j x hx X]
  exact spinCMatrix_connection_transition_mvfderiv hU hR hδ X (A.tangent_skew i x hx.1 X)
    (A.determinantForm i x X)

private theorem positiveRealExtract_transition (g : CliffordSpinC4) :
    positiveRealExtract (spinCMatrixRepresentation g) =
      (spinCPositiveEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := by
  change (positiveActionMatrixCLM (spinCMatrixRepresentation g)).restrictScalars ℝ = _
  rw [positiveActionMatrixCLM_spinC]

private theorem negativeRealExtract_transition (g : CliffordSpinC4) :
    negativeRealExtract (spinCMatrixRepresentation g) =
      (spinCNegativeEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := by
  change (negativeActionMatrixCLM (spinCMatrixRepresentation g)).restrictScalars ℝ = _
  rw [negativeActionMatrixCLM_spinC]

set_option backward.isDefEq.respectTransparency false in
/-- The positive chiral connection coefficients satisfy the actual affine
transition law, derived by restricting the proved matrix identity. -/
theorem positiveForm_overlap (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (X : TangentSpace I x) :
    mvfderiv I (C.positiveRealCore.coordChange i j) x X +
      (A.positiveForm j x X).comp (C.positiveRealCore.coordChange i j x) =
      (C.positiveRealCore.coordChange i j x).comp (A.positiveForm i x X) := by
  have hU := ((C.contMDiffOn_matrix i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  have h := congrArg positiveRealExtract (A.matrixForm_overlap i j x hx X)
  rw [map_add, positiveRealExtract_mul _ _ (spinCMatrixRepresentation_chirality _),
    positiveRealExtract_mul _ _ hB] at h
  rw [← mvfderiv_clm_comp_apply positiveRealExtract hU X] at h
  have htr : C.positiveRealCore.coordChange i j = fun y =>
      (spinCPositiveEquiv (C.transition i j y)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := rfl
  rw [htr]
  simpa only [positiveRealExtract_transition, positiveForm, ContinuousLinearMap.comp_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- The negative chiral coefficient law comes from the same genuine
spin-c connection, with no separately postulated operator covariance. -/
theorem negativeForm_overlap (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (X : TangentSpace I x) :
    mvfderiv I (C.negativeRealCore.coordChange i j) x X +
      (A.negativeForm j x X).comp (C.negativeRealCore.coordChange i j x) =
      (C.negativeRealCore.coordChange i j x).comp (A.negativeForm i x X) := by
  have hU := ((C.contMDiffOn_matrix i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  have h := congrArg negativeRealExtract (A.matrixForm_overlap i j x hx X)
  rw [map_add, negativeRealExtract_mul _ _ (spinCMatrixRepresentation_chirality _),
    negativeRealExtract_mul _ _ hB] at h
  rw [← mvfderiv_clm_comp_apply negativeRealExtract hU X] at h
  have htr : C.negativeRealCore.coordChange i j = fun y =>
      (spinCNegativeEquiv (C.transition i j y)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := rfl
  rw [htr]
  simpa only [negativeRealExtract_transition, negativeForm, ContinuousLinearMap.comp_apply] using h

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

/-- In every positive spinor chart the descended connection is exactly the
fixed-chart derivative plus the induced spin-c matrix one-form. -/
theorem positiveCovariantDerivative_localFormula
    {s : ∀ x, C.positiveCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.positiveCore.localTriv i ⟨x, A.positiveCovariantDerivative s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.positiveRealCore i s) x X +
        A.positiveForm i x X (coreChartCoordinates C.positiveRealCore i s x) :=
  coreChartCovariantDerivative_localFormula C.positiveRealCore A.positiveForm
    A.positiveForm_overlap hs i hx X

/-- The actual negative bundle connection has the same chart-independent
construction with the negative chiral action. -/
theorem negativeCovariantDerivative_localFormula
    {s : ∀ x, C.negativeCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.negativeCore.localTriv i ⟨x, A.negativeCovariantDerivative s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.negativeRealCore i s) x X +
        A.negativeForm i x X (coreChartCoordinates C.negativeRealCore i s x) :=
  coreChartCovariantDerivative_localFormula C.negativeRealCore A.negativeForm
    A.negativeForm_overlap hs i hx X

/-- The connection operator on the weight-two determinant line is scalar
multiplication by the supplied determinant connection one-form. -/
def determinantOperatorForm (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.lsmul ℝ ℂ).comp (A.determinantForm i x)

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual determinant-line coefficient law follows from the character's
differentiated overlap law. -/
theorem determinantOperatorForm_overlap (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    mvfderiv I (C.determinantRealCore.coordChange i j) x X +
      (A.determinantOperatorForm j x X).comp (C.determinantRealCore.coordChange i j x) =
      (C.determinantRealCore.coordChange i j x).comp (A.determinantOperatorForm i x X) := by
  have hδ := ((C.contMDiffOn_determinant i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have htr : C.determinantRealCore.coordChange i j = fun y =>
      ContinuousLinearMap.lsmul ℝ ℂ (spinCDeterminant (C.transition i j y) : ℂ) := by
    funext y
    rfl
  rw [htr, mvfderiv_clm_comp_apply _ hδ X]
  apply ContinuousLinearMap.ext
  intro z
  change mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
    A.determinantForm j x X * ((spinCDeterminant (C.transition i j x) : ℂ) * z) =
    (spinCDeterminant (C.transition i j x) : ℂ) * (A.determinantForm i x X * z)
  rw [A.determinant_overlap i j x hx X]
  have hn : (spinCDeterminant (C.transition i j x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp
  ring

private instance determinantRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

private instance determinantFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The actual connection on the determinant line of the same cocycle. -/
def determinantCovariantDerivative : CovariantDerivative I ℂ C.determinantCore.Fiber :=
  coreChartCovariantDerivative C.determinantRealCore A.determinantOperatorForm

omit [I.Boundaryless] in
/-- Every determinant-line chart has the supplied scalar connection form. -/
theorem determinantCovariantDerivative_localFormula
    {s : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.determinantCore.localTriv i ⟨x, A.determinantCovariantDerivative s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.determinantRealCore i s) x X +
        A.determinantForm i x X * coreChartCoordinates C.determinantRealCore i s x :=
  coreChartCovariantDerivative_localFormula C.determinantRealCore A.determinantOperatorForm
    A.determinantOperatorForm_overlap hs i hx X

omit [I.Boundaryless] in
private theorem mvfderiv_complex_smul_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : M → ℂ} {s : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s x) (X : TangentSpace I x) :
    mvfderiv I (fun y => f y • s y) x X =
      f x • mvfderiv I s x X + mvfderiv I f x X • s x := by
  let L : ℂ →L[ℝ] (F →L[ℝ] F) := ContinuousLinearMap.lsmul ℝ ℂ
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hLf : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (fun y => L (f y)) x :=
    (hL.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x hf
  have h := congrArg (fun D => D X) (hLf.mvfderiv_clm_apply hs)
  change mvfderiv I (fun y => f y • s y) x X =
    f x • mvfderiv I s x X + mvfderiv I (fun y => L (f y)) x X (s x) at h
  rw [mvfderiv_clm_comp_apply L hf X] at h
  exact h

omit [I.Boundaryless] in
/-- The positive connection obeys the complex Leibniz rule on the real base,
so its scalar restriction has retained the original complex bundle structure. -/
theorem positiveCovariantDerivative_complex_leibniz
    {s : ∀ x, C.positiveCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    A.positiveCovariantDerivative (f • s) x X =
      f x • A.positiveCovariantDerivative s x X + mvfderiv I f x X • s x := by
  let Z := C.positiveRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have hsmul : coreChartCoordinates Z (Z.indexAt x) (f • s) =
      fun y => f y • coreChartCoordinates Z (Z.indexAt x) s y := by
    funext y
    exact (C.positiveCore.coordChange (C.indexAt y) (C.indexAt x) y).map_smul (f y) (s y)
  have hsel : coreChartCoordinates Z (Z.indexAt x) s x = (show positiveSpinors from s x) :=
    coreChartCoordinates_selected Z s x
  change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (f • s)) x X +
    positiveActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (f x • (show positiveSpinors from s x)) = _
  rw [hsmul, mvfderiv_complex_smul_apply hf hs' X, map_smul, hsel]
  change f x • mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      mvfderiv I f x X • (show positiveSpinors from s x) +
        f x • positiveActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x) =
    f x • (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      positiveActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x)) +
        mvfderiv I f x X • (show positiveSpinors from s x)
  rw [smul_add]
  abel

omit [I.Boundaryless] in
/-- The same complex Leibniz rule holds for negative spinors. -/
theorem negativeCovariantDerivative_complex_leibniz
    {s : ∀ x, C.negativeCore.Fiber x} {f : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    A.negativeCovariantDerivative (f • s) x X =
      f x • A.negativeCovariantDerivative s x X + mvfderiv I f x X • s x := by
  let Z := C.negativeRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have hsmul : coreChartCoordinates Z (Z.indexAt x) (f • s) =
      fun y => f y • coreChartCoordinates Z (Z.indexAt x) s y := by
    funext y
    exact (C.negativeCore.coordChange (C.indexAt y) (C.indexAt x) y).map_smul (f y) (s y)
  have hsel : coreChartCoordinates Z (Z.indexAt x) s x = (show negativeSpinors from s x) :=
    coreChartCoordinates_selected Z s x
  change mvfderiv I (coreChartCoordinates Z (Z.indexAt x) (f • s)) x X +
    negativeActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (f x • (show negativeSpinors from s x)) = _
  rw [hsmul, mvfderiv_complex_smul_apply hf hs' X, map_smul, hsel]
  change f x • mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      mvfderiv I f x X • (show negativeSpinors from s x) +
        f x • negativeActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x) =
    f x • (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      negativeActionMatrixCLM (A.matrixForm (Z.indexAt x) x X) (s x)) +
        mvfderiv I f x X • (show negativeSpinors from s x)
  rw [smul_add]
  abel

omit [I.Boundaryless] in
/-- The actual positive connection coefficients are skew-Hermitian. -/
theorem positiveForm_inner (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (X : TangentSpace I x) (ψ φ : positiveSpinors) :
    inner ℂ (A.positiveForm i x X ψ) φ + inner ℂ ψ (A.positiveForm i x X φ) = 0 := by
  change inner ℂ (positiveActionMatrixCLM (A.matrixForm i x X) ψ : SpinorFiber) (φ : SpinorFiber) +
    inner ℂ (ψ : SpinorFiber) (positiveActionMatrixCLM (A.matrixForm i x X) φ : SpinorFiber) = 0
  have hc : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  rw [positiveActionMatrixCLM_coe _ hc, positiveActionMatrixCLM_coe _ hc]
  exact spinCAction_inner _ (A.determinant_imaginary i x hx X) ψ φ

omit [I.Boundaryless] in
/-- The negative coefficients satisfy the same Hermitian cancellation. -/
theorem negativeForm_inner (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (X : TangentSpace I x) (ψ φ : negativeSpinors) :
    inner ℂ (A.negativeForm i x X ψ) φ + inner ℂ ψ (A.negativeForm i x X φ) = 0 := by
  change inner ℂ (negativeActionMatrixCLM (A.matrixForm i x X) ψ : SpinorFiber) (φ : SpinorFiber) +
    inner ℂ (ψ : SpinorFiber) (negativeActionMatrixCLM (A.matrixForm i x X) φ : SpinorFiber) = 0
  have hc : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  rw [negativeActionMatrixCLM_coe _ hc, negativeActionMatrixCLM_coe _ hc]
  exact spinCAction_inner _ (A.determinant_imaginary i x hx X) ψ φ

private theorem mvfderiv_complex_inner_apply
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {s t : M → F} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s x)
    (ht : MDifferentiableAt I 𝓘(ℝ, F) t x) (X : TangentSpace I x) :
    mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (mvfderiv I s x X) (t x) + inner ℂ (s x) (mvfderiv I t x X) := by
  have hi : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => inner ℂ (s y) (t y)) x :=
    ((contDiff_inner (𝕜 := ℂ) (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp x (hs.prodMk_space ht)
  rw [mvfderiv_in_base_chart hi, mvfderiv_in_base_chart hs, mvfderiv_in_base_chart ht]
  simpa only [(extChartAt I x).left_inv (mem_extChartAt_source x), add_comm] using
    fderiv_inner_apply ℂ (differentiableAt_in_base_chart hs)
      (differentiableAt_in_base_chart ht) (tangentSpaceCastModel I x X)

/-- The descended positive spinor connection preserves the actual fiberwise
Hermitian metric. -/
theorem positiveCovariantDerivative_metric
    {s t : ∀ x, C.positiveCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, t y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (A.positiveCovariantDerivative s x X) (t x) +
        inner ℂ (s x) (A.positiveCovariantDerivative t x X) := by
  let Z := C.positiveRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have ht' := mdifferentiableAt_coreChartCoordinates Z ht _ (Z.mem_baseSet_at x)
  have heq : (fun y => inner ℂ (s y) (t y)) = fun y =>
      inner ℂ (coreChartCoordinates Z (Z.indexAt x) s y)
        (coreChartCoordinates Z (Z.indexAt x) t y) :=
    funext fun y => (C.positiveLocalTriv_inner (Z.indexAt x) y (s y) (t y)).symm
  have hss : coreChartCoordinates Z (Z.indexAt x) s x = (show positiveSpinors from s x) :=
    coreChartCoordinates_selected Z s x
  have htt : coreChartCoordinates Z (Z.indexAt x) t x = (show positiveSpinors from t x) :=
    coreChartCoordinates_selected Z t x
  rw [heq, mvfderiv_complex_inner_apply hs' ht' X, hss, htt]
  change _ = inner ℂ (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      A.positiveForm (Z.indexAt x) x X (s x)) (show positiveSpinors from t x) +
    inner ℂ (show positiveSpinors from s x)
      (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) t) x X +
        A.positiveForm (Z.indexAt x) x X (t x))
  rw [inner_add_left, inner_add_right]
  have ha := A.positiveForm_inner (Z.indexAt x) x (Z.mem_baseSet_at x) X (s x) (t x)
  linear_combination -ha

/-- The descended negative spinor connection preserves the actual fiberwise
Hermitian metric. -/
theorem negativeCovariantDerivative_metric
    {s t : ∀ x, C.negativeCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (ht : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, t y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (A.negativeCovariantDerivative s x X) (t x) +
        inner ℂ (s x) (A.negativeCovariantDerivative t x X) := by
  let Z := C.negativeRealCore
  have hs' := mdifferentiableAt_coreChartCoordinates Z hs _ (Z.mem_baseSet_at x)
  have ht' := mdifferentiableAt_coreChartCoordinates Z ht _ (Z.mem_baseSet_at x)
  have heq : (fun y => inner ℂ (s y) (t y)) = fun y =>
      inner ℂ (coreChartCoordinates Z (Z.indexAt x) s y)
        (coreChartCoordinates Z (Z.indexAt x) t y) :=
    funext fun y => (C.negativeLocalTriv_inner (Z.indexAt x) y (s y) (t y)).symm
  have hss : coreChartCoordinates Z (Z.indexAt x) s x = (show negativeSpinors from s x) :=
    coreChartCoordinates_selected Z s x
  have htt : coreChartCoordinates Z (Z.indexAt x) t x = (show negativeSpinors from t x) :=
    coreChartCoordinates_selected Z t x
  rw [heq, mvfderiv_complex_inner_apply hs' ht' X, hss, htt]
  change _ = inner ℂ (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) s) x X +
      A.negativeForm (Z.indexAt x) x X (s x)) (show negativeSpinors from t x) +
    inner ℂ (show negativeSpinors from s x)
      (mvfderiv I (coreChartCoordinates Z (Z.indexAt x) t) x X +
        A.negativeForm (Z.indexAt x) x X (t x))
  rw [inner_add_left, inner_add_right]
  have ha := A.negativeForm_inner (Z.indexAt x) x (Z.mem_baseSet_at x) X (s x) (t x)
  linear_combination -ha

end SpinCConnectionForms4

end
end IndexTheory.Index.Spin4
