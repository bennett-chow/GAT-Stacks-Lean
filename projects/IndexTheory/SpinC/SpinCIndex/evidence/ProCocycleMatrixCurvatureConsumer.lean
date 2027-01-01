import SpinCIndex.evidence.ProLocalCurvatureConsumer
import SpinCIndex.evidence.ProPairedCurvatureConsumer

/-! Differentiate the original spin-c cocycle connection matrix on the
manifold, with the moving-field bracket. The output uses the actual tangent
Cartan expression and the same determinant derivative with factor one half.
No metric-curvature or determinant-curvature identification is assumed here. -/

noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalCurvatureConsumer
open scoped Manifold ContDiff Topology Matrix
namespace IndexTheory.SpinCIndex.ProCocycleMatrixCurvatureConsumer
private local instance : NormedAddCommGroup SpinMatrix := Matrix.normedAddCommGroup
private local instance : NormedSpace ℝ SpinMatrix := Matrix.normedSpace

private local instance : NormedAddCommGroup (positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible
    exact ContinuousLinearMap.toNormedAddCommGroup (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible
    exact ContinuousLinearMap.toNormedSpace (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible
    exact ContinuousLinearMap.toNormedAddCommGroup (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible
    exact ContinuousLinearMap.toNormedSpace (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_clm_apply {W Q : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : W →L[ℝ] Q) {f : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

/-- The infinitesimal spin-c action carries the actual differentiated Cartan
expression to the matrix commutator, retaining the supplied bracket term. -/
theorem spinCMatrix_cartan
    {u v : M → SpinCCoefficients} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) u x)
    (hv : MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) v x)
    (X Y : TangentSpace I x) (w : SpinCCoefficients) :
    mvfderiv I (fun y => spinCMatrix (v y)) x X -
      mvfderiv I (fun y => spinCMatrix (u y)) x Y +
      spinCMatrix (u x) * spinCMatrix (v x) -
      spinCMatrix (v x) * spinCMatrix (u x) - spinCMatrix w =
      spinCMatrix (mvfderiv I v x X - mvfderiv I u x Y +
        spinCBracket (u x) (v x) - w) := by
  change mvfderiv I (fun y => spinCMatrixCLM (v y)) x X -
    mvfderiv I (fun y => spinCMatrixCLM (u y)) x Y +
    spinCMatrix (u x) * spinCMatrix (v x) -
    spinCMatrix (v x) * spinCMatrix (u x) - spinCMatrix w = _
  have hdv : mvfderiv I (fun y => spinCMatrixCLM (v y)) x X =
      spinCMatrixCLM (mvfderiv I v x X) :=
    mvfderiv_clm_apply (I := I) spinCMatrixCLM hv X
  have hdu : mvfderiv I (fun y => spinCMatrixCLM (u y)) x Y =
      spinCMatrixCLM (mvfderiv I u x Y) :=
    mvfderiv_clm_apply (I := I) spinCMatrixCLM hu Y
  rw [hdv, hdu]
  change _ = spinCMatrixCLM (_ - _)
  rw [map_sub, map_add, map_sub]
  change _ = (spinCMatrix (mvfderiv I v x X) - spinCMatrix (mvfderiv I u x Y)) +
    spinCMatrix (spinCBracket (u x) (v x)) - spinCMatrix w
  rw [spinCMatrix_lie]
  have happly (a : SpinCCoefficients) : spinCMatrixCLM a = spinCMatrix a := rfl
  simp only [happly]
  abel

variable {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

private def actualCoefficients (i : ι) (X : ∀ y : M, TangentSpace I y) (y : M) :
    SpinCCoefficients :=
  (rotationCoefficients (A.tangentForm i y (X y)), A.determinantForm i y (X y))

private theorem actualCoefficients_mdiff
    (i : ι) (X : ∀ y : M, TangentSpace I y) {x : M}
    (hT : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (X y)) x)
    (hα : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (X y)) x) :
    MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) (actualCoefficients A i X) x :=
  by
    apply (mdifferentiableAt_prod_module_iff _).mpr
    exact ⟨((rotationCoefficients.contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt
      (by simp)).comp x hT, hα⟩

private theorem actualCoefficients_mvfderiv
    (i : ι) (X : ∀ y : M, TangentSpace I y) {x : M}
    (hT : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (X y)) x)
    (hα : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (X y)) x)
    (Y : TangentSpace I x) :
    mvfderiv I (actualCoefficients A i X) x Y =
      (rotationCoefficients (mvfderiv I (fun y => A.tangentForm i y (X y)) x Y),
        mvfderiv I (fun y => A.determinantForm i y (X y)) x Y) := by
  have hc := actualCoefficients_mdiff A i X hT hα
  apply Prod.ext
  · have h := mvfderiv_clm_apply (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ℂ) hc Y
    change mvfderiv I (fun y => rotationCoefficients (A.tangentForm i y (X y))) x Y =
      (mvfderiv I (actualCoefficients A i X) x Y).1 at h
    rw [← h, mvfderiv_clm_apply rotationCoefficients hT Y]
  · exact (mvfderiv_clm_apply (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ℂ) hc Y).symm

/-- Cartan curvature of the SAME full cocycle matrix. The tangent and determinant
terms are differentiated original forms, not independently supplied curvatures.
Skewness comes from the actual spin-c connection data on this chart. -/
theorem originalMatrixForm_curvature
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (X Y : ∀ y : M, TangentSpace I y)
    (hTX : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (X y)) x)
    (hTY : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (Y y)) x)
    (hαX : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (X y)) x)
    (hαY : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (Y y)) x) :
    mvfderiv I (fun y => A.matrixForm i y (Y y)) x (X x) -
      mvfderiv I (fun y => A.matrixForm i y (X y)) x (Y x) +
      A.matrixForm i x (X x) * A.matrixForm i x (Y x) -
      A.matrixForm i x (Y x) * A.matrixForm i x (X x) -
      A.matrixForm i x (VectorField.mlieBracket I X Y x) =
      spinCMatrix
        (rotationCoefficients
          (mvfderiv I (fun y => A.tangentForm i y (Y y)) x (X x) -
            mvfderiv I (fun y => A.tangentForm i y (X y)) x (Y x) +
            (A.tangentForm i x (X x)).comp (A.tangentForm i x (Y x)) -
            (A.tangentForm i x (Y x)).comp (A.tangentForm i x (X x)) -
            A.tangentForm i x (VectorField.mlieBracket I X Y x)),
          mvfderiv I (fun y => A.determinantForm i y (Y y)) x (X x) -
            mvfderiv I (fun y => A.determinantForm i y (X y)) x (Y x) -
            A.determinantForm i x (VectorField.mlieBracket I X Y x)) := by
  have h := spinCMatrix_cartan (actualCoefficients_mdiff A i X hTX hαX)
    (actualCoefficients_mdiff A i Y hTY hαY) (X x) (Y x)
      (actualCoefficients A i (VectorField.mlieBracket I X Y) x)
  rw [actualCoefficients_mvfderiv A i Y hTY hαY (X x),
    actualCoefficients_mvfderiv A i X hTX hαX (Y x)] at h
  change _ = spinCMatrix _
  refine h.trans (congrArg spinCMatrix ?_)
  apply Prod.ext
  · change _ = rotationCoefficients _
    have he : mvfderiv I (fun y => A.tangentForm i y (Y y)) x (X x) -
        mvfderiv I (fun y => A.tangentForm i y (X y)) x (Y x) +
        (A.tangentForm i x (X x)).comp (A.tangentForm i x (Y x)) -
        (A.tangentForm i x (Y x)).comp (A.tangentForm i x (X x)) -
        A.tangentForm i x (VectorField.mlieBracket I X Y x) =
      (mvfderiv I (fun y => A.tangentForm i y (Y y)) x (X x) -
        mvfderiv I (fun y => A.tangentForm i y (X y)) x (Y x)) +
        ((A.tangentForm i x (X x)).comp (A.tangentForm i x (Y x)) -
          (A.tangentForm i x (Y x)).comp (A.tangentForm i x (X x))) -
        A.tangentForm i x (VectorField.mlieBracket I X Y x) := by abel
    rw [he, map_sub, map_add, map_sub,
      rotationCoefficients_commutator (A.tangent_skew i x hx (X x)) (A.tangent_skew i x hx (Y x))]
    rfl
  · change _ - _ + 0 - _ = _
    rw [add_zero]
    rfl

/-- The actual tangent Cartan expression, including the moving-field bracket.
This definition differentiates the supplied original connection forms. -/
def originalTangentCartan (i : ι) (X Y : ∀ y : M, TangentSpace I y) (x : M) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mvfderiv I (fun y => A.tangentForm i y (Y y)) x (X x) -
    mvfderiv I (fun y => A.tangentForm i y (X y)) x (Y x) +
    (A.tangentForm i x (X x)).comp (A.tangentForm i x (Y x)) -
    (A.tangentForm i x (Y x)).comp (A.tangentForm i x (X x)) -
    A.tangentForm i x (VectorField.mlieBracket I X Y x)

/-- The exterior derivative of the SAME determinant connection form, evaluated
on the supplied moving fields. No identification with global F_A is built in. -/
def originalDeterminantCartan (i : ι) (X Y : ∀ y : M, TangentSpace I y) (x : M) : ℂ :=
  mvfderiv I (fun y => A.determinantForm i y (Y y)) x (X x) -
    mvfderiv I (fun y => A.determinantForm i y (X y)) x (Y x) -
    A.determinantForm i x (VectorField.mlieBracket I X Y x)

private def positiveRealMatrix : SpinMatrix →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
  (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ).comp
    positiveActionMatrixCLM

private theorem positiveRealMatrix_mul (B D : SpinMatrix)
    (hD : chirality * D = D * chirality) :
    positiveRealMatrix (B * D) = positiveRealMatrix B * positiveRealMatrix D := by
  apply ContinuousLinearMap.ext
  intro w
  have hd := congrArg
    (fun L : ProGradedCoefficientConsumer.OriginalFiberEnd => L (w : SpinorFiber))
    (ProPairedCurvatureConsumer.originalChiralAlgebraBlock_matrix_of_commute D hD)
  change ProGradedConnectionConsumer.originalChiralBlockEnd
    (positiveActionMatrixCLM D).toLinearMap (negativeActionMatrixCLM D).toLinearMap
      (w : SpinorFiber) = D.toEuclideanLin (w : SpinorFiber) at hd
  rw [ProGradedConnectionConsumer.originalChiralBlockEnd_positive] at hd
  change (positiveActionMatrixCLM D w : SpinorFiber) = D.toEuclideanLin (w : SpinorFiber) at hd
  change positiveSpinorEquiv (positiveProjection ((B * D).toEuclideanLin w)) =
    positiveSpinorEquiv (positiveProjection
      (B.toEuclideanLin (positiveActionMatrixCLM D w : SpinorFiber)))
  rw [hd, Matrix.toLpLin_mul_same]
  rfl

private theorem originalPositiveForm_curvature_matrix
    (i : ι) {x : M} (X Y : ∀ y : M, TangentSpace I y)
    (hMX : MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) (actualCoefficients A i X) x)
    (hMY : MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) (actualCoefficients A i Y) x) :
    mvfderiv I (fun y => A.positiveForm i y (Y y)) x (X x) -
      mvfderiv I (fun y => A.positiveForm i y (X y)) x (Y x) +
      A.positiveForm i x (X x) * A.positiveForm i x (Y x) -
      A.positiveForm i x (Y x) * A.positiveForm i x (X x) -
      A.positiveForm i x (VectorField.mlieBracket I X Y x) =
      positiveRealMatrix
        (mvfderiv I (fun y => A.matrixForm i y (Y y)) x (X x) -
          mvfderiv I (fun y => A.matrixForm i y (X y)) x (Y x) +
          A.matrixForm i x (X x) * A.matrixForm i x (Y x) -
          A.matrixForm i x (Y x) * A.matrixForm i x (X x) -
          A.matrixForm i x (VectorField.mlieBracket I X Y x)) := by
  have hsX : mvfderiv I (fun y => A.matrixForm i y (X y)) x (Y x) =
      spinCMatrixCLM (mvfderiv I (actualCoefficients A i X) x (Y x)) :=
    mvfderiv_clm_apply (I := I) spinCMatrixCLM hMX (Y x)
  have hsY : mvfderiv I (fun y => A.matrixForm i y (Y y)) x (X x) =
      spinCMatrixCLM (mvfderiv I (actualCoefficients A i Y) x (X x)) :=
    mvfderiv_clm_apply (I := I) spinCMatrixCLM hMY (X x)
  have hpX : mvfderiv I (fun y => A.positiveForm i y (X y)) x (Y x) =
      positiveRealMatrix (spinCMatrixCLM (mvfderiv I (actualCoefficients A i X) x (Y x))) :=
    mvfderiv_clm_apply (I := I) (positiveRealMatrix.comp spinCMatrixCLM) hMX (Y x)
  have hpY : mvfderiv I (fun y => A.positiveForm i y (Y y)) x (X x) =
      positiveRealMatrix (spinCMatrixCLM (mvfderiv I (actualCoefficients A i Y) x (X x))) :=
    mvfderiv_clm_apply (I := I) (positiveRealMatrix.comp spinCMatrixCLM) hMY (X x)
  have hGX : chirality * A.matrixForm i x (X x) = A.matrixForm i x (X x) * chirality :=
    spinCMatrix_chirality _
  have hGY : chirality * A.matrixForm i x (Y x) = A.matrixForm i x (Y x) * chirality :=
    spinCMatrix_chirality _
  rw [hpX, hpY, hsX, hsY]
  symm
  rw [map_sub, map_sub, map_add, map_sub,
    positiveRealMatrix_mul (A.matrixForm i x (X x)) (A.matrixForm i x (Y x)) hGY,
    positiveRealMatrix_mul (A.matrixForm i x (Y x)) (A.matrixForm i x (X x)) hGX]
  rfl

private def negativeRealMatrix : SpinMatrix →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
  (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ).comp
    negativeActionMatrixCLM

private theorem negativeRealMatrix_mul (B D : SpinMatrix)
    (hD : chirality * D = D * chirality) :
    negativeRealMatrix (B * D) = negativeRealMatrix B * negativeRealMatrix D := by
  apply ContinuousLinearMap.ext
  intro w
  have hd := congrArg
    (fun L : ProGradedCoefficientConsumer.OriginalFiberEnd => L (w : SpinorFiber))
    (ProPairedCurvatureConsumer.originalChiralAlgebraBlock_matrix_of_commute D hD)
  change ProGradedConnectionConsumer.originalChiralBlockEnd
    (positiveActionMatrixCLM D).toLinearMap (negativeActionMatrixCLM D).toLinearMap
      (w : SpinorFiber) = D.toEuclideanLin (w : SpinorFiber) at hd
  rw [ProGradedConnectionConsumer.originalChiralBlockEnd_negative] at hd
  change (negativeActionMatrixCLM D w : SpinorFiber) = D.toEuclideanLin (w : SpinorFiber) at hd
  change negativeSpinorEquiv (negativeProjection ((B * D).toEuclideanLin w)) =
    negativeSpinorEquiv (negativeProjection
      (B.toEuclideanLin (negativeActionMatrixCLM D w : SpinorFiber)))
  rw [hd, Matrix.toLpLin_mul_same]
  rfl

private theorem originalNegativeForm_curvature_matrix
    (i : ι) {x : M} (X Y : ∀ y : M, TangentSpace I y)
    (hMX : MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) (actualCoefficients A i X) x)
    (hMY : MDifferentiableAt I 𝓘(ℝ, SpinCCoefficients) (actualCoefficients A i Y) x) :
    mvfderiv I (fun y => A.negativeForm i y (Y y)) x (X x) -
      mvfderiv I (fun y => A.negativeForm i y (X y)) x (Y x) +
      A.negativeForm i x (X x) * A.negativeForm i x (Y x) -
      A.negativeForm i x (Y x) * A.negativeForm i x (X x) -
      A.negativeForm i x (VectorField.mlieBracket I X Y x) =
      negativeRealMatrix
        (mvfderiv I (fun y => A.matrixForm i y (Y y)) x (X x) -
          mvfderiv I (fun y => A.matrixForm i y (X y)) x (Y x) +
          A.matrixForm i x (X x) * A.matrixForm i x (Y x) -
          A.matrixForm i x (Y x) * A.matrixForm i x (X x) -
          A.matrixForm i x (VectorField.mlieBracket I X Y x)) := by
  have hsX : mvfderiv I (fun y => A.matrixForm i y (X y)) x (Y x) =
      spinCMatrixCLM (mvfderiv I (actualCoefficients A i X) x (Y x)) :=
    mvfderiv_clm_apply (I := I) spinCMatrixCLM hMX (Y x)
  have hsY : mvfderiv I (fun y => A.matrixForm i y (Y y)) x (X x) =
      spinCMatrixCLM (mvfderiv I (actualCoefficients A i Y) x (X x)) :=
    mvfderiv_clm_apply (I := I) spinCMatrixCLM hMY (X x)
  have hpX : mvfderiv I (fun y => A.negativeForm i y (X y)) x (Y x) =
      negativeRealMatrix (spinCMatrixCLM (mvfderiv I (actualCoefficients A i X) x (Y x))) :=
    mvfderiv_clm_apply (I := I) (negativeRealMatrix.comp spinCMatrixCLM) hMX (Y x)
  have hpY : mvfderiv I (fun y => A.negativeForm i y (Y y)) x (X x) =
      negativeRealMatrix (spinCMatrixCLM (mvfderiv I (actualCoefficients A i Y) x (X x))) :=
    mvfderiv_clm_apply (I := I) (negativeRealMatrix.comp spinCMatrixCLM) hMY (X x)
  have hGX : chirality * A.matrixForm i x (X x) = A.matrixForm i x (X x) * chirality :=
    spinCMatrix_chirality _
  have hGY : chirality * A.matrixForm i x (Y x) = A.matrixForm i x (Y x) * chirality :=
    spinCMatrix_chirality _
  rw [hpX, hpY, hsX, hsY]
  symm
  rw [map_sub, map_sub, map_add, map_sub,
    negativeRealMatrix_mul (A.matrixForm i x (X x)) (A.matrixForm i x (Y x)) hGY,
    negativeRealMatrix_mul (A.matrixForm i x (Y x)) (A.matrixForm i x (X x)) hGX]
  rfl

/-- Exact remaining tensor-component interface for the finite normalization:
rows of R are frame pairs, and its skew row is evaluated on the ordered tangent
pair. The SAME determinant Cartan entry supplies the factor one half. -/
theorem originalCartanMatrix_eq_spinCurvatureOrdered
    (i : ι) (X Y : ∀ y : M, TangentSpace I y) (x : M)
    (R : Matrix (Fin 6) (Fin 6) ℝ) (F : SpinMatrix) (a b : Fin 4)
    (hR : rotationCoefficients (originalTangentCartan A i X Y x) =
      fun r => IndexTheory.Index.TwoFormRepresentation4.skewMatrix (R r) a b)
    (hF : originalDeterminantCartan A i X Y x = F a b) :
    spinCMatrix (rotationCoefficients (originalTangentCartan A i X Y x),
      originalDeterminantCartan A i X Y x) = spinCurvatureOrdered R F a b := by
  rw [hR, hF]
  exact add_comm _ _

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The SAME intrinsic positive spinor curvature is the chiral action of
spinLift of the original tangent Cartan curvature plus ONE HALF the original
determinant Cartan derivative. The global LC and determinant comparisons remain
separate upstream results; no finite-curvature match is an input. -/
theorem originalPositiveIntrinsicCurvature_matrix
    [CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (i : ι) {U : Set M} (hU : IsOpen U) (hUi : U ⊆ C.baseSet i) {x : M} (hx : x ∈ U)
    (X Y : ∀ y : M, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% Y) U)
    (hTX : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (X y)) x)
    (hTY : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (Y y)) x)
    (hαX : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (X y)) x)
    (hαY : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (Y y)) x)
    (w : positiveSpinors) :
    positiveChartCoframe C i x
      (riemannOp A.positiveCovariantDerivative x (X x) (Y x)
        ((positiveChartCoframe C i x).symm w)) =
      positiveActionMatrixCLM
        (spinCMatrix (rotationCoefficients (originalTangentCartan A i X Y x),
          originalDeterminantCartan A i X Y x)) w := by
  rw [originalPositiveIntrinsicCurvature_eq_cocycleForm C A i hU hUi hx X Y hX hY w]
  have hc := originalPositiveForm_curvature_matrix A i (x := x) X Y
    (actualCoefficients_mdiff A i X hTX hαX) (actualCoefficients_mdiff A i Y hTY hαY)
  rw [originalMatrixForm_curvature A i (hUi hx) X Y hTX hTY hαX hαY] at hc
  exact congrArg (fun L : positiveSpinors →L[ℝ] positiveSpinors => L w) hc

/-- The SAME intrinsic negative spinor curvature is the chiral action of
spinLift of the original tangent Cartan curvature plus ONE HALF the original
determinant Cartan derivative. The global LC and determinant comparisons remain
separate upstream results; no finite-curvature match is an input. -/
theorem originalNegativeIntrinsicCurvature_matrix
    [CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (i : ι) {U : Set M} (hU : IsOpen U) (hUi : U ⊆ C.baseSet i) {x : M} (hx : x ∈ U)
    (X Y : ∀ y : M, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% Y) U)
    (hTX : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (X y)) x)
    (hTY : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => A.tangentForm i y (Y y)) x)
    (hαX : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (X y)) x)
    (hαY : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (Y y)) x)
    (w : negativeSpinors) :
    negativeChartCoframe C i x
      (riemannOp A.negativeCovariantDerivative x (X x) (Y x)
        ((negativeChartCoframe C i x).symm w)) =
      negativeActionMatrixCLM
        (spinCMatrix (rotationCoefficients (originalTangentCartan A i X Y x),
          originalDeterminantCartan A i X Y x)) w := by
  rw [originalNegativeIntrinsicCurvature_eq_cocycleForm C A i hU hUi hx X Y hX hY w]
  have hc := originalNegativeForm_curvature_matrix A i (x := x) X Y
    (actualCoefficients_mdiff A i X hTX hαX) (actualCoefficients_mdiff A i Y hTY hαY)
  rw [originalMatrixForm_curvature A i (hUi hx) X Y hTX hTY hαX hαY] at hc
  exact congrArg (fun L : negativeSpinors →L[ℝ] negativeSpinors => L w) hc

#check @originalCartanMatrix_eq_spinCurvatureOrdered
#print axioms originalCartanMatrix_eq_spinCurvatureOrdered
#check @originalTangentCartan
#print axioms originalTangentCartan
#check @originalDeterminantCartan
#print axioms originalDeterminantCartan
#check @originalPositiveIntrinsicCurvature_matrix
#print axioms originalPositiveIntrinsicCurvature_matrix
#check @originalNegativeIntrinsicCurvature_matrix
#print axioms originalNegativeIntrinsicCurvature_matrix

#check @spinCMatrix_cartan
#print axioms spinCMatrix_cartan
#check @originalMatrixForm_curvature
#print axioms originalMatrixForm_curvature

end IndexTheory.SpinCIndex.ProCocycleMatrixCurvatureConsumer
