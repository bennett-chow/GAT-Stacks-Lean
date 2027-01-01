import IndexTheory.Index.SpinCBundleDiracSmooth4
import IndexTheory.Index.SpinorEvaluation4
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

/-!
# Actual global determinant-connection variation

The perturbation is one globally defined imaginary covector field. The same
field is added in each chart, so all geometric overlap laws are derived.
The actual chiral connections and Dirac contractions retain their original
dependent section carriers and their determinant coefficient one half.
-/

noncomputable section
namespace IndexTheory.Index.Spin4
open Bundle Set
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Coefficients
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

namespace SpinCConnectionForms4

/-- Add an actual global imaginary covector to the determinant coefficients.
The tangent coefficients and the original cocycle are unchanged. -/
def addDeterminant (A : SpinCConnectionForms4 C)
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X) : SpinCConnectionForms4 C where
  tangentForm := A.tangentForm
  determinantForm i x := A.determinantForm i x + a x
  tangent_skew := A.tangent_skew
  determinant_imaginary := by
    intro i x hx X
    simp only [add_apply, star_add, A.determinant_imaginary i x hx X,
      ha x X, neg_add_rev]
    abel
  tangent_overlap := A.tangent_overlap
  determinant_overlap := by
    intro i j x hx X
    simp only [add_apply, A.determinant_overlap i j x hx X]
    abel

variable (A : SpinCConnectionForms4 C)
  (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
  (ha : ∀ x X, star (a x X) = -a x X)

@[simp] theorem addDeterminant_tangentForm (i : ι) (x : M) :
    (A.addDeterminant a ha).tangentForm i x = A.tangentForm i x := rfl

@[simp] theorem addDeterminant_determinantForm (i : ι) (x : M) :
    (A.addDeterminant a ha).determinantForm i x = A.determinantForm i x + a x := rfl

/-- The original matrix formula supplies the exact determinant one-half. -/
theorem addDeterminant_matrixForm (i : ι) (x : M) (X : TangentSpace I x) :
    (A.addDeterminant a ha).matrixForm i x X =
      A.matrixForm i x X + (a x X / 2) • (1 : SpinMatrix) := by
  change spinLift (rotationCoefficients (A.tangentForm i x X)) +
    ((A.determinantForm i x X + a x X) / 2) • (1 : SpinMatrix) =
    (spinLift (rotationCoefficients (A.tangentForm i x X)) +
      (A.determinantForm i x X / 2) • (1 : SpinMatrix)) + _
  rw [add_div, add_smul, add_assoc]

end SpinCConnectionForms4
end Coefficients

private theorem positiveActionMatrixCLM_scalar (z : ℂ) (ψ : positiveSpinors) :
    positiveActionMatrixCLM (z • (1 : SpinMatrix)) ψ = z • ψ := by
  change positiveSpinorEquiv (positiveProjection
    ((z • (1 : SpinMatrix)).toEuclideanLin (ψ : SpinorFiber))) = z • ψ
  simp only [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_coe,
    id_eq]
  change z • positiveSpinorEquiv (positiveSpinorEquiv.symm ψ) = z • ψ
  rw [LinearEquiv.apply_symm_apply]

private theorem negativeActionMatrixCLM_scalar (z : ℂ) (ψ : negativeSpinors) :
    negativeActionMatrixCLM (z • (1 : SpinMatrix)) ψ = z • ψ := by
  change negativeSpinorEquiv (negativeProjection
    ((z • (1 : SpinMatrix)).toEuclideanLin (ψ : SpinorFiber))) = z • ψ
  simp only [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_coe,
    id_eq]
  change z • negativeSpinorEquiv (negativeSpinorEquiv.symm ψ) = z • ψ
  rw [LinearEquiv.apply_symm_apply]

section Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

namespace SpinCConnectionForms4
variable (A : SpinCConnectionForms4 C)
  (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
  (ha : ∀ x X, star (a x X) = -a x X)

/-- Positive chiral coefficients change by the half scalar. -/
theorem addDeterminant_positiveForm (i : ι) (x : M) (X : TangentSpace I x)
    (ψ : positiveSpinors) :
    (A.addDeterminant a ha).positiveForm i x X ψ =
      A.positiveForm i x X ψ + (a x X / 2) • ψ := by
  change positiveActionMatrixCLM ((A.addDeterminant a ha).matrixForm i x X) ψ =
    positiveActionMatrixCLM (A.matrixForm i x X) ψ + _
  rw [A.addDeterminant_matrixForm a ha, map_add, add_apply,
    positiveActionMatrixCLM_scalar]

/-- Negative chiral coefficients have the same determinant weight. -/
theorem addDeterminant_negativeForm (i : ι) (x : M) (X : TangentSpace I x)
    (ψ : negativeSpinors) :
    (A.addDeterminant a ha).negativeForm i x X ψ =
      A.negativeForm i x X ψ + (a x X / 2) • ψ := by
  change negativeActionMatrixCLM ((A.addDeterminant a ha).matrixForm i x X) ψ =
    negativeActionMatrixCLM (A.matrixForm i x X) ψ + _
  rw [A.addDeterminant_matrixForm a ha, map_add, add_apply,
    negativeActionMatrixCLM_scalar]

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive covariant derivatives differ by the half scalar on
their SAME section carrier; no operator variation is assumed. -/
theorem addDeterminant_positiveCovariantDerivative
    (s : ∀ x, C.positiveCore.Fiber x) (x : M) (X : TangentSpace I x) :
    (A.addDeterminant a ha).positiveCovariantDerivative s x X =
      A.positiveCovariantDerivative s x X + (a x X / 2) • s x := by
  change _ + (A.addDeterminant a ha).positiveForm (C.indexAt x) x X (s x) =
    (_ + A.positiveForm (C.indexAt x) x X (s x)) + _
  rw [A.addDeterminant_positiveForm a ha, add_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The same actual shift for the opposite chiral covariant derivative. -/
theorem addDeterminant_negativeCovariantDerivative
    (s : ∀ x, C.negativeCore.Fiber x) (x : M) (X : TangentSpace I x) :
    (A.addDeterminant a ha).negativeCovariantDerivative s x X =
      A.negativeCovariantDerivative s x X + (a x X / 2) • s x := by
  change _ + (A.addDeterminant a ha).negativeForm (C.indexAt x) x X (s x) =
    (_ + A.negativeForm (C.indexAt x) x X (s x)) + _
  rw [A.addDeterminant_negativeForm a ha, add_assoc]

/-- The actual determinant line has weight one in its OWN connection form,
in contrast with the spinor coefficient one-half. -/
theorem addDeterminant_determinantCovariantDerivative
    (s : ∀ x, C.determinantCore.Fiber x) (x : M) (X : TangentSpace I x) :
    (A.addDeterminant a ha).determinantCovariantDerivative s x X =
      A.determinantCovariantDerivative s x X + a x X • s x := by
  change _ + (A.determinantForm (C.indexAt x) x X + a x X) * (show ℂ from s x) =
    (_ + A.determinantForm (C.indexAt x) x X * (show ℂ from s x)) +
      a x X * (show ℂ from s x)
  rw [add_mul, add_assoc]

end SpinCConnectionForms4
end Connection

section Dirac
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
  (ha : ∀ x X, star (a x X) = -a x X)

set_option backward.isDefEq.respectTransparency false in
/-- Contracting the actual perturbed positive connection gives its global
variation, with the original determinant factor one-half. -/
theorem bundleDiracPlus_addDeterminant_sum
    (s : ∀ x, C.positiveCore.Fiber x) (x : M) :
    bundleDiracPlus (A.addDeterminant a ha) g q s x = bundleDiracPlus A g q s x +
      ∑ j : Fin 4,
        (a x (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single j 1)) / 2) •
            (show C.negativeCore.Fiber x from chiralSymbolPlus (EuclideanSpace.single j 1) (s x)) := by
  rw [bundleDiracPlus_selectedFormula, bundleDiracPlus_selectedFormula]
  simp only [A.addDeterminant_positiveCovariantDerivative a ha, map_add, map_smul,
    Finset.sum_add_distrib]

set_option backward.isDefEq.respectTransparency false in
/-- The actual opposite chiral operator has the same perturbation formula. -/
theorem bundleDiracMinus_addDeterminant_sum
    (s : ∀ x, C.negativeCore.Fiber x) (x : M) :
    bundleDiracMinus (A.addDeterminant a ha) g q s x = bundleDiracMinus A g q s x +
      ∑ j : Fin 4,
        (a x (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single j 1)) / 2) •
            (show C.positiveCore.Fiber x from chiralSymbolMinus (EuclideanSpace.single j 1) (s x)) := by
  rw [bundleDiracMinus_selectedFormula, bundleDiracMinus_selectedFormula]
  simp only [A.addDeterminant_negativeCovariantDerivative a ha, map_add, map_smul,
    Finset.sum_add_distrib]

end Dirac

section MetricDual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The existing metric sharp applied to an actual real tangent covector. -/
def metricCovectorSharp (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (x : M) (b : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x :=
  (DifferentialGeometry.Tensor0SBundle.tangentMetricData g x).metric.sharp b.toLinearMap

/-- The metric dual is characterized on the actual tangent fiber. -/
theorem metricCovectorSharp_inner (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (x : M) (b : TangentSpace I x →L[ℝ] ℝ) (X : TangentSpace I x) :
    g.inner x (metricCovectorSharp g x b) X = b X := by
  exact congrArg (fun L : Module.Dual ℝ (TangentSpace I x) => L X)
    ((DifferentialGeometry.Tensor0SBundle.tangentMetricData g x).metric.flat.apply_symm_apply
      b.toLinearMap)

end MetricDual

section Imaginary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The imaginary determinant perturbation associated to a genuine global
real covector field, on the SAME tangent fibers. -/
def imaginaryOneForm (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    ∀ x : M, TangentSpace I x →L[ℝ] ℂ :=
  fun x => (Complex.I : ℂ) • (Complex.ofRealCLM.comp (b x))

@[simp] theorem imaginaryOneForm_apply
    (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (X : TangentSpace I x) :
    imaginaryOneForm b x X = Complex.I * (b x X : ℂ) := rfl

theorem imaginaryOneForm_imaginary (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) (X : TangentSpace I x) :
    star (imaginaryOneForm b x X) = -imaginaryOneForm b x X := by
  simp [imaginaryOneForm_apply]

/-- Every imaginary covector field is genuinely of the form `i b`, with b
the existing real imaginary-part map. No perturbations are discarded. -/
theorem imaginaryOneForm_imaginaryPart
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X) :
    imaginaryOneForm (fun x => Complex.imCLM.comp (a x)) = a := by
  funext x
  apply ContinuousLinearMap.ext
  intro X
  have hre := congrArg Complex.re (ha x X)
  have hzero : (a x X).re = 0 := by
    have h : (a x X).re = -(a x X).re := by simpa using hre
    linarith
  apply Complex.ext <;> simp [imaginaryOneForm_apply, hzero]

end Imaginary

private theorem chiralSymbolPlus_sum (v : EuclideanSpace ℝ (Fin 4)) (ψ : positiveSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolPlus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolPlus v ψ := by
  have h := congrArg (positiveSpinorEvaluation ψ)
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [positiveSpinorEvaluation, chiralSymbolPlus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h

private theorem chiralSymbolMinus_sum (v : EuclideanSpace ℝ (Fin 4)) (ψ : negativeSpinors) :
    (∑ j : Fin 4, v j • chiralSymbolMinus (EuclideanSpace.single j 1) ψ) =
      chiralSymbolMinus v ψ := by
  have h := congrArg (negativeSpinorEvaluation ψ)
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
  simpa [negativeSpinorEvaluation, chiralSymbolMinus, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using h

section Normalized
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every orthonormal coframe computes the SAME existing metric dual. -/
theorem metricCovectorSharp_coframe (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (x : M) (q : MetricTangentCoframe g x) (b : TangentSpace I x →L[ℝ] ℝ) (j : Fin 4) :
    q.toContinuousLinearEquiv g (metricCovectorSharp g x b) j =
      b ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
  calc
    _ = inner ℝ (q.toContinuousLinearEquiv g (metricCovectorSharp g x b))
        (EuclideanSpace.single j 1) := by rw [EuclideanSpace.inner_single_right]; simp
    _ = g.inner x (metricCovectorSharp g x b)
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
      rw [← q.inner_symm_continuousLinearEquiv g, ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := metricCovectorSharp_inner g x b _

variable {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The actual global positive Dirac perturbation is `(i/2)c(b♯)`.
The sharp is the existing metric dual, not a frame-dependent substitute. -/
theorem bundleDiracPlus_addImaginary
    (s : ∀ x, C.positiveCore.Fiber x) (x : M) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracPlus (A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b)) g q s x =
      bundleDiracPlus A g q s x + (Complex.I / 2 : ℂ) •
        C.bundleCliffordPlus q x (metricCovectorSharp g x (b x)) (s x) := by
  rw [bundleDiracPlus_addDeterminant_sum]
  congr 1
  let v := (q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x (b x))
  change (∑ j : Fin 4,
      (imaginaryOneForm b x (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single j 1)) / 2) • chiralSymbolPlus (EuclideanSpace.single j 1) (s x)) =
    (Complex.I / 2 : ℂ) • chiralSymbolPlus v (s x)
  rw [← chiralSymbolPlus_sum v, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hv : v j = b x (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single j 1)) := metricCovectorSharp_coframe g x _ (b x) j
  rw [hv, imaginaryOneForm_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  ring_nf
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The opposite actual chiral Dirac operator has the SAME normalized
imaginary determinant perturbation. -/
theorem bundleDiracMinus_addImaginary
    (s : ∀ x, C.negativeCore.Fiber x) (x : M) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracMinus (A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b)) g q s x =
      bundleDiracMinus A g q s x + (Complex.I / 2 : ℂ) •
        C.bundleCliffordMinus q x (metricCovectorSharp g x (b x)) (s x) := by
  rw [bundleDiracMinus_addDeterminant_sum]
  congr 1
  let v := (q (C.indexAt x) x).toContinuousLinearEquiv g (metricCovectorSharp g x (b x))
  change (∑ j : Fin 4,
      (imaginaryOneForm b x (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single j 1)) / 2) • chiralSymbolMinus (EuclideanSpace.single j 1) (s x)) =
    (Complex.I / 2 : ℂ) • chiralSymbolMinus v (s x)
  rw [← chiralSymbolMinus_sum v, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hv : v j = b x (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single j 1)) := metricCovectorSharp_coframe g x _ (b x) j
  rw [hv, imaginaryOneForm_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  ring_nf
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- With the actual coframe match, the normalized positive variation has
the correct expression in EVERY original bundle chart. -/
theorem bundleDiracPlus_addImaginary_localFormula
    (hq : MatchesMetricCoframes (C := C) g q)
    (s : ∀ x, C.positiveCore.Fiber x) (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    (C.negativeCore.localTriv i ⟨x,
      bundleDiracPlus (A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b))
        g q s x⟩).2 =
      (C.negativeCore.localTriv i ⟨x, bundleDiracPlus A g q s x⟩).2 +
        (Complex.I / 2 : ℂ) •
          chiralSymbolPlus ((q i x).toContinuousLinearEquiv g (metricCovectorSharp g x (b x)))
            (C.positiveCore.localTriv i ⟨x, s x⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  rw [bundleDiracPlus_addImaginary]
  change C.negativeCore.coordChange (C.indexAt x) i x
      (bundleDiracPlus A g q s x + (Complex.I / 2 : ℂ) •
        C.bundleCliffordPlus q x (metricCovectorSharp g x (b x)) (s x)) = _
  rw [map_add, map_smul]
  congr 1
  exact congrArg (fun ψ : negativeSpinors => (Complex.I / 2 : ℂ) • ψ)
    (C.bundleCliffordPlus_localTriv q hq i x hx (metricCovectorSharp g x (b x)) (s x))

set_option backward.isDefEq.respectTransparency false in
/-- The same every-chart identity on the opposite original bundle. -/
theorem bundleDiracMinus_addImaginary_localFormula
    (hq : MatchesMetricCoframes (C := C) g q)
    (s : ∀ x, C.negativeCore.Fiber x) (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    (C.positiveCore.localTriv i ⟨x,
      bundleDiracMinus (A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b))
        g q s x⟩).2 =
      (C.positiveCore.localTriv i ⟨x, bundleDiracMinus A g q s x⟩).2 +
        (Complex.I / 2 : ℂ) •
          chiralSymbolMinus ((q i x).toContinuousLinearEquiv g (metricCovectorSharp g x (b x)))
            (C.negativeCore.localTriv i ⟨x, s x⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  rw [bundleDiracMinus_addImaginary]
  change C.positiveCore.coordChange (C.indexAt x) i x
      (bundleDiracMinus A g q s x + (Complex.I / 2 : ℂ) •
        C.bundleCliffordMinus q x (metricCovectorSharp g x (b x)) (s x)) = _
  rw [map_add, map_smul]
  congr 1
  exact congrArg (fun ψ : positiveSpinors => (Complex.I / 2 : ℂ) • ψ)
    (C.bundleCliffordMinus_localTriv q hq i x hx (metricCovectorSharp g x (b x)) (s x))

omit b in
/-- Arbitrary global imaginary perturbations have the same intrinsic
positive formula, using their actual real imaginary-part covector. -/
theorem bundleDiracPlus_addDeterminant
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X)
    (s : ∀ x, C.positiveCore.Fiber x) (x : M) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracPlus (A.addDeterminant a ha) g q s x =
      bundleDiracPlus A g q s x + (Complex.I / 2 : ℂ) •
        C.bundleCliffordPlus q x (metricCovectorSharp g x (Complex.imCLM.comp (a x))) (s x) := by
  have h := bundleDiracPlus_addImaginary A g q (fun y => Complex.imCLM.comp (a y)) s x
  simpa only [imaginaryOneForm_imaginaryPart a ha] using h

omit b in
/-- The corresponding intrinsic formula for arbitrary imaginary determinant
perturbations of the opposite actual chiral operator. -/
theorem bundleDiracMinus_addDeterminant
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X)
    (s : ∀ x, C.negativeCore.Fiber x) (x : M) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracMinus (A.addDeterminant a ha) g q s x =
      bundleDiracMinus A g q s x + (Complex.I / 2 : ℂ) •
        C.bundleCliffordMinus q x (metricCovectorSharp g x (Complex.imCLM.comp (a x))) (s x) := by
  have h := bundleDiracMinus_addImaginary A g q (fun y => Complex.imCLM.comp (a y)) s x
  simpa only [imaginaryOneForm_imaginaryPart a ha] using h

namespace SpinCFrameRegularity4

/-- Smoothness of the actual frame components is preserved by a smooth
global determinant perturbation. Output smoothness is then a consequence of
the existing global Dirac producer, not a new input field. -/
theorem addDeterminant (R : SpinCFrameRegularity4 A g q)
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X)
    (haSmooth : ∀ (i : ι) (j : Fin 4),
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x =>
        a x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))
          (C.baseSet i)) :
    SpinCFrameRegularity4 (A.addDeterminant a ha) g q where
  frame_smooth := R.frame_smooth
  tangent_smooth := R.tangent_smooth
  determinant_smooth i j := (R.determinant_smooth i j).add (haSmooth i j)

end SpinCFrameRegularity4

end Normalized

end IndexTheory.Index.Spin4
