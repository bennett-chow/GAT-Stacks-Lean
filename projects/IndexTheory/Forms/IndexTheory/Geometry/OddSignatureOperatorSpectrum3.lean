import IndexTheory.Geometry.OddSignatureOperator3
import IndexTheory.Analysis.TwoFormSpectralSubspace
import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.WeylSummability
import DifferentialGeometry.Analysis.Spectral.Scalar.WeylBounds

/-!
# Spectrum of the odd signature operator on a closed three-manifold

The Weitzenböck formula for the two-form Hodge Laplacian in dimension three, its compact shifted
resolvent, and smooth `L²` eigenbases of the Hodge Laplacians in degrees zero and two with finite
sublevel sets, a spectral gap and polynomial eigenvalue growth. A symmetric operator whose square
is diagonal on a Hilbert basis with finite fibres has a Hilbert basis of eigenvectors; applied to
the even-form odd signature operator `B` with `B² = Δ₀ × Δ₂`, this gives a Hilbert basis of smooth
even eigenforms of `B` whose real eigenvalues have finite multiplicities, a gap away from zero
and `Σ |λ|^{-σ} < ∞` for some `σ > 0` — the spectral inputs of `IndexTheory.Analysis.SpectralEta`.
The small-time bound on `Tr(B e^{-tB²})` is not proved here.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

section Weitzenbock3
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private theorem oso_codifferentialTwo_tensor_field
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricCodifferential3Two g o α) =
      (-1 : ℝ) • metricTraceFirstTwoField g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) := by
  apply DFunLike.ext _ _
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  change metricCodifferential3Two g o α x v =
    (-1 : ℝ) * (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α)) x v)
  rw [neg_one_mul, hv, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  exact metricCodifferential3Two_eq_neg_trace g o α x (v 0)

omit [I.Boundaryless] in
private theorem oso_metricNabla_form_apply {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k)
    (x : M) (X : TangentSpace I x) (v : Fin k → TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X v) =
      (LeviCivita g).alternating k (fun y => α y) x X v :=
  totalNabla0SFun_toMultilinearSection_apply (LeviCivita g) α x X v

/-- In dimension three, the covariant derivative of `δ₂ α` is the negative contraction of the
second covariant derivative of `α`. -/
theorem metricCodifferential3Two_covariantDerivative_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X v : TangentSpace I x) :
    (LeviCivita g).alternating 1 (fun y => metricCodifferential3Two g o α y) x X ![v] =
      -∑ i, metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α)) x ![X, b i, b i, v] := by
  rw [← oso_metricNabla_form_apply g (metricCodifferential3Two g o α) x X ![v],
    oso_codifferentialTwo_tensor_field, metricNabla0S_smul]
  change (-1 : ℝ) * (totalNabla0SFun 1 (LeviCivita g)
    (metricTraceFirstTwoField g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) x ![X, v]) = _
  rw [neg_one_mul]
  congr 1
  exact nabla_metricTraceFirstTwo0S_orthonormal (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) x _ b hON X ![v]

/-- In dimension three, the Hodge Laplacian of a two-form is the negative trace of its second
covariant derivative plus the two contracted covariant commutators. -/
theorem metricHodgeLaplacian3Two_covariant_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricHodgeLaplacian3Two g o α x ![u, v] =
      let A := metricNabla0S g (metricNabla0S g
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α));
      -(∑ i, A x ![b i, b i, u, v]) +
        ∑ i, ((A x ![b i, u, b i, v] - A x ![u, b i, b i, v]) -
          (A x ![b i, v, b i, u] - A x ![v, b i, b i, u])) := by
  rw [metricHodgeLaplacian3Two_apply]
  change DifferentialForm.exteriorDerivative (metricCodifferential3Two g o α) x ![u, v] +
    metricCodifferential3Three g o (DifferentialForm.exteriorDerivative α) x ![u, v] = _
  rw [DifferentialForm.exteriorDerivative_one_eq_leviCivita g,
    metricCodifferential3Three_apply_orthonormal g o _ x b hON]
  simp_rw [metricCodifferential3Two_covariantDerivative_apply_orthonormal g o α x b hON,
    DifferentialForm.exteriorDerivative_two_covariantDerivative g α]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem oso_laplacian_curvatureAction
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (u v : TangentSpace I x) :
    metricHodgeLaplacian3Two g o α x ![u, v] =
      -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x ![u, v]) +
      ∑ k, (curvatureAction0SAt (metricRm13 g) (α x).toContinuousMultilinearMap
        (b k) u ![b k, v] -
        curvatureAction0SAt (metricRm13 g) (α x).toContinuousMultilinearMap
          (b k) v ![b k, u]) := by
  rw [metricHodgeLaplacian3Two_covariant_expansion g o α x b hON]
  have ht := metricTraceFirstTwoField_apply_orthonormal g x
    (metricNabla0S g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α))) b hON ![u, v]
  change roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _)) α) x ![u, v] = _ at ht
  rw [ht]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg₂ (· - ·)
    (metricNabla0S_commutator g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (b k) u ![b k, v])
    (metricNabla0S_commutator g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x (b k) v ![b k, u])

/-- The differential Weitzenböck identity on two-forms of an oriented Riemannian
three-manifold: `Δα = -∇*∇ α + W α`, with the canonical two-form curvature potential `W`. -/
theorem metricHodgeLaplacian3Two_weitzenbock
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeLaplacian3Two g o α) =
      Add.add (α := Tensor0SField (I := I) (M := M) (n := ∞) 2)
        (-roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α))
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) (smoothTwoFormCurvaturePotential g α)) := by
  apply DFunLike.ext _ _
  intro x
  obtain ⟨b, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro slots
  have hslots : (fun i : Fin 2 => b (slots i)) = ![b (slots 0), b (slots 1)] := by
    funext i
    fin_cases i <;> rfl
  change metricHodgeLaplacian3Two g o α x (fun i => b (slots i)) =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection
      (IB := I) (F := E) (E := (TangentSpace I : M → Type _)) α) x
        (fun i => b (slots i))) +
      smoothTwoFormCurvaturePotential g α x (fun i => b (slots i))
  rw [hslots]
  change metricHodgeLaplacian3Two g o α x ![b (slots 0), b (slots 1)] =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x ![b (slots 0), b (slots 1)]) +
      smoothTwoFormCurvaturePotential g α x ![b (slots 0), b (slots 1)]
  rw [smoothTwoFormCurvaturePotential_apply,
    metricTwoFormCurvaturePotential_apply_basis g x b hON (α x) (slots 0) (slots 1)]
  exact oso_laplacian_curvatureAction g o α x b hON (b (slots 0)) (b (slots 1))

end Weitzenbock3

section SmoothCore3
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open IndexTheory.Analysis
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [I.Boundaryless] in
private theorem oso_smoothFormToTensor_toTensorRSField
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    (smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) k from
        AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α).toTensorRSField ∞ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D •
      (α x).toContinuousMultilinearMap =
    tensor0SSpaceEvalScalar (I := I) x D • (α x).toContinuousMultilinearMap
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

private theorem oso_rawTensorConnLapSmooth_smoothFormToTensor
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    rawTensorConnLapSmooth g 0 2 (smoothFormToTensor g α) =
      smoothFormToTensor g
        (smoothTwoFormCurvaturePotential g α - metricHodgeLaplacian3Two g o α) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, oso_smoothFormToTensor_toTensorRSField,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) 2 => T x v)
    (metricHodgeLaplacian3Two_weitzenbock g o α)
  change metricHodgeLaplacian3Two g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v) +
        smoothTwoFormCurvaturePotential g α x v at hw
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x v) =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      (smoothTwoFormCurvaturePotential g α x v + (-1 : ℝ) *
        metricHodgeLaplacian3Two g o α x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD]
  congr 1
  linarith

private theorem oso_smoothTensorH1_inner_eq_integral
    (g : SmoothRiemannianMetric I M) {s : ℕ} (T v : SmoothCcTensor g 0 s) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s)⟫_ℝ =
    ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ +
      ∫ x, tensorCovDerivPointwiseInner g 0 s T v x
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def, tensorH1Inner_def]
  rw [show tensorL2Inner g 0 s
      (⟨T⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun
      (⟨v⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun =
        ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ by
    rw [UniformSpace.Completion.inner_coe]
    exact (SmoothCcTensor.inner_def _ _).symm]

private theorem oso_smoothTensorH1_inner_eq
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 2) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2)⟫_ℝ =
    ⟪(T : TensorL2 0 2 g), (v : TensorL2 0 2 g)⟫_ℝ -
      ⟪(rawTensorConnLapSmooth g 0 2 T : TensorL2 0 2 g), (v : TensorL2 0 2 g)⟫_ℝ := by
  rw [oso_smoothTensorH1_inner_eq_integral,
    ← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner,
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_two]
  rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rfl

/-- On the smooth core, the Hodge Laplacian on two-forms of a closed oriented Riemannian
three-manifold represents the tensor `H¹` form minus its `L²` mass plus the curvature
potential. -/
theorem metricHodgeLaplacian3Two_tensorH1_pairing
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) (v : TensorH1Compl g 0 2) :
    ⟪(smoothFormToTensor g (metricHodgeLaplacian3Two g o α) : TensorL2 0 2 g),
      TensorH1ComplToTensorL2 g 0 2 v⟫_ℝ =
    ⟪((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2), v⟫_ℝ -
      ⟪(smoothFormToTensor g α : TensorL2 0 2 g), TensorH1ComplToTensorL2 g 0 2 v⟫_ℝ +
      ⟪tensorL2TwoFormCurvaturePotential g (smoothFormToTensor g α : TensorL2 0 2 g),
        TensorH1ComplToTensorL2 g 0 2 v⟫_ℝ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_const.inner (TensorH1ComplToTensorL2 g 0 2).continuous)
      (((continuous_const.inner continuous_id).sub
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 2).continuous)).add
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 2).continuous))
  | ih S =>
    have h := oso_smoothTensorH1_inner_eq g (smoothFormToTensor g α) S.toCcTensor
    rw [oso_rawTensorConnLapSmooth_smoothFormToTensor g o α,
      map_sub, UniformSpace.Completion.coe_sub, inner_sub_left] at h
    rw [tensorL2TwoFormCurvaturePotential_smoothFormToTensor]
    rw [← smoothToTensorH1Compl_apply g 0 2 S,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, smoothToTensorH1Compl_apply]
    linarith

/-- On a closed oriented Riemannian three-manifold, the shifted variational resolvent of the
two-form chain inverts the differential Hodge Laplacian `dδ + δd` on smooth two-forms. -/
theorem twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedResolvent g
      (smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacian3Two g o α +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)) =
      smoothFormToAlternatingL2 g 2 α := by
  let S : SmoothCcTensorH1 g 0 2 := ⟨smoothFormToTensor g α⟩
  let u : (tensorH1AlternatingProjection g 2).range :=
    ⟨(S : TensorH1Compl g 0 2), ⟨(S : TensorH1Compl g 0 2), by
      change tensorH1AlternatingProjection g 2 (S : TensorH1Compl g 0 2) =
        (S : TensorH1Compl g 0 2)
      rw [tensorH1AlternatingProjection_coe]
      apply congrArg (fun T : SmoothCcTensorH1 g 0 2 => (T : TensorH1Compl g 0 2))
      apply SmoothCcTensorH1.ext
      exact (smoothAlternatingH1Projection_toCcTensor g 2 S).trans
        (smoothAlternatingProjection_smoothFormToTensor g 2 α)⟩⟩
  have hj : TensorH1ComplToTensorL2 g 0 2 (S : TensorH1Compl g 0 2) =
      (smoothFormToTensor g α : TensorL2 0 2 g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 2 S
  have hu : u = twoFormCurvatureShiftedSolution g
      (smoothFormToAlternatingL2 g 2
        (metricHodgeLaplacian3Two g o α +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)) := by
    apply twoFormCurvatureShiftedSolution_unique
    intro v
    have h := metricHodgeLaplacian3Two_tensorH1_pairing g o α
      (v : TensorH1Compl g 0 2)
    change ⟪(S : TensorH1Compl g 0 2), (v : TensorH1Compl g 0 2)⟫_ℝ +
        ⟪tensorL2TwoFormCurvaturePotential g
          (TensorH1ComplToTensorL2 g 0 2 (S : TensorH1Compl g 0 2)),
          TensorH1ComplToTensorL2 g 0 2 (v : TensorH1Compl g 0 2)⟫_ℝ +
        ‖alternatingL2TwoFormCurvaturePotential g‖ *
          ⟪TensorH1ComplToTensorL2 g 0 2 (S : TensorH1Compl g 0 2),
            TensorH1ComplToTensorL2 g 0 2 (v : TensorH1Compl g 0 2)⟫_ℝ =
      ⟪(smoothFormToTensor g
        (metricHodgeLaplacian3Two g o α +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α) : TensorL2 0 2 g),
        TensorH1ComplToTensorL2 g 0 2 (v : TensorH1Compl g 0 2)⟫_ℝ
    rw [hj]
    simp only [map_add, map_smul, UniformSpace.Completion.coe_add,
      UniformSpace.Completion.coe_smul, inner_add_left, inner_smul_left, conj_trivial]
    linarith
  rw [twoFormCurvatureShiftedResolvent, ContinuousLinearMap.comp_apply, ← hu]
  apply Subtype.ext
  exact hj

/-- On a closed oriented Riemannian three-manifold, every eigenvector of the shifted two-form
resolvent has a smooth representative solving the differential Hodge eigen-equation. -/
theorem exists_smooth_hodge3_eigenform_of_resolvent_eigenvector
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (f : (tensorL2AlternatingProjection g 2).range) (μ : ℝ)
    (hf : twoFormCurvatureShiftedResolvent g f = μ • f) :
    ∃ α : DifferentialForm I M 2,
      smoothFormToAlternatingL2 g 2 α = f ∧
      metricHodgeLaplacian3Two g o α =
        (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) • α := by
  by_cases hμ : μ = 0
  · have hf0 : f = 0 := (twoFormCurvatureShiftedResolvent_injective g)
      (by simpa only [hμ, zero_smul, map_zero] using hf)
    exact ⟨0, by rw [map_zero, hf0], by rw [map_zero, smul_zero]⟩
  obtain ⟨α, hα⟩ := exists_smooth_twoFormCurvatureShiftedResolvent_eigenvector g f μ hf
  refine ⟨α, hα, ?_⟩
  have hR : smoothFormToAlternatingL2 g 2
      (metricHodgeLaplacian3Two g o α +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α) = μ⁻¹ • f := by
    apply twoFormCurvatureShiftedResolvent_injective g
    rw [twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α, hα,
      map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hA : metricHodgeLaplacian3Two g o α +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α = μ⁻¹ • α := by
    apply smoothFormToAlternatingL2_injective g 2
    rw [map_smul, hα]
    exact hR
  rw [sub_smul]
  exact eq_sub_of_add_eq hA

end SmoothCore3

section Spectral3
open Module.End
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open IndexTheory.Analysis
open scoped ENNReal

private theorem oso_repr_eq_zero_of_mem_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι) {v : V}
    (hv : v ∈ Submodule.span ℝ (b '' s)) {i : ι} (hi : i ∉ s) : b.repr v i = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [b.repr_self, lp.single_apply, hij]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, lp.coeFn_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, hx, smul_zero]

private theorem oso_norm_le_of_repr_bound
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (x y : V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖b.repr x i‖ ≤ C * ‖b.repr y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hp : ‖b.repr x‖ ≤ ‖C • b.repr y‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hC] using h i
  simpa only [b.repr.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hp

private theorem oso_norm_le_on_spectral_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    {L : ℝ} (hL : 0 ≤ L) (x y : V)
    (hx : x ∈ Submodule.span ℝ (b '' {i | rate i ≤ L}))
    (hy : ∀ i, b.repr y i = rate i * b.repr x i) : ‖y‖ ≤ L * ‖x‖ := by
  apply oso_norm_le_of_repr_bound b y x hL
  intro i
  rw [hy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hrate i)]
  by_cases hi : rate i ≤ L
  · exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  · rw [oso_repr_eq_zero_of_mem_span b _ hx hi, norm_zero, mul_zero, mul_zero]

private theorem oso_finite_subfamily_of_finiteDimensional_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι)
    [FiniteDimensional ℝ (Submodule.span ℝ (b '' s))] : s.Finite := by
  let v : s → Submodule.span ℝ (b '' s) := fun i =>
    ⟨b i, Submodule.subset_span ⟨i, i.property, rfl⟩⟩
  have hi : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (Submodule.span ℝ (b '' s)).subtype
      (b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)
  let : Finite s := hi.finite
  exact Set.toFinite s

private theorem oso_card_subfamily_eq_finrank_span
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (s : Set ι) (hs : s.Finite) :
    Nat.card s = Module.finrank ℝ (Submodule.span ℝ (b '' s)) := by
  let : Fintype s := hs.fintype
  have hi := b.orthonormal.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective
  have hrange : Set.range (b ∘ (Subtype.val : s → ι)) = b '' s := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hi, hrange]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- On a closed oriented Riemannian three-manifold, every eigenvalue `μ` of the shifted
two-form resolvent gives a nonnegative Hodge eigenvalue `μ⁻¹ - (‖W‖ + 1)`. -/
theorem twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : HasEigenvalue (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    0 ≤ μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  obtain ⟨α, hα, hΔ⟩ := exists_smooth_hodge3_eigenform_of_resolvent_eigenvector g o f μ
    hf.apply_eq_smul
  have hne : α ≠ 0 := by
    rintro rfl
    exact hf.2 (by rw [← hα, map_zero])
  have hpos : 0 < metricFormL2Inner g α α := by
    apply lt_of_le_of_ne (metricFormL2Inner_self_nonneg g α)
    intro h
    exact hne ((metricFormL2Inner_self_eq_zero g α).mp h.symm)
  have h := metricHodgeLaplacian3Two_pairing g o α α
  rw [hΔ, metricFormL2Inner_smul_left] at h
  have hd := metricFormL2Inner_self_nonneg g (DifferentialForm.exteriorDerivative α)
  have hδ := metricFormL2Inner_self_nonneg g (metricCodifferential3Two g o α)
  exact nonneg_of_mul_nonneg_left (by linarith) hpos

private theorem oso_norm_hodgeLaplacianTwoFormL2_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {L : ℝ} (hL : 0 ≤ L) (u : (hodgeLaplacianTwoFormL2 g).domain)
    (hu : (u : (tensorL2AlternatingProjection g 2).range) ∈ twoFormSpectralSubspace g L) :
    ‖hodgeLaplacianTwoFormL2 g u‖ ≤ L * ‖(u : (tensorL2AlternatingProjection g 2).range)‖ := by
  exact oso_norm_le_on_spectral_span (twoFormCurvatureShiftedResolventEigenbasis g)
    (fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o i.1.property) hL _ _ hu (fun i => hodgeLaplacianTwoFormL2_repr_apply g u i)

private theorem oso_spectralSubspace_weighted_bound [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {L : ℝ} (hL : 0 ≤ L)
    (v : (twoFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 2).range.subtype) :
    let hc := tensorResolventL2_isCompactOperator g 0 2
    And (Summable (fun i : TensorEigenIdx g 0 2 =>
      (1 + TensorEigenIdx.lambda i) ^ 2 * (tensorL2Coeff hc (v : TensorL2 0 2 g) i) ^ 2))
    ((∑' i : TensorEigenIdx g 0 2,
      (1 + TensorEigenIdx.lambda i) ^ 2 * (tensorL2Coeff hc (v : TensorL2 0 2 g) i) ^ 2) ≤
      (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1) ^ 2 * ‖(v : TensorL2 0 2 g)‖ ^ 2) := by
  obtain ⟨u, hu, huv⟩ := v.property
  let ud : (hodgeLaplacianTwoFormL2 g).domain :=
    ⟨u, twoFormSpectralSubspace_le_hodgeLaplacianTwoFormL2_domain g L hu⟩
  obtain ⟨z, hz, hnz⟩ := hodgeLaplacianTwoFormL2_spectralH2_estimate g ud
  have hvz : tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
      (by norm_num : (0 : ℝ) ≤ 2) z = (v : TensorL2 0 2 g) := hz.trans huv
  have hcoeff (i : TensorEigenIdx g 0 2) :
      tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2) (v : TensorL2 0 2 g) i =
        z.coeff i := by rw [← hvz, tensorHsToL2_tensorL2Coeff]
  have hn : ‖z‖ ≤ (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1) *
      ‖(v : TensorL2 0 2 g)‖ := by
    have hA := oso_norm_hodgeLaplacianTwoFormL2_le g o hL ud hu
    have huvnorm : ‖u‖ = ‖(v : TensorL2 0 2 g)‖ := congrArg norm huv
    change ‖z‖ ≤ _ at hnz
    calc
      ‖z‖ ≤ ‖hodgeLaplacianTwoFormL2 g ud‖ +
          (‖tensorL2TwoFormCurvaturePotential g‖ + 1) * ‖u‖ := hnz
      _ ≤ L * ‖u‖ + (‖tensorL2TwoFormCurvaturePotential g‖ + 1) * ‖u‖ :=
        add_le_add hA (le_refl _)
      _ = _ := by rw [huvnorm]; ring
  constructor
  · simpa only [hcoeff, tensorSobolevWeight, Real.rpow_two] using z.weighted_summable
  · have heq : (∑' i : TensorEigenIdx g 0 2,
        (1 + TensorEigenIdx.lambda i) ^ 2 *
          (tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2)
            (v : TensorL2 0 2 g) i) ^ 2) = ‖z‖ ^ 2 := by
      rw [TensorHs.norm_sq_eq_tsum]
      apply tsum_congr
      intro i
      rw [hcoeff, tensorSobolevWeight, Real.rpow_two]
    rw [heq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hn 2

private theorem oso_twoFormSpectralSubspace_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {L : ℝ} (hL : 0 ≤ L) : FiniteDimensional ℝ (twoFormSpectralSubspace g L) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let S := (twoFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 2).range.subtype
  let : FiniteDimensional ℝ S :=
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
        (tensorResolventL2_isCompactOperator g 0 2)).finiteDimensional_of_weighted_bound S
    (fun i => 1 + TensorEigenIdx.lambda i)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2)
    (by positivity) (by linarith)
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 2 _)
    (fun u => (oso_spectralSubspace_weighted_bound g o hL u).1)
    (fun u => (oso_spectralSubspace_weighted_bound g o hL u).2)
  exact FiniteDimensional.of_injective
    (Submodule.equivMapOfInjective (tensorL2AlternatingProjection g 2).range.subtype
      Subtype.val_injective (twoFormSpectralSubspace g L)).toLinearMap
    (LinearEquiv.injective _)

private theorem oso_twoFormSpectralSubspace_finrank_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {L : ℝ} (hL : 0 ≤ L) :
    Module.finrank ℝ (twoFormSpectralSubspace g L) ≤
      Nat.card {i : TensorEigenIdx g 0 2 //
        1 + TensorEigenIdx.lambda i < L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2} := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let S := (twoFormSpectralSubspace g L).map (tensorL2AlternatingProjection g 2).range.subtype
  have hb :=
    (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
        (tensorResolventL2_isCompactOperator g 0 2)).finrank_le_card_of_weighted_bound S
    (fun i => 1 + TensorEigenIdx.lambda i)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 1)
    (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2)
    (by positivity) (by linarith)
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 2 _)
    (fun u => (oso_spectralSubspace_weighted_bound g o hL u).1)
    (fun u => (oso_spectralSubspace_weighted_bound g o hL u).2)
  simpa only [S, Submodule.finrank_map_subtype_eq] using hb

/-- On a closed oriented Riemannian three-manifold only finitely many two-form Hodge
eigenmodes (with multiplicity) lie below any cutoff `L ≥ 0`. -/
theorem twoFormEigenmodes_le_finite3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {L : ℝ} (hL : 0 ≤ L) :
    {i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) |
      (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L}.Finite := by
  let s : Set (Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :=
    {i | (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L}
  let : FiniteDimensional ℝ
      (Submodule.span ℝ (twoFormCurvatureShiftedResolventEigenbasis g '' s)) :=
    oso_twoFormSpectralSubspace_finiteDimensional g o hL
  exact oso_finite_subfamily_of_finiteDimensional_span
    (twoFormCurvatureShiftedResolventEigenbasis g) s

/-- On a closed oriented Riemannian three-manifold the number of two-form Hodge eigenmodes
below `L` is at most the number of rough (Bochner) `(0,2)`-tensor modes below
`L + ‖W‖ + 2`. -/
theorem twoFormEigenmodes_count_le_roughModeCount3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {L : ℝ} (hL : 0 ≤ L) :
    Nat.card {i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) //
      (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L} ≤
      Nat.card {i : TensorEigenIdx g 0 2 //
        1 + TensorEigenIdx.lambda i < L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2} := by
  have hc := oso_card_subfamily_eq_finrank_span (twoFormCurvatureShiftedResolventEigenbasis g)
    _ (twoFormEigenmodes_le_finite3 g o hL)
  exact hc.trans_le (oso_twoFormSpectralSubspace_finrank_le g o hL)

/-- The smooth two-form representing a vector of the shifted-resolvent Hilbert eigenbasis on
a closed oriented Riemannian three-manifold. -/
def hodge3TwoFormEigenform (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    DifferentialForm I M 2 :=
  Classical.choose (exists_smooth_hodge3_eigenform_of_resolvent_eigenvector g o
    (twoFormCurvatureShiftedResolventEigenbasis g i) i.1
    (twoFormCurvatureShiftedResolventEigenbasis_apply g i))

/-- The smooth representative realizes the Hilbert basis vector in the alternating `L²`
space. -/
theorem hodge3TwoFormEigenform_toL2 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothFormToAlternatingL2 g 2 (hodge3TwoFormEigenform g o i) =
      twoFormCurvatureShiftedResolventEigenbasis g i :=
  (Classical.choose_spec (exists_smooth_hodge3_eigenform_of_resolvent_eigenvector g o
    (twoFormCurvatureShiftedResolventEigenbasis g i) i.1
    (twoFormCurvatureShiftedResolventEigenbasis_apply g i))).1

/-- The smooth representatives are eigenforms of the Hodge Laplacian `dδ + δd` on two-forms,
with eigenvalue `μ⁻¹ - (‖W‖ + 1) ≥ 0` read from the index. -/
theorem metricHodgeLaplacian3Two_hodge3TwoFormEigenform (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    metricHodgeLaplacian3Two g o (hodge3TwoFormEigenform g o i) =
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
        hodge3TwoFormEigenform g o i :=
  (Classical.choose_spec (exists_smooth_hodge3_eigenform_of_resolvent_eigenvector g o
    (twoFormCurvatureShiftedResolventEigenbasis g i) i.1
    (twoFormCurvatureShiftedResolventEigenbasis_apply g i))).2

end Spectral3

section Zero3
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth
  eigenvectorSmooth_toL2 tensorResolventEigenbasisVec tensorResolventHilbertEigenbasisSigma
  tensorResolventHilbertEigenbasisSigma_apply)
open IndexTheory.Analysis
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

omit [CompactSpace M] in
private theorem oso_d0_tensor_field (g : SmoothRiemannianMetric I M)
    (f : DifferentialForm I M 0) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (DifferentialForm.exteriorDerivative f) =
      metricNabla0S g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) f) := by
  apply DFunLike.ext _ _
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  change DifferentialForm.exteriorDerivative f x v = metricNabla0S g
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) f) x v
  rw [hv, exteriorDerivative_zero_eq_leviCivita g]
  exact (oso_metricNabla_form_apply g f x (v 0) ![]).symm

omit [CompactSpace M] in
/-- In dimension three, the Hodge Laplacian on functions is minus the rough (Bochner)
Laplacian: `Δ₀ f = δ d f = -tr ∇² f`. -/
theorem metricHodgeLaplacian3Zero_eq_neg_roughLap (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (f : DifferentialForm I M 0) (x : M) :
    metricHodgeLaplacian3Zero g o f x ![] =
      -roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) f) x ![] := by
  obtain ⟨b, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g x
  rw [metricHodgeLaplacian3Zero_apply, metricCodifferential3One_apply_orthonormal g o _ x b hON]
  have ht := metricTraceFirstTwoField_apply_orthonormal g x
    (metricNabla0S g (metricNabla0S g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) f))) b hON ![]
  change roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _)) f) x ![] = _ at ht
  rw [ht]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← oso_metricNabla_form_apply g (DifferentialForm.exteriorDerivative f) x (b i) ![b i],
    oso_d0_tensor_field]
  rfl

private theorem oso_rawTensorConnLapSmooth_zeroForm
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (f : DifferentialForm I M 0) :
    rawTensorConnLapSmooth g 0 0 (smoothFormToTensor g f) =
      smoothFormToTensor g (-metricHodgeLaplacian3Zero g o f) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, oso_smoothFormToTensor_toTensorRSField,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![] := Subsingleton.elim _ _
  have hw := metricHodgeLaplacian3Zero_eq_neg_roughLap g o f x
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) f) x v) =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      ((-1 : ℝ) * metricHodgeLaplacian3Zero g o f x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD, hv]
  congr 1
  linarith

private theorem oso_coeff_eigenvectorSmooth00 [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) [DecidableEq (TensorEigenIdx g 0 0)]
    (i j : TensorEigenIdx g 0 0) :
    tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 0)
        ((eigenvectorSmooth g 0 0 j : TensorL2 0 0 g)) i =
      (if i = j then (1 : ℝ) else 0) := by
  classical
  set hc := tensorResolventL2_isCompactOperator g 0 0 with hc_def
  set b := tensorResolventHilbertEigenbasisSigma hc with hb_def
  change (b.repr (eigenvectorSmooth g 0 0 j : TensorL2 0 0 g) i) =
    if i = j then (1 : ℝ) else 0
  have hbj : (eigenvectorSmooth g 0 0 j : TensorL2 0 0 g) = b j := by
    calc
      (eigenvectorSmooth g 0 0 j : TensorL2 0 0 g)
          = tensorResolventEigenbasisVec hc j :=
        eigenvectorSmooth_toL2 g 0 0 j
      _ = b j := by
        rw [hb_def]
        exact (tensorResolventHilbertEigenbasisSigma_apply hc j).symm
  rw [hbj, HilbertBasis.repr_apply_apply, real_inner_comm]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl]
    simpa using horth j j
  · have hne : i ≠ j := fun hij => hji hij.symm
    rw [ite_eq_right hne]
    exact Orthonormal.inner_eq_zero b.orthonormal hji

private theorem oso_eigenvectorSmooth00_rawLap [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    rawTensorConnLapSmooth g 0 0 (eigenvectorSmooth g 0 0 i) =
      (-TensorEigenIdx.lambda i) • eigenvectorSmooth g 0 0 i := by
  classical
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  rw [map_smul]
  set hc := tensorResolventL2_isCompactOperator g 0 0 with hc_def
  set b := tensorResolventHilbertEigenbasisSigma hc with hb_def
  apply b.repr.injective
  ext j
  change tensorL2Coeff hc
      (SmoothCcTensor.toL2 (rawTensorConnLapSmooth g 0 0
        (eigenvectorSmooth g 0 0 i))) j =
    tensorL2Coeff hc ((-TensorEigenIdx.lambda i) •
      SmoothCcTensor.toL2 (eigenvectorSmooth g 0 0 i)) j
  rw [rawLap_coeff g 0 hc (eigenvectorSmooth g 0 0 i) j,
    tensorL2Coeff_smul hc (-TensorEigenIdx.lambda i)
      (SmoothCcTensor.toL2 (eigenvectorSmooth g 0 0 i)) j]
  have hcoeff := oso_coeff_eigenvectorSmooth00 g j i
  rw [← SmoothCcTensor.toL2_apply] at hcoeff
  rw [hcoeff]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- The smooth function on a closed oriented Riemannian three-manifold represented by the
`i`-th vector of the rough-Laplacian Hilbert eigenbasis of `L²` functions. -/
def hodge3ZeroFormEigenform [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (i : TensorEigenIdx g 0 0) : DifferentialForm I M 0 :=
  smoothTensorAlternatingForm g (eigenvectorSmooth g 0 0 i)

omit [T2Space M] [I.Boundaryless] in
private theorem oso_formTensor_zero (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) : smoothFormToTensor g (smoothTensorAlternatingForm g S) = S := by
  apply SmoothCcTensor.ext
  change MixedSection.fromMultilinearSection ∞
    (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _))
      (MultilinearSection.alternatization (MixedSection.toMultilinearSection ∞ S.toSection))) =
    S.toSection
  have hm : AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _))
      (MultilinearSection.alternatization (MixedSection.toMultilinearSection ∞ S.toSection)) =
      MixedSection.toMultilinearSection ∞ S.toSection := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    change ContinuousMultilinearMap.alternatizationCLM
      ((MixedSection.toMultilinearSection ∞ S.toSection) x) v =
      (MixedSection.toMultilinearSection ∞ S.toSection) x v
    simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply]
    rw [ContinuousMultilinearMap.alternatization_apply_apply]
    simp
  rw [hm]
  exact MixedSection.fromMultilinearSection_toMultilinearSection ∞ S.toSection

/-- The smooth representative realizes the Hilbert basis vector in `L²`. -/
theorem smoothFormToTensor_hodge3ZeroFormEigenform [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    smoothFormToTensor g (hodge3ZeroFormEigenform g i) =
      eigenvectorSmooth g 0 0 i := by
  rw [hodge3ZeroFormEigenform, oso_formTensor_zero]

/-- The smooth representatives are eigenfunctions of the Hodge Laplacian `δd` on functions of a
closed oriented Riemannian three-manifold, with the rough eigenvalue `λᵢ ≥ 0`. -/
theorem metricHodgeLaplacian3Zero_hodge3ZeroFormEigenform [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : TensorEigenIdx g 0 0) :
    metricHodgeLaplacian3Zero g o (hodge3ZeroFormEigenform g i) =
      TensorEigenIdx.lambda i • hodge3ZeroFormEigenform g i := by
  have h := oso_rawTensorConnLapSmooth_zeroForm g o (hodge3ZeroFormEigenform g i)
  rw [smoothFormToTensor_hodge3ZeroFormEigenform, oso_eigenvectorSmooth00_rawLap] at h
  have h2 := congrArg (smoothTensorAlternatingForm g) h
  rw [map_smul, smoothTensorAlternatingForm_smoothFormToTensor] at h2
  change (-TensorEigenIdx.lambda i) • hodge3ZeroFormEigenform g i =
    -metricHodgeLaplacian3Zero g o (hodge3ZeroFormEigenform g i) at h2
  rw [neg_smul] at h2
  exact (neg_inj.mp h2).symm

end Zero3

section AbstractDiagonalization
open Module Submodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {κ D : Type*} [AddCommGroup D] [Module ℝ D]

/-- The finite-dimensional span of the Hilbert basis vectors with label `μ`. -/
private def osoW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ) : Submodule ℝ H :=
  span ℝ (e '' {k | ℓ k = μ})

private theorem oso_mem_osoW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (k : κ) :
    e k ∈ osoW e ℓ (ℓ k) := subset_span ⟨k, rfl, rfl⟩

private theorem oso_inner_eq_zero_of_mem_osoW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {μ : ℝ}
    {w : H} (hw : w ∈ osoW e ℓ μ) {k : κ} (hk : ℓ k ≠ μ) : ⟪e k, w⟫ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hne : k ≠ j := by
      rintro rfl
      exact hk hj
    exact e.orthonormal.inner_eq_zero hne
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

private theorem oso_osoW_orthogonal (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {μ μ' : ℝ}
    (hne : μ ≠ μ') {w w' : H} (hw : w ∈ osoW e ℓ μ) (hw' : w' ∈ osoW e ℓ μ') :
    ⟪w, w'⟫ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact oso_inner_eq_zero_of_mem_osoW e ℓ hw' (by rw [hj]; exact hne)
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Finite expansion of a vector of `osoW` in the Hilbert basis. -/
private theorem oso_sum_inner_smul (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) {w : H} (hw : w ∈ osoW e ℓ μ) :
    ∑ k ∈ hF.toFinset, ⟪e k, w⟫ • e k = w := by
  have hs := e.hasSum_repr w
  have h0 : ∀ k ∉ hF.toFinset, e.repr w k • e k = 0 := by
    intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    rw [e.repr_apply_apply, oso_inner_eq_zero_of_mem_osoW e ℓ hw hk, zero_smul]
  have hsum := (hasSum_sum_of_ne_finset_zero h0).unique hs
  rw [← hsum]
  exact Finset.sum_congr rfl (fun k _ => by rw [e.repr_apply_apply, hsum])

/-- A linear right inverse of `J` on `osoW`. -/
private def osoL (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ) (hF : {k | ℓ k = μ}.Finite)
    (U : κ → D) : osoW e ℓ μ →ₗ[ℝ] D where
  toFun w := ∑ k ∈ hF.toFinset, ⟪e k, (w : H)⟫ • U k
  map_add' w w' := by
    simp only [Submodule.coe_add, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Submodule.coe_smul, inner_smul_right, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

private theorem oso_J_osoL (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (w : osoW e ℓ μ) : J (osoL e ℓ μ hF U w) = w := by
  change J (∑ k ∈ hF.toFinset, ⟪e k, (w : H)⟫ • U k) = w
  rw [map_sum]
  simp only [map_smul, hU]
  exact oso_sum_inner_smul e ℓ μ hF w.property

private theorem oso_osoL_mem (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) (U : κ → D) (w : osoW e ℓ μ) :
    osoL e ℓ μ hF U w ∈ span ℝ (U '' {k | ℓ k = μ}) := by
  change ∑ k ∈ hF.toFinset, ⟪e k, (w : H)⟫ • U k ∈ _
  apply Submodule.sum_mem
  intro k hk
  rw [Set.Finite.mem_toFinset] at hk
  exact Submodule.smul_mem _ _ (subset_span ⟨k, hk, rfl⟩)

private theorem oso_J_mem_osoW (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k) {u : D}
    (hu : u ∈ span ℝ (U '' {k | ℓ k = μ})) : J u ∈ osoW e ℓ μ := by
  have h := Submodule.mem_map_of_mem (f := J) hu
  rw [Submodule.map_span, ← Set.image_comp] at h
  have he : (J ∘ U) '' {k | ℓ k = μ} = e '' {k | ℓ k = μ} := by
    apply Set.image_congr
    intro k _
    exact hU k
  rwa [he] at h

/-- The operator `T` transported to the finite-dimensional block `osoW`. -/
private def osoT (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ) (hF : {k | ℓ k = μ}.Finite)
    (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k) (T : D →ₗ[ℝ] D)
    (hinv : ∀ u ∈ span ℝ (U '' {k | ℓ k = μ}), T u ∈ span ℝ (U '' {k | ℓ k = μ})) :
    osoW e ℓ μ →ₗ[ℝ] osoW e ℓ μ :=
  LinearMap.codRestrict (osoW e ℓ μ) (J ∘ₗ T ∘ₗ osoL e ℓ μ hF U) (fun w =>
    oso_J_mem_osoW e ℓ μ J U hU (hinv _ (oso_osoL_mem e ℓ μ hF U w)))

private theorem oso_osoT_symm (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (μ : ℝ)
    (hF : {k | ℓ k = μ}.Finite) (J : D →ₗ[ℝ] H) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (T : D →ₗ[ℝ] D)
    (hsym : ∀ u v, ⟪J (T u), J v⟫ = ⟪J u, J (T v)⟫)
    (hinv : ∀ u ∈ span ℝ (U '' {k | ℓ k = μ}), T u ∈ span ℝ (U '' {k | ℓ k = μ})) :
    (osoT e ℓ μ hF J U hU T hinv).IsSymmetric := by
  intro w w'
  change ⟪J (T (osoL e ℓ μ hF U w)), (w' : H)⟫ = ⟪(w : H), J (T (osoL e ℓ μ hF U w'))⟫
  conv_lhs => rw [← oso_J_osoL e ℓ μ hF J U hU w']
  conv_rhs => rw [← oso_J_osoL e ℓ μ hF J U hU w]
  exact hsym _ _

private theorem oso_sq_on_span (ℓ : κ → ℝ) (μ : ℝ) (U : κ → D) (T : D →ₗ[ℝ] D)
    (hsq : ∀ k, T (T (U k)) = ℓ k • U k) {u : D}
    (hu : u ∈ span ℝ (U '' {k | ℓ k = μ})) : T (T u) = μ • u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hsq, show ℓ k = μ from hk]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_comm]

private theorem oso_mem_span_of_sq
    (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (hfin : ∀ μ : ℝ, {k | ℓ k = μ}.Finite)
    (J : D →ₗ[ℝ] H) (hJ : Function.Injective J) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (T : D →ₗ[ℝ] D)
    (hsym : ∀ u v, ⟪J (T u), J v⟫ = ⟪J u, J (T v)⟫)
    (hsq : ∀ k, T (T (U k)) = ℓ k • U k) {v : D} {μ : ℝ} (hv : T (T v) = μ • v) :
    v ∈ span ℝ (U '' {k | ℓ k = μ}) := by
  classical
  have hcoef (k : κ) (hk : ℓ k ≠ μ) : ⟪e k, J v⟫ = 0 := by
    have h1 : ⟪J (T (T (U k))), J v⟫ = ⟪J (U k), J (T (T v))⟫ := by
      rw [hsym, ← hsym (U k)]
    rw [hsq, hv, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hU] at h1
    have h2 : (ℓ k - μ) * ⟪e k, J v⟫ = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hk)
  let F := (hfin μ).toFinset
  have h0 : ∀ k ∉ F, e.repr (J v) k • e k = 0 := by
    intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    rw [e.repr_apply_apply, hcoef k hk, zero_smul]
  have hsum := (hasSum_sum_of_ne_finset_zero h0).unique (e.hasSum_repr (J v))
  have hJv : J v = J (∑ k ∈ F, ⟪e k, J v⟫ • U k) := by
    rw [map_sum]
    simp only [map_smul, hU]
    rw [← hsum]
    exact Finset.sum_congr rfl (fun k _ => by rw [e.repr_apply_apply, hsum])
  rw [hJ hJv]
  apply Submodule.sum_mem
  intro k hk
  rw [Set.Finite.mem_toFinset] at hk
  exact Submodule.smul_mem _ _ (subset_span ⟨k, hk, rfl⟩)

/-- **Diagonalization of a symmetric operator commuting with a diagonal one.** Let `e` be a
Hilbert basis of `H` with labels `ℓ` having finite fibres, `J : D → H` an injective linear map
realizing each `e k` by `U k`, and `T` an operator on `D` that is symmetric through `J`
and squares to the label (`T (T (U k)) = ℓ k • U k`). Then `H` has
a Hilbert basis indexed by the same set, realized by `T`-eigenvectors whose eigenvalues square
to the labels. (Block invariance of `T` follows from these hypotheses.) -/
theorem exists_hilbertBasis_eigen_of_sq_eq_diagonal [CompleteSpace H]
    (e : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) (hfin : ∀ μ : ℝ, {k | ℓ k = μ}.Finite)
    (J : D →ₗ[ℝ] H) (hJ : Function.Injective J) (U : κ → D) (hU : ∀ k, J (U k) = e k)
    (T : D →ₗ[ℝ] D)
    (hsym : ∀ u v, ⟪J (T u), J v⟫ = ⟪J u, J (T v)⟫)
    (hsq : ∀ k, T (T (U k)) = ℓ k • U k) :
    ∃ (f : HilbertBasis κ ℝ H) (V : κ → D) (ν : κ → ℝ),
      (∀ k, J (V k) = f k) ∧ (∀ k, T (V k) = ν k • V k) ∧ (∀ k, ν k ^ 2 = ℓ k) := by
  classical
  have hinv (μ : ℝ) (u : D) (hu : u ∈ span ℝ (U '' {k | ℓ k = μ})) :
      T u ∈ span ℝ (U '' {k | ℓ k = μ}) := by
    apply oso_mem_span_of_sq e ℓ hfin J hJ U hU T hsym hsq (μ := μ)
    rw [oso_sq_on_span ℓ μ U T hsq hu, map_smul]
  -- finite-dimensional blocks and their eigenbases
  have hfd (μ : ℝ) : FiniteDimensional ℝ (osoW e ℓ μ) :=
    FiniteDimensional.span_of_finite ℝ ((hfin μ).image _)
  let d : ℝ → ℕ := fun μ => finrank ℝ (osoW e ℓ μ)
  let Tμ : (μ : ℝ) → osoW e ℓ μ →ₗ[ℝ] osoW e ℓ μ :=
    fun μ => osoT e ℓ μ (hfin μ) J U hU T (hinv μ)
  have hTμ (μ : ℝ) : (Tμ μ).IsSymmetric := oso_osoT_symm e ℓ μ (hfin μ) J U hU T hsym (hinv μ)
  let b : (μ : ℝ) → OrthonormalBasis (Fin (d μ)) ℝ (osoW e ℓ μ) :=
    fun μ => (hTμ μ).eigenvectorBasis rfl
  -- the dimension of a block is the size of its fibre
  have hcard (μ : ℝ) : Nat.card {k // ℓ k = μ} = d μ := by
    have hli : LinearIndependent ℝ (fun k : {k // ℓ k = μ} => e k) :=
      e.orthonormal.linearIndependent.comp _ Subtype.val_injective
    let : Fintype {k // ℓ k = μ} := (hfin μ).fintype
    have himg : e '' {k | ℓ k = μ} = Set.range (fun k : {k // ℓ k = μ} => e k) := by
      ext v
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        exact ⟨k, hk, rfl⟩
    change _ = finrank ℝ (span ℝ (e '' {k | ℓ k = μ}))
    rw [himg, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  let : ∀ μ : ℝ, Finite {k // ℓ k = μ} := fun μ => (hfin μ).to_subtype
  let pf : (μ : ℝ) → {k // ℓ k = μ} ≃ Fin (d μ) := fun μ => Finite.equivFinOfCardEq (hcard μ)
  let idx : (k : κ) → Fin (d (ℓ k)) := fun k => pf (ℓ k) ⟨k, rfl⟩
  let F : κ → H := fun k => (b (ℓ k) (idx k) : H)
  let V : κ → D := fun k => osoL e ℓ (ℓ k) (hfin (ℓ k)) U (b (ℓ k) (idx k))
  let ν : κ → ℝ := fun k => (hTμ (ℓ k)).eigenvalues rfl (idx k)
  have hF_eq (k : κ) (μ : ℝ) (h : ℓ k = μ) : F k = (b μ (pf μ ⟨k, h⟩) : H) := by
    subst h
    rfl
  have hJV (k : κ) : J (V k) = F k := oso_J_osoL e ℓ _ (hfin _) J U hU _
  -- orthonormality
  have hON : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro k k'
    by_cases hl : ℓ k = ℓ k'
    · rw [hF_eq k (ℓ k') hl, hF_eq k' (ℓ k') rfl, ← Submodule.coe_inner,
        orthonormal_iff_ite.mp (b (ℓ k')).orthonormal]
      have hiff : pf (ℓ k') ⟨k, hl⟩ = pf (ℓ k') ⟨k', rfl⟩ ↔ k = k' := by
        rw [(pf (ℓ k')).apply_eq_iff_eq, Subtype.mk.injEq]
      simp only [hiff]
    · have hne : k ≠ k' := fun h => hl (h ▸ rfl)
      simp only [hne, ↓reduceIte]
      exact oso_osoW_orthogonal e ℓ hl (b (ℓ k) (idx k)).property (b (ℓ k') (idx k')).property
  -- density
  have hdense : ⊤ ≤ (span ℝ (Set.range F)).topologicalClosure := by
    have hle : span ℝ (Set.range e) ≤ span ℝ (Set.range F) := by
      apply span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hspan : (osoW e ℓ (ℓ k)) ≤ span ℝ (Set.range F) := by
        intro w hw
        have hw' : (⟨w, hw⟩ : osoW e ℓ (ℓ k)) ∈ span ℝ (Set.range (b (ℓ k))) := by
          have h := (b (ℓ k)).toBasis.mem_span ⟨w, hw⟩
          rwa [OrthonormalBasis.coe_toBasis] at h
        have hmap := Submodule.mem_map_of_mem (f := (osoW e ℓ (ℓ k)).subtype) hw'
        rw [Submodule.map_span] at hmap
        refine span_mono ?_ hmap
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨((pf (ℓ k)).symm i : {j // ℓ j = ℓ k}), ?_⟩
        rw [hF_eq _ (ℓ k) ((pf (ℓ k)).symm i).property]
        simp
      exact hspan (oso_mem_osoW e ℓ k)
    calc ⊤ ≤ (span ℝ (Set.range e)).topologicalClosure := by
          rw [e.dense_span]
      _ ≤ (span ℝ (Set.range F)).topologicalClosure :=
          Submodule.topologicalClosure_mono hle
  refine ⟨HilbertBasis.mk hON hdense, V, ν, fun k => by rw [HilbertBasis.coe_mk]; exact hJV k,
    fun k => ?_, fun k => ?_⟩
  · apply hJ
    rw [map_smul, hJV]
    exact congrArg Subtype.val ((hTμ (ℓ k)).apply_eigenvectorBasis rfl (idx k))
  · have hT : T (V k) = ν k • V k := by
      apply hJ
      rw [map_smul, hJV]
      exact congrArg Subtype.val ((hTμ (ℓ k)).apply_eigenvectorBasis rfl (idx k))
    have hsqV := oso_sq_on_span ℓ (ℓ k) U T hsq
      (oso_osoL_mem e ℓ _ (hfin _) U (b (ℓ k) (idx k)))
    change T (T (V k)) = ℓ k • V k at hsqV
    rw [hT, map_smul, hT, smul_smul] at hsqV
    have hV0 : V k ≠ 0 := by
      intro h0
      have h1 := hJV k
      rw [h0, map_zero] at h1
      have := hON.ne_zero k
      exact this h1.symm
    have := sub_eq_zero.mpr hsqV
    rw [← sub_smul] at this
    rw [sq]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hV0)

end AbstractDiagonalization

section EvenL2
open Module Submodule
open DifferentialGeometry.Integral.L2
open IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The `L²` space of even forms `Ω⁰ ⊕ Ω²`: tensor `L²` functions times the alternating `L²`
two-forms, with the product (`ℓ²`) inner product. -/
abbrev evenFormL2 (g : SmoothRiemannianMetric I M) : Type _ :=
  WithLp 2 (TensorL2 0 0 g × (tensorL2AlternatingProjection g 2).range)

/-- The isometric realization of smooth even forms in `evenFormL2`; the two-form component is
rescaled by `1/√2` so that the inner product is `metricFormL2Inner` in each degree. -/
def evenFormToL2 (g : SmoothRiemannianMetric I M) :
    (DifferentialForm I M 0 × DifferentialForm I M 2) →ₗ[ℝ] evenFormL2 g :=
  (WithLp.linearEquiv 2 ℝ
      (TensorL2 0 0 g × (tensorL2AlternatingProjection g 2).range)).symm.toLinearMap
    ∘ₗ LinearMap.prodMap
      ((SmoothCcTensor.toL2 (g := g) (r := 0) (s := 0)).toLinearMap ∘ₗ smoothFormToTensor g)
      ((Real.sqrt 2)⁻¹ • smoothFormToAlternatingL2 g 2)

theorem evenFormToL2_apply (g : SmoothRiemannianMetric I M)
    (u : DifferentialForm I M 0 × DifferentialForm I M 2) :
    evenFormToL2 g u = WithLp.toLp 2 (SmoothCcTensor.toL2 (smoothFormToTensor g u.1),
      (Real.sqrt 2)⁻¹ • smoothFormToAlternatingL2 g 2 u.2) := rfl

/-- `evenFormToL2` is an isometry for the even-form pairing `⟨f, h⟩ + ⟨w, η⟩`. -/
theorem inner_evenFormToL2 (g : SmoothRiemannianMetric I M)
    (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    ⟪evenFormToL2 g u, evenFormToL2 g v⟫ =
      metricFormL2Inner g u.1 v.1 + metricFormL2Inner g u.2 v.2 := by
  rw [evenFormToL2_apply, evenFormToL2_apply, WithLp.prod_inner_apply]
  change ⟪SmoothCcTensor.toL2 (smoothFormToTensor g u.1),
      SmoothCcTensor.toL2 (smoothFormToTensor g v.1)⟫ +
    ⟪(Real.sqrt 2)⁻¹ • smoothFormToAlternatingL2 g 2 u.2,
      (Real.sqrt 2)⁻¹ • smoothFormToAlternatingL2 g 2 v.2⟫ = _
  have hsm (c : ℝ) (a b : (tensorL2AlternatingProjection g 2).range) :
      ⟪c • a, c • b⟫ = c * (c * ⟪a, b⟫) := by
    rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul,
      real_inner_smul_left, real_inner_smul_right]
  rw [hsm, smoothFormToAlternatingL2_inner, SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply,
    smoothFormToTensor_inner]
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← mul_assoc, hs]
  norm_num [Nat.factorial]
  ring

theorem evenFormToL2_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (evenFormToL2 g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h := inner_evenFormToL2 g u u
  rw [hu, inner_zero_left] at h
  have h1 := metricFormL2Inner_self_nonneg g u.1
  have h2 := metricFormL2Inner_self_nonneg g u.2
  exact Prod.ext ((metricFormL2Inner_self_eq_zero g _).mp (by linarith))
    ((metricFormL2Inner_self_eq_zero g _).mp (by linarith))

end EvenL2

section ProdHilbert
open Submodule
variable {A B ι₀ ι₂ : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private def osoProdVec (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B) :
    ι₀ ⊕ ι₂ → WithLp 2 (A × B) :=
  Sum.elim (fun i => WithLp.toLp 2 (b0 i, 0)) (fun j => WithLp.toLp 2 (0, b2 j))

private theorem oso_eq_zero_of_inner_basis {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : HilbertBasis ι ℝ V) (x : V) (h : ∀ i, ⟪b i, x⟫ = 0) : x = 0 := by
  have hs := b.hasSum_repr x
  simp only [b.repr_apply_apply, h, zero_smul] at hs
  exact hs.unique hasSum_zero

omit [CompleteSpace A] [CompleteSpace B] in
private theorem oso_prodVec_orthonormal (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B) :
    Orthonormal ℝ (osoProdVec b0 b2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | j) (i' | j') <;>
    simp only [osoProdVec, Sum.elim_inl, Sum.elim_inr, WithLp.prod_inner_apply,
      inner_zero_left, inner_zero_right, add_zero, zero_add,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]
  · exact orthonormal_iff_ite.mp b0.orthonormal i i'
  · exact orthonormal_iff_ite.mp b2.orthonormal j j'

/-- The product Hilbert basis of an `ℓ²` product of Hilbert spaces. -/
private def osoProdBasis (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B) :
    HilbertBasis (ι₀ ⊕ ι₂) ℝ (WithLp 2 (A × B)) :=
  HilbertBasis.mkOfOrthogonalEqBot (oso_prodVec_orthonormal b0 b2) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal'] at hx
    have h0 : ∀ i, ⟪b0 i, x.fst⟫ = 0 := by
      intro i
      have := hx _ (subset_span ⟨Sum.inl i, rfl⟩)
      simpa [osoProdVec, WithLp.prod_inner_apply, real_inner_comm] using this
    have h2 : ∀ j, ⟪b2 j, x.snd⟫ = 0 := by
      intro j
      have := hx _ (subset_span ⟨Sum.inr j, rfl⟩)
      simpa [osoProdVec, WithLp.prod_inner_apply, real_inner_comm] using this
    have e0 := oso_eq_zero_of_inner_basis b0 _ h0
    have e2 := oso_eq_zero_of_inner_basis b2 _ h2
    apply WithLp.ofLp_injective
    exact Prod.ext e0 e2)

private theorem osoProdBasis_apply (b0 : HilbertBasis ι₀ ℝ A) (b2 : HilbertBasis ι₂ ℝ B)
    (k : ι₀ ⊕ ι₂) : osoProdBasis b0 b2 k = osoProdVec b0 b2 k := by
  rw [osoProdBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end ProdHilbert

section SpectralCounting

private theorem oso_summable_nat_succ_rpow_neg_two :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    hbase.comp_injective (add_left_injective 1)
  refine hshift.congr (fun k => ?_)
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  push_cast
  ring_nf

/-- Nonnegative rates with finite sublevel sets and a polynomial counting bound
`#{rate ≤ L} ≤ K (L+1)^w` have summable weights `(1 + rate)^{-(w+2)}`. -/
theorem summable_one_add_rpow_neg_of_polynomial_count {ι : Type*}
    (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (hfinite : ∀ L : ℝ, {i | rate i ≤ L}.Finite)
    (K w : ℝ) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hcount : ∀ L : ℝ, 0 ≤ L → (Nat.card {i | rate i ≤ L} : ℝ) ≤ K * (L + 1) ^ w) :
    Summable (fun i => (1 + rate i) ^ (-(w + 2))) := by
  classical
  let s : ℕ → Set ι := fun n => {i | ⌊rate i⌋₊ = n}
  have hsub (n : ℕ) : s n ⊆ {i | rate i ≤ (n : ℝ) + 1} := by
    intro i hi
    have hb := Nat.lt_floor_add_one (rate i)
    change ⌊rate i⌋₊ = n at hi
    rw [hi] at hb
    exact hb.le
  have hfin (n : ℕ) : (s n).Finite := (hfinite _).subset (hsub n)
  have hpart : ∀ i : ι, ∃! n : ℕ, i ∈ s n := fun i => ⟨⌊rate i⌋₊, rfl, fun _ h => h.symm⟩
  have hnn (i : ι) : 0 ≤ (1 + rate i) ^ (-(w + 2)) :=
    Real.rpow_nonneg (by linarith [hrate i]) _
  apply (summable_partition hnn hpart).mpr
  refine ⟨fun n => ?_, ?_⟩
  · let : Fintype (s n) := (hfin n).fintype
    exact (hasSum_fintype _).summable
  apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => hnn _)) _
    ((oso_summable_nat_succ_rpow_neg_two).mul_left (K * 2 ^ w))
  intro n
  let : Fintype (s n) := (hfin n).fintype
  have hcard : Nat.card (s n) ≤ Nat.card {i | rate i ≤ (n : ℝ) + 1} := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (hsub n) (hfinite _)
  have hcardR : (Nat.card (s n) : ℝ) ≤ K * ((n : ℝ) + 2) ^ w := by
    have h := (show (Nat.card (s n) : ℝ) ≤
      (Nat.card {i | rate i ≤ (n : ℝ) + 1} : ℝ) by exact_mod_cast hcard).trans
        (hcount ((n : ℝ) + 1) (by positivity))
    convert h using 3
    ring
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hterm (i : s n) : (1 + rate (i : ι)) ^ (-(w + 2)) ≤ ((n : ℝ) + 1) ^ (-(w + 2)) := by
    have hf := Nat.floor_le (hrate (i : ι))
    have hi : ⌊rate (i : ι)⌋₊ = n := i.property
    rw [hi] at hf
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : s n, ((n : ℝ) + 1) ^ (-(w + 2)) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Nat.card (s n) : ℝ) * ((n : ℝ) + 1) ^ (-(w + 2)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ (K * ((n : ℝ) + 2) ^ w) * ((n : ℝ) + 1) ^ (-(w + 2)) :=
      mul_le_mul_of_nonneg_right hcardR (Real.rpow_nonneg hpos.le _)
    _ ≤ (K * (2 ^ w * ((n : ℝ) + 1) ^ w)) * ((n : ℝ) + 1) ^ (-(w + 2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← Real.mul_rpow (by norm_num) hpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hw
    _ = K * 2 ^ w * ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [show -(2 : ℝ) = w + -(w + 2) by ring, Real.rpow_add hpos]
      ring

/-- Nonnegative labels with finite sublevel sets have a gap above `0`. -/
theorem exists_gap_of_finite_sublevels {κ : Type*} (ℓ : κ → ℝ) (h0 : ∀ k, 0 ≤ ℓ k)
    (hfin : ∀ L : ℝ, {k | ℓ k ≤ L}.Finite) : ∃ c : ℝ, 0 < c ∧ ∀ k, ℓ k = 0 ∨ c ≤ ℓ k := by
  classical
  have hS : {k | ℓ k ≤ 1 ∧ 0 < ℓ k}.Finite := (hfin 1).subset (fun k hk => hk.1)
  by_cases hne : hS.toFinset.Nonempty
  · obtain ⟨k₀, hk₀, hmin⟩ := hS.toFinset.exists_min_image ℓ hne
    rw [Set.Finite.mem_toFinset] at hk₀
    refine ⟨ℓ k₀, hk₀.2, fun k => ?_⟩
    rcases (h0 k).eq_or_lt with h | h
    · exact Or.inl h.symm
    · right
      by_cases h1 : ℓ k ≤ 1
      · exact hmin k (by rw [Set.Finite.mem_toFinset]; exact ⟨h1, h⟩)
      · linarith [hk₀.1]
  · refine ⟨1, one_pos, fun k => ?_⟩
    rcases (h0 k).eq_or_lt with h | h
    · exact Or.inl h.symm
    · right
      by_contra h1
      exact hne ⟨k, by rw [Set.Finite.mem_toFinset]; exact ⟨(not_le.mp h1).le, h⟩⟩

end SpectralCounting

section EvenSpectrum
open Module Submodule Module.End
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (eigenvectorSmooth_toL2
  tensorResolventHilbertEigenbasisSigma_apply)
open IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private abbrev osoIdx2 (g : SmoothRiemannianMetric I M) : Type :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

private def osoBasis0 [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) :
    HilbertBasis (TensorEigenIdx g 0 0) ℝ (TensorL2 0 0 g) :=
  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator g 0 0)

private def osoJointBasis [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) :
    HilbertBasis (TensorEigenIdx g 0 0 ⊕ osoIdx2 g) ℝ (evenFormL2 g) :=
  osoProdBasis (osoBasis0 g) (twoFormCurvatureShiftedResolventEigenbasis g)

private def osoU [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    TensorEigenIdx g 0 0 ⊕ osoIdx2 g → DifferentialForm I M 0 × DifferentialForm I M 2 :=
  Sum.elim (fun i => (hodge3ZeroFormEigenform g i, 0))
    (fun j => (0, Real.sqrt 2 • hodge3TwoFormEigenform g o j))

private def osoEll (g : SmoothRiemannianMetric I M) :
    TensorEigenIdx g 0 0 ⊕ osoIdx2 g → ℝ :=
  Sum.elim (fun i => TensorEigenIdx.lambda i)
    (fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))

private theorem oso_hU [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : TensorEigenIdx g 0 0 ⊕ osoIdx2 g) :
    evenFormToL2 g (osoU g o k) = osoJointBasis g k := by
  rw [osoJointBasis, osoProdBasis_apply, evenFormToL2_apply]
  rcases k with i | j
  · change WithLp.toLp 2 (SmoothCcTensor.toL2 (smoothFormToTensor g (hodge3ZeroFormEigenform g i)),
      (Real.sqrt 2)⁻¹ • smoothFormToAlternatingL2 g 2 0) = WithLp.toLp 2 (osoBasis0 g i, 0)
    rw [map_zero, smul_zero, smoothFormToTensor_hodge3ZeroFormEigenform, SmoothCcTensor.toL2_apply,
      eigenvectorSmooth_toL2, osoBasis0, tensorResolventHilbertEigenbasisSigma_apply]
  · change WithLp.toLp 2 (SmoothCcTensor.toL2 (smoothFormToTensor g 0),
      (Real.sqrt 2)⁻¹ •
        smoothFormToAlternatingL2 g 2 (Real.sqrt 2 • hodge3TwoFormEigenform g o j)) =
        WithLp.toLp 2 (0, twoFormCurvatureShiftedResolventEigenbasis g j)
    rw [map_zero, map_zero, map_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      hodge3TwoFormEigenform_toL2]

private theorem oso_hsq [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : TensorEigenIdx g 0 0 ⊕ osoIdx2 g) :
    evenSignatureOperator3 g o (evenSignatureOperator3 g o (osoU g o k)) =
      osoEll g k • osoU g o k := by
  rw [evenSignatureOperator3_sq]
  rcases k with i | j
  · change (metricHodgeLaplacian3Zero g o (hodge3ZeroFormEigenform g i),
      metricHodgeLaplacian3Two g o 0) = TensorEigenIdx.lambda i • (hodge3ZeroFormEigenform g i, 0)
    rw [metricHodgeLaplacian3Zero_hodge3ZeroFormEigenform, map_zero, Prod.smul_mk, smul_zero]
  · change (metricHodgeLaplacian3Zero g o 0,
      metricHodgeLaplacian3Two g o (Real.sqrt 2 • hodge3TwoFormEigenform g o j)) =
        ((j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
          (0, Real.sqrt 2 • hodge3TwoFormEigenform g o j)
    rw [map_zero, map_smul, metricHodgeLaplacian3Two_hodge3TwoFormEigenform, Prod.smul_mk,
      smul_zero, smul_comm]

private theorem oso_ell_nonneg (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (k : TensorEigenIdx g 0 0 ⊕ osoIdx2 g) : 0 ≤ osoEll g k := by
  rcases k with i | j
  · exact tensor_lambda_nonneg i
  · exact twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o j.1.property

private theorem oso_ell_finite [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (L : ℝ) : {k | osoEll g k ≤ L}.Finite := by
  have hA : {i : TensorEigenIdx g 0 0 | TensorEigenIdx.lambda (I := I) (M := M) i ≤ L}.Finite :=
    (tensorEigenIdx_one_add_lambda_lt_finite g 0 0 (L + 2)).subset
      (fun i hi => by
        change TensorEigenIdx.lambda (I := I) (M := M) i ≤ L at hi
        change _ < (L + 2 : ℝ)
        linarith)
  have hB : {j : osoIdx2 g | (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤
      L}.Finite := by
    by_cases hL : 0 ≤ L
    · exact twoFormEigenmodes_le_finite3 g o hL
    · exact (twoFormEigenmodes_le_finite3 g o le_rfl).subset
        (fun j hj => by
          change _ ≤ (L : ℝ) at hj
          change _ ≤ (0 : ℝ)
          linarith)
  refine ((hA.image Sum.inl).union (hB.image Sum.inr)).subset ?_
  rintro (i | j) h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨j, h, rfl⟩

/-- On a closed oriented Riemannian three-manifold the two-form Hodge eigenvalues (with
multiplicity) grow polynomially: `∑ (1 + λⱼ)^{-p} < ∞` for some `p > 0`. -/
theorem summable_hodge3TwoForm_eigenvalues (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ p : ℝ, 0 < p ∧ Summable (fun j :
        Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      (1 + ((j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) ^ (-p)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨K, hK, hcountK⟩ := tensorEigen_counting_le g
  set w : ℝ := ((weylSobolevExp (E := E) : ℕ) : ℝ) with hw_def
  have hw : 0 ≤ w := by positivity
  set C : ℝ := ‖tensorL2TwoFormCurvaturePotential g‖ + 2 with hC_def
  have hC : 1 ≤ C := by rw [hC_def]; linarith [norm_nonneg (tensorL2TwoFormCurvaturePotential g)]
  have hcount2 (L : ℝ) (hL : 0 ≤ L) :
      (Nat.card {j : osoIdx2 g | (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤
        L} : ℝ) ≤ (K * C ^ w) * (L + 1) ^ w := by
    have h1 := twoFormEigenmodes_count_le_roughModeCount3 g o hL
    have h2 := hcountK (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2)
    have h3 : (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2) ^ w ≤ C ^ w * (L + 1) ^ w := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      apply Real.rpow_le_rpow (by positivity) _ hw
      nlinarith [norm_nonneg (tensorL2TwoFormCurvaturePotential g)]
    calc (Nat.card {j : osoIdx2 g | (j.1 : ℝ)⁻¹ -
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L} : ℝ)
        ≤ (Nat.card {i : TensorEigenIdx g 0 2 //
            1 + TensorEigenIdx.lambda i < L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2} : ℝ) := by
          exact_mod_cast h1
      _ ≤ K * (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2) ^ w := h2
      _ ≤ K * (C ^ w * (L + 1) ^ w) := mul_le_mul_of_nonneg_left h3 hK.le
      _ = (K * C ^ w) * (L + 1) ^ w := by ring
  have hs₂ := summable_one_add_rpow_neg_of_polynomial_count
    (fun j : osoIdx2 g => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o j.1.property)
    (fun L => by
      by_cases hL : 0 ≤ L
      · exact twoFormEigenmodes_le_finite3 g o hL
      · exact (twoFormEigenmodes_le_finite3 g o le_rfl).subset
          (fun j hj => by
            change _ ≤ (L : ℝ) at hj
            change _ ≤ (0 : ℝ)
            linarith))
    (K * C ^ w) w (by positivity) hw hcount2
  exact ⟨w + 2, by linarith, hs₂⟩

/-- On a closed oriented Riemannian three-manifold the two-form Hodge spectrum has a gap above
`0`: every eigenvalue is `0` or at least some `c > 0`. -/
theorem exists_hodge3TwoForm_eigenvalue_gap (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0 ∨
        c ≤ (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) :=
  exists_gap_of_finite_sublevels _
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o j.1.property)
    (fun L => by
      by_cases hL : 0 ≤ L
      · exact twoFormEigenmodes_le_finite3 g o hL
      · exact (twoFormEigenmodes_le_finite3 g o le_rfl).subset
          (fun j hj => by
            change _ ≤ (L : ℝ) at hj
            change _ ≤ (0 : ℝ)
            linarith))

private theorem oso_ell_summable [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ p : ℝ, 0 < p ∧ Summable (fun k => (1 + osoEll g k) ^ (-p)) := by
  obtain ⟨p₀, hp₀, hs₀⟩ := scalar_eigen_tail g
  obtain ⟨p₂, hp₂, hs₂⟩ := summable_hodge3TwoForm_eigenvalues g o
  refine ⟨max p₀ p₂, lt_max_of_lt_left hp₀, ?_⟩
  have hmono (x : ℝ) (hx : 0 ≤ x) (q : ℝ) (hq : q ≤ max p₀ p₂) :
      (1 + x) ^ (-max p₀ p₂) ≤ (1 + x) ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply Summable.sum
  · refine hs₀.of_nonneg_of_le (fun i => Real.rpow_nonneg (by
      linarith [oso_ell_nonneg g o (Sum.inl i)]) _) (fun i => ?_)
    exact hmono _ (oso_ell_nonneg g o (Sum.inl i)) p₀ (le_max_left _ _)
  · refine hs₂.of_nonneg_of_le (fun j => Real.rpow_nonneg (by
      linarith [oso_ell_nonneg g o (Sum.inr j)]) _) (fun j => ?_)
    exact hmono _ (oso_ell_nonneg g o (Sum.inr j)) p₂ (le_max_right _ _)

/-- **Spectral decomposition of the even-form odd signature operator.** On a closed oriented
Riemannian three-manifold, the `L²` space of even forms has a Hilbert basis realized by smooth
even forms `φ i` which are eigenvectors of `B` with real eigenvalues `lam i`. The spectrum has
finite multiplicities (finite sublevel sets of `|lam|`), a gap away from `0`, and polynomial
growth `∑ |lam i|^{-σ} < ∞` for some `σ > 0`: exactly the inputs of `spectralEta`. -/
theorem exists_evenSignatureOperator3_eigenbasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (evenFormL2 g))
      (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ),
      (∀ i, evenFormToL2 g (φ i) = b i) ∧
      (∀ i, evenSignatureOperator3 g o (φ i) = lam i • φ i) ∧
      (∀ L : ℝ, {i | |lam i| ≤ L}.Finite) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, lam i = 0 ∨ c ≤ |lam i|) ∧
      (∃ σ : ℝ, 0 < σ ∧ Summable fun i => |lam i| ^ (-σ)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  have hfib (μ : ℝ) : {k | osoEll g k = μ}.Finite :=
    (oso_ell_finite g o μ).subset (fun k hk => le_of_eq hk)
  obtain ⟨f, V, ν, hJV, hTV, hν⟩ := exists_hilbertBasis_eigen_of_sq_eq_diagonal
    (osoJointBasis g) (osoEll g) hfib (evenFormToL2 g) (evenFormToL2_injective g) (osoU g o)
    (oso_hU g o) (evenSignatureOperator3 g o)
    (fun u v => by
      rw [inner_evenFormToL2, inner_evenFormToL2]
      exact evenSignatureOperator3_symmetric g o u v)
    (oso_hsq g o)
  have hsq (k : TensorEigenIdx g 0 0 ⊕ osoIdx2 g) : |ν k| ^ 2 = osoEll g k := by
    rw [sq_abs, hν]
  obtain ⟨c, hc, hgap⟩ := exists_gap_of_finite_sublevels (osoEll g) (oso_ell_nonneg g o)
    (oso_ell_finite g o)
  obtain ⟨p, hp, hsum⟩ := oso_ell_summable g o
  refine ⟨_, f, V, ν, hJV, hTV, fun L => ?_, ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, fun k => ?_⟩,
    ⟨2 * p, by linarith, ?_⟩⟩
  · by_cases hL : 0 ≤ L
    · refine (oso_ell_finite g o (L ^ 2)).subset (fun k hk => ?_)
      change |ν k| ≤ L at hk
      change osoEll g k ≤ L ^ 2
      rw [← hsq k]
      exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    · refine Set.finite_empty.subset (fun k hk => ?_)
      change |ν k| ≤ L at hk
      exact absurd ((abs_nonneg _).trans hk) hL
  · rcases hgap k with h | h
    · left
      rw [← hsq k] at h
      exact abs_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
    · right
      rw [← hsq k] at h
      calc Real.sqrt c ≤ Real.sqrt (|ν k| ^ 2) := Real.sqrt_le_sqrt h
        _ = |ν k| := Real.sqrt_sq (abs_nonneg _)
  · have hc1 : (0 : ℝ) < 1 + c⁻¹ := by have := inv_pos.mpr hc; linarith
    have hC : 0 ≤ (1 + c⁻¹) ^ p := Real.rpow_nonneg hc1.le _
    refine (hsum.mul_left ((1 + c⁻¹) ^ p)).of_nonneg_of_le
      (fun k => Real.rpow_nonneg (abs_nonneg _) _) (fun k => ?_)
    rcases hgap k with h | h
    · have hz : ν k = 0 := by
        rw [← hsq k] at h
        exact abs_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
      rw [hz, abs_zero, Real.zero_rpow (by linarith)]
      exact mul_nonneg hC (Real.rpow_nonneg (by linarith [oso_ell_nonneg g o k]) _)
    · have hℓ : 0 < osoEll g k := lt_of_lt_of_le hc h
      have habs : |ν k| ^ (-(2 * p)) = (osoEll g k) ^ (-p) := by
        rw [show -(2 * p) = 2 * (-p) by ring, Real.rpow_mul (abs_nonneg _), Real.rpow_two, hsq]
      rw [habs]
      have hratio : 1 + osoEll g k ≤ (1 + c⁻¹) * osoEll g k := by
        have : 1 ≤ c⁻¹ * osoEll g k := by
          rw [← div_eq_inv_mul, le_div_iff₀ hc]
          linarith
        nlinarith
      calc (osoEll g k) ^ (-p)
          = ((1 + c⁻¹) * osoEll g k) ^ (-p) * (1 + c⁻¹) ^ p := by
            have h1 : (0 : ℝ) < 1 + c⁻¹ := hc1
            rw [Real.mul_rpow h1.le hℓ.le, mul_comm ((1 + c⁻¹) ^ (-p)) _, mul_assoc,
              ← Real.rpow_add h1, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ (1 + osoEll g k) ^ (-p) * (1 + c⁻¹) ^ p := by
            apply mul_le_mul_of_nonneg_right _ hC
            exact Real.rpow_le_rpow_of_nonpos (by linarith) hratio (by linarith)
        _ = (1 + c⁻¹) ^ p * (1 + osoEll g k) ^ (-p) := by ring

end EvenSpectrum

end IndexTheory
