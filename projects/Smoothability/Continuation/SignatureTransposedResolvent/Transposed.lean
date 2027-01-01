import Continuation.SignatureSmoothRoughScale.SmoothRange
import Continuation.SignatureRoughSpectrum.Symmetry
import Continuation.SignatureScalarProduct.LaplacianProduct
import Continuation.SignatureRawLaplacian.MultilinearLaplacian
import Continuation.SignatureInducedConnection.Multilinear
import Continuation.SignatureTensorFibers.ModelDimension

/-! # The rough resolvent tested against smooth scalar multiples of covariant fields -/

noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

-- The linearity checks use the original mixed-fiber evaluations of
-- SignatureTensorL2/SmoothForms.lean:21–42, now for unrestricted covariant fields.
/-- A smooth ordered covariant field as an original compactly supported mixed tensor.
The conversion uses the existing zero-contravariant-slot identification. -/
def smoothCovariantFieldToTensor (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Tensor0SField ∞ k (I := I) (M := M) →ₗ[ℝ] SmoothCcTensor g 0 k where
  toFun A := ⟨MixedSection.fromMultilinearSection ∞ A, HasCompactSupport.of_compactSpace _⟩
  map_add' α β := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    ext D v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) •
        ((α x) v + (β x) v) =
      (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (α x) v +
        (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (β x) v
    exact smul_add _ _ _
  map_smul' c α := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    ext D v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (c • (α x) v) =
      c • ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (α x) v)
    exact smul_comm _ _ _

-- These two proofs specialize SignatureSmoothRoughScale/SmoothRange.lean:27–66.
-- The public existence theorem in that module hides the actual test forcing.
omit [BoundarylessManifold I M] in
private theorem smooth_pair_integral (g : SmoothRiemannianMetric I M) {k : ℕ}
    (S T : SmoothCcTensor g 0 k) :
    ⟪(S : TensorL2 0 k g), (T : TensorL2 0 k g)⟫ =
      ∫ x, inner0S g x k (MixedSection.toMultilinearSection ∞ S.toSection x)
        (MixedSection.toMultilinearSection ∞ T.toSection x) ∂riemannianVolumeMeasure I M g := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def, tensorL2Inner]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    tensorInnerPointwise_zero_upper_eq_inner0S g k x (S.toSection x) (T.toSection x)

private theorem smooth_rough_test_pair (g : SmoothRiemannianMetric I M) {k : ℕ}
    (S : SmoothCcTensorH1 g 0 k) (w : TensorH1Compl g 0 k) :
    let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
    ⟪(S : TensorH1Compl g 0 k), w⟫ =
      ⟪SmoothCcTensor.toL2 (S.toCcTensor - smoothCovariantFieldToTensor g k (roughLap0SField g A)),
        TensorH1ComplToTensorL2 g 0 k w⟫ := by
  let A := MixedSection.toMultilinearSection ∞ S.toCcTensor.toSection
  let R : SmoothCcTensor g 0 k :=
    ⟨MixedSection.fromMultilinearSection ∞ (roughLap0SField g A),
      HasCompactSupport.of_compactSpace _⟩
  change ⟪(S : TensorH1Compl g 0 k), w⟫ =
    ⟪SmoothCcTensor.toL2 (S.toCcTensor - R), TensorH1ComplToTensorL2 g 0 k w⟫
  rw [map_sub, SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply]
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner continuous_id)
            (continuous_const.inner (TensorH1ComplToTensorL2 g 0 k).continuous)
  | ih T =>
    rw [← smoothToTensorH1Compl_apply g 0 k T, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
      smoothToTensorH1Compl_apply, UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def,
      tensorH1Inner_def, inner_sub_left, smooth_pair_integral g R T.toCcTensor,
      UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
    let B := MixedSection.toMultilinearSection ∞ T.toCcTensor.toSection
    have he : (∫ x, tensorCovDerivPointwiseInner g 0 k S.toCcTensor T.toCcTensor x
        ∂riemannianVolumeMeasure I M g) =
        ∫ x, inner0S g x (k+1) (metricNabla0S g A x) (metricNabla0S g B x)
          ∂riemannianVolumeMeasure I M g :=
      integral_congr_ae (Filter.Eventually.of_forall
        (tensorCovDerivPointwiseInner_eq_inner0S_metricNabla0S g k S.toCcTensor T.toCcTensor))
    have hR : MixedSection.toMultilinearSection ∞ R.toSection = roughLap0SField g A :=
      MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
    rw [he, integral_inner0S_metricNabla0S_eq_neg g A B, hR, sub_eq_add_neg]
    rfl

/-- The actual rough resolvent sends the smooth forcing `A − ΔA` to the original
smooth ordered field `A` in the ambient L² completion. -/
theorem tensorResolventL2_smooth_sub_roughLap (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : Tensor0SField ∞ k (I := I) (M := M)) :
    tensorResolventL2 g 0 k
        (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (A - roughLap0SField g A))) =
      SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k A) := by
  let S := smoothCovariantFieldToTensor g k A
  let v : SmoothCcTensorH1 g 0 k := ⟨S⟩
  have hA : MixedSection.toMultilinearSection ∞ v.toCcTensor.toSection = A :=
    MixedSection.toMultilinearSection_fromMultilinearSection ∞ A
  let P := smoothCovariantFieldToTensor g k (A - roughLap0SField g A)
  have hp (w : TensorH1Compl g 0 k) : ⟪(v : TensorH1Compl g 0 k), w⟫ =
      ⟪SmoothCcTensor.toL2 P, TensorH1ComplToTensorL2 g 0 k w⟫ := by
    have h := smooth_rough_test_pair g v w
    change ⟪(v : TensorH1Compl g 0 k), w⟫ =
      ⟪SmoothCcTensor.toL2 (S - smoothCovariantFieldToTensor g k
        (roughLap0SField g (MixedSection.toMultilinearSection ∞ v.toCcTensor.toSection))),
        TensorH1ComplToTensorL2 g 0 k w⟫ at h
    rw [hA] at h
    simpa only [P, _root_.map_sub] using h
  have hv : tensorResolvent g 0 k (SmoothCcTensor.toL2 P) = (v : TensorH1Compl g 0 k) := by
    apply ext_inner_right ℝ
    intro w
    rw [tensorResolvent_inner_eq_lpFunctional, hp w, real_inner_comm]
  change tensorResolventL2 g 0 k (SmoothCcTensor.toL2 P) = SmoothCcTensor.toL2 S
  rw [tensorResolventL2_apply, hv, ← smoothToTensorH1Compl_apply g 0 k v,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  rfl

/-- The original weak solution satisfies the transposed rough equation against each
smooth ordered tensor, with the negative trace-Laplacian sign from the native Green law. -/
theorem tensorResolventL2_inner_smooth_covariant_test (g : SmoothRiemannianMetric I M)
    {k : ℕ} (f : TensorL2 0 k g) (A : Tensor0SField ∞ k (I := I) (M := M)) :
    ⟪tensorResolventL2 g 0 k f,
      SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (A - roughLap0SField g A))⟫ =
    ⟪f, SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k A)⟫ := by
  rw [tensorResolventL2_symm, tensorResolventL2_smooth_sub_roughLap]

/-- The smooth test forcing occurring in the actual rough equation for `ψ B`. -/
def roughScalarTestForcing (g : SmoothRiemannianMetric I M) {k : ℕ}
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (B : Tensor0SField ∞ k (I := I) (M := M)) : Tensor0SField ∞ k (I := I) (M := M) :=
  let A := tensor0SFieldSmulByFun ∞ ψ hψ B
  A - roughLap0SField g A

omit [CompactSpace M] [BoundarylessManifold I M] in
/-- The forcing contains the actual derivative of the test tensor along the scalar
gradient, with coefficient minus two, and the two scalar and tensor Laplacian terms. -/
theorem roughScalarTestForcing_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (B : Tensor0SField ∞ k (I := I) (M := M)) (x : M) (tail : Fin k → TangentSpace I x) :
    (roughScalarTestForcing g ψ hψ B x) tail =
      (ψ x - laplacian (LeviCivita g) g ψ x) * (B x) tail -
        2 * (((LeviCivita g).multilinear k) (fun y => B y) x (gradientFun g ψ x)) tail -
        ψ x * (roughLap0SField g B x) tail := by
  let F := Tensor0SModel k ℝ E
  let V : M → Type _ := Tensor0SSpace k I
  let : FiniteDimensional ℝ F := Tensor.Multilinear.continuousMultilinearMap_finiteDimensional k
  let σ : ∀ y, V y := fun y => B y
  let A := tensor0SFieldSmulByFun ∞ ψ hψ B
  let cov := (LeviCivita g).multilinear k
  have hψx : ContMDiffAt I 𝓘(ℝ) 2 ψ x :=
    hψ.contMDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => TotalSpace.mk' F (E := V) y (σ y)) x :=
    B.contMDiff.contMDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hprod := @rawBundleConnLap_smul_gradientFun E _ _ _ H _ I M _ _ _ _ F
    (instNormedAddCommGroupTensor0SModel k) (tensor0SModelNormedSpace k) _ V
    (tensor0SBundleTopology (I := I) (M := M) k)
    (fun y => tensor0SSpaceNormedAddCommGroup (I := I) k y)
    (fun y => tensor0SSpaceNormedSpace (I := I) k y)
    (tensor0SBundleFiber (I := I) (M := M) k) (tensor0SBundle_vector (I := I) (M := M) k)
    (tensor0SBundle_smooth (I := I) (M := M) ∞ k) g cov
    (CovariantDerivative.multilinear_contMDiff (LeviCivita g) k) ψ σ x hψx hσ
  have hp := congrArg (fun T : V x => T tail) hprod
  change (rawBundleConnLap g cov (fun y => A y) x) tail =
    ψ x * (rawBundleConnLap g cov (fun y => B y) x) tail +
      2 * (cov σ x (gradientFun g ψ x)) tail +
      laplacian (LeviCivita g) g ψ x * (B x) tail at hp
  rw [rawBundleConnLap_multilinear_eq_roughLap0SField g A x,
    rawBundleConnLap_multilinear_eq_roughLap0SField g B x] at hp
  change ψ x * (B x) tail - (roughLap0SField g A x) tail =
    (ψ x - laplacian (LeviCivita g) g ψ x) * (B x) tail -
      2 * (cov σ x (gradientFun g ψ x)) tail -
      ψ x * (roughLap0SField g B x) tail
  have alg (u a b c d e : ℝ) (hh : u = a * b + 2 * c + d * e) :
      a * e - u = (a - d) * e - 2 * c - a * b := by rw [hh]; ring
  exact alg ((roughLap0SField g A x) tail) (ψ x) ((roughLap0SField g B x) tail)
    ((cov σ x (gradientFun g ψ x)) tail) (laplacian (LeviCivita g) g ψ x) ((B x) tail) hp

/-- The transposed test identity for arbitrary native L² data and the smooth forcing
computed by `roughScalarTestForcing_apply` on the original covariant bundle. -/
theorem tensorResolventL2_inner_scalar_test (g : SmoothRiemannianMetric I M)
    {k : ℕ} (f : TensorL2 0 k g) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (B : Tensor0SField ∞ k (I := I) (M := M)) :
    ⟪tensorResolventL2 g 0 k f,
      SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (roughScalarTestForcing g ψ hψ B))⟫ =
    ⟪f, SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (tensor0SFieldSmulByFun ∞ ψ hψ B))⟫ :=
  tensorResolventL2_inner_smooth_covariant_test g f (tensor0SFieldSmulByFun ∞ ψ hψ B)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
