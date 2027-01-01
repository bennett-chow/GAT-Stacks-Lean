import Continuation.SignatureSecondOrderGreen.Green
import Continuation.SignatureAlternatingH1.Projection
import Continuation.SignatureTensorL2.TwoFormNorm

/-! Agreement of the original mixed and covariant tensor energy pairings. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.TensorRSNabla DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped ContDiff Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (k : ℕ) (x : M) : Module ℝ (Tensor0SSpace k I x) :=
  tensor0SSpaceModule k x

namespace DifferentialGeometry.TensorMetric

private theorem inner_cast (g : SmoothRiemannianMetric I M) (x : M) {a b : ℕ} (h : a = b)
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin b => E) ℝ) :
    covariantTensorInnerPointwise a g x
        (A.domDomCongr (finCongr h.symm)) (B.domDomCongr (finCongr h.symm)) =
      covariantTensorInnerPointwise b g x A B := by
  subst a
  simpa only [finCongr_refl] using
    tensorInnerPointwise_0s_domDomCongr g x b (Equiv.refl (Fin b)) A B

omit [FiniteDimensional ℝ E] in
private theorem separable_zero (g : SmoothRiemannianMetric I M) (x : M) (w : Fin 0 → E) :
    separableFormAt g x 0 w =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
  ext v
  rw [separableFormAt_apply]
  simp

private theorem lower_unit (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (A : TensorRSSpace 0 k I x) :
    lowerAllUpperIndices g 0 k x (TensorRSSpace.toModel A) =
      (Tensor0SSpace.toModel (A (unitTensor (I := I) x))).domDomCongr
        (finCongr (Nat.zero_add k).symm) := by
  ext u
  rw [lowerAllUpperIndices_apply, separable_zero, unitTensor,
    ← TensorRSSpace.toModel_apply_toModel, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext j
  congr 1
  exact (Fin.ext (by simp)).symm

/-- The original mixed tensor metric in zero upper degree is the ordered covariant metric
after evaluating the scalar input on its canonical unit. -/
theorem tensorInnerPointwise_zero_upper_eq_inner0S
    (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M) (A B : TensorRSSpace 0 k I x) :
    tensorInnerPointwise g 0 k x (TensorRSSpace.toModel A) (TensorRSSpace.toModel B) =
      inner0S g x k (A (unitTensor (I := I) x)) (B (unitTensor (I := I) x)) := by
  rw [tensorInnerPointwise, lower_unit, lower_unit, inner_cast g x (Nat.zero_add k)]
  exact covariantTensorInnerPointwise_toModel_eq_inner0S g x k _ _

end DifferentialGeometry.TensorMetric

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable [T2Space M]
private local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
  ⟨metricCov_smooth g isOpen_univ⟩

private theorem covDeriv_unit (g : SmoothRiemannianMetric I M) (k : ℕ)
    (S : SmoothCcTensor g 0 k) (x : M) (v : E) :
    (tensorCovDerivAt g 0 k S x v) (unitTensor (I := I) x) =
      (LeviCivita g).multilinear k (MixedSection.toMultilinearSection ∞ S.toSection) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :=
  tensorRSCovariantDerivative_apply_unitZero (LeviCivita g) k S.toSection x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)

/-- The mixed Sobolev derivative pairing equals the ordered tensor metric on the actual
covariant derivatives. The identity holds for arbitrary smooth compactly supported inputs. -/
theorem tensorCovDerivPointwiseInner_eq_inner0S_metricNabla0S
    (g : SmoothRiemannianMetric I M) (k : ℕ) (S T : SmoothCcTensor g 0 k) (x : M) :
    tensorCovDerivPointwiseInner g 0 k S T x =
      inner0S g x (k + 1)
        (metricNabla0S g (MixedSection.toMultilinearSection ∞ S.toSection) x)
        (metricNabla0S g (MixedSection.toMultilinearSection ∞ T.toSection) x) := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hb (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let f := b.map e.toLinearEquiv
  have hf (i : Fin (Module.finrank ℝ E)) : e.symm (f i) = b i := by
    change e.symm (e (b i)) = b i
    exact e.symm_apply_apply _
  have ho (i j : Fin (Module.finrank ℝ E)) :
      modelInnerAt g x (f i) (f j) = if i = j then 1 else 0 := by
    change g.inner x (e.symm (f i)) (e.symm (f j)) = _
    rw [hf, hf, hb]
  rw [tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum g 0 k S T x f ho,
    inner0S_eq_sum_curryLeft_orthonormal g x k b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorInnerPointwise_zero_upper_eq_inner0S, covDeriv_unit, covDeriv_unit]
  have hs (U : SmoothCcTensor g 0 k) :
      Bundle.continuousMultilinearMap.curryLeftEquiv (𝕜 := ℝ) (F := E)
          (E := TangentSpace I) k x
          (metricNabla0S g (MixedSection.toMultilinearSection ∞ U.toSection) x) =
        (LeviCivita g).multilinear k
          (fun y => MixedSection.toMultilinearSection ∞ U.toSection y) x :=
    totalNabla0S_curryLeft_eq_multilinear k (LeviCivita g) _
      (totalNabla0S_regularity k (metricCov g) (metricCov_smooth g) _) x
  erw [hs, hs, hf]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
