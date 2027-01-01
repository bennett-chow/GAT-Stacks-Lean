/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiWeak
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Metric pairing of a differential test tensor with the actual lower block -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem bianchi_pair_second_basis {ι : Type*} [Fintype ι] (x : M)
    (A : Tensor0SSpace 2 I x) (basis : Module.Basis ι ℝ (TangentSpace I x))
    (U V : TangentSpace I x) :
    A ![U,V] = ∑ j, basis.repr V j * A ![U,basis j] := by
  classical
  have hup (W : TangentSpace I x) : Function.update ![U,0] (1 : Fin 2) W = ![U,W] := by
    ext i
    fin_cases i <;> simp
  calc
    _ = A ![U,∑ j, basis.repr V j • basis j] := by rw [basis.sum_repr]
    _ = ∑ j, A ![U,basis.repr V j • basis j] := by
      change A.toMultilinearMap ![U,∑ j, basis.repr V j • basis j] =
        ∑ j, A.toMultilinearMap ![U,basis.repr V j • basis j]
      simpa only [hup] using A.toMultilinearMap.map_update_sum Finset.univ (1 : Fin 2)
        (fun j => basis.repr V j • basis j) ![U,0]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [hup, smul_eq_mul] using
        A.map_update_smul ![U,0] (1 : Fin 2) (basis.repr V j) (basis j)

/-- A metric rank-one test tensor pairs with any covariant two-tensor by
inserting its two genuine tangent vectors, without a symmetry assumption. -/
theorem bianchi_inner0S_rank_one_components {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (A D : Tensor0SSpace 2 I x) (U V : TangentSpace I x)
    (hD : ∀ W Z : TangentSpace I x, D ![W,Z] = g.inner x U W * g.inner x V Z) :
    inner0S g x 2 D A = A ![U,V] := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hslot (W Z : TangentSpace I x) :
      (fun a : Fin 2 => if a = 0 then W else Z) = ![W,Z] := by
    ext a
    fin_cases a <;> simp
  have hc (W : TangentSpace I x) (i) : basis.repr W i = g.inner x W (basis i) := by
    have hi := coord_eq_sum_inverseMetric_mul_inner g x basis
      (fun i j => if i = j then 1 else 0) (metricInverseInBasis_of_orthonormal g basis ho)
      i W
    simpa [g.symm x (basis i) W] using hi
  have hex : A ![U,V] = ∑ i, ∑ j,
      (g.inner x U (basis i) * g.inner x V (basis j)) * A ![basis i,basis j] := by
    have hfirst := tensor02_expand A basis U V
    simp only [hslot] at hfirst
    rw [hfirst]
    apply Finset.sum_congr rfl
    intro i _
    rw [bianchi_pair_second_basis x A basis (basis i) V, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc, hc]
    ring
  rw [inner0S_identity_eq_sum g x 2 basis
    (metricInverseInBasis_of_orthonormal g basis ho), sum_fin_two_fun]
  rw [hex]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change D (fun a => basis (if a = 0 then i else j)) *
    A (fun a => basis (if a = 0 then i else j)) = _
  have hb : (fun a : Fin 2 => basis (if a = 0 then i else j)) = ![basis i,basis j] := by
    ext a
    fin_cases a <;> simp
  rw [hb, hD]

/-- The differential of the weight tensored with a test covector, in precisely
the representation used by the compact integration-by-parts theorem. -/
def bianchiDifferentialTestTensor (χ : C^∞⟮I, M; ℝ⟯)
    (T : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) : Tensor0SSpace 2 I x :=
  (covGradBundleEquiv (I := I) (M := M) 0 1 x
    ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
      (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x)))
    (unitZeroSec (I := I) x)

@[simp] theorem bianchiDifferentialTestTensor_apply
    (χ : C^∞⟮I, M; ℝ⟯) (T : Tensor0SField (I := I) (M := M) ∞ 1)
    (x : M) (U V : TangentSpace I x) :
    bianchiDifferentialTestTensor χ T x ![U,V] = mvfderiv I χ x U * T x ![V] := by
  have h := covGradBundleEquiv_apply_eval (I := I) (M := M) 0 1 x
    ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
      (unitScalarRSLiftSection (I := I) (M := M) (fun y => T y) x))
    (unitZeroSec (I := I) x) ![U,V]
  change bianchiDifferentialTestTensor χ T x ![U,V] = _ at h
  rw [h]
  simp only [ContinuousLinearMap.smulRight_apply, TensorRSSpace.smul_apply,
    unitScalarRSLiftSection_apply_unit]
  rfl

/-- The cutoff-gradient term in the actual compact weak theorem is exactly
C(grad χ,X), in the physical metric and with its correct order of slots. -/
theorem bianchi_differential_test_pairing
    (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (A : Tensor0SSpace 2 I x) :
    inner0S g x 2 (bianchiDifferentialTestTensor χ
      (partialEval0SField (metricTensorField g) X) x) A = A ![gradFun g χ x,X x] := by
  apply bianchi_inner0S_rank_one_components g x basis ho A _ (gradFun g χ x) (X x)
  intro U V
  rw [bianchiDifferentialTestTensor_apply, partialEval0SField_apply,
    tensor0S_curry_apply_cons]
  change mvfderiv I χ x U * metricTensorField g x ![X x,V] = _
  rw [metricTensorField_apply]
  rw [← inner_gradientFun g χ x U]
  rfl

end RicciFlow.VolumeDichotomy
