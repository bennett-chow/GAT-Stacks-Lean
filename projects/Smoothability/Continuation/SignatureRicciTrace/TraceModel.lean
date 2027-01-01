import Continuation.SignatureTwoFormCoordinates.ContinuousDualBasis
import Continuation.SignatureRicciTrace.ModelProduct
import Continuation.SignatureMixedCurvature.BundleBasis

/-! Original tensor trace, basis independence and change-of-frame naturality. -/

namespace DifferentialGeometry
namespace Tensor0SBundle
noncomputable section


open Bundle Set IsManifold ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

noncomputable def modelInteriorProduct (s : ℕ) (v : E) :
    Tensor0SModel (s + 1) 𝕜 E →L[𝕜] Tensor0SModel s 𝕜 E :=
  (ContinuousLinearMap.apply 𝕜
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜) v).comp
    (continuousMultilinearCurryLeftEquiv 𝕜
      (fun _ : Fin (s + 1) => E) 𝕜).toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def modelInteriorBilinear (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (s : ℕ) :
    E →L[𝕜] (Tensor0SModel (s + 1) 𝕜 E →L[𝕜] Tensor0SModel s 𝕜 E) :=
  ContinuousLinearMap.flip
    (continuousMultilinearCurryLeftEquiv 𝕜
      (fun _ : Fin (s + 1) => E) 𝕜).toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace 𝕜] in
theorem model_interior_bilinear_apply (s : ℕ) (v : E) (T : Tensor0SModel (s + 1) 𝕜 E) :
    modelInteriorBilinear 𝕜 E s v T = modelInteriorProduct s v T := rfl

noncomputable def interiorProduct (s : ℕ) (x : M)
    (v : TangentSpace I x) :
    Tensor0SSpace (s + 1) I x →L[𝕜] Tensor0SSpace s I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => TangentSpace I x) 𝕜) v).comp
      (((continuousMultilinearCurryLeftEquiv 𝕜
        (fun _ : Fin (s + 1) => TangentSpace I x)
        𝕜).toContinuousLinearEquiv.toContinuousLinearMap).comp
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (s + 1) x).toContinuousLinearMap))

omit [CompleteSpace 𝕜] in
theorem interior_product_apply (s : ℕ) (x : M) (v : TangentSpace I x)
    (T : Tensor0SSpace (s + 1) I x) (w : Fin s → TangentSpace I x) :
    interiorProduct s x v T w = T (Fin.cons v w) := by
  rfl

noncomputable def modelTensorWithCovector (r : ℕ) (α : Tensor0SModel 1 𝕜 E) :
    Tensor0SModel r 𝕜 E →L[𝕜] Tensor0SModel (r + 1) 𝕜 E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β => Bundle.continuousMultilinearMap.modelProduct r 1 β α
      map_add' := fun β₁ β₂ => by
        ext v
        simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
          add_apply, add_mul]
      map_smul' := fun c β => by
        ext v
        simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
          smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

noncomputable def modelTensorWithCovectorFirst (r : ℕ) (α : Tensor0SModel 1 𝕜 E) :
    Tensor0SModel r 𝕜 E →L[𝕜] Tensor0SModel (1 + r) 𝕜 E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β => Bundle.continuousMultilinearMap.modelProduct 1 r α β
      map_add' := fun β₁ β₂ => by
        ext v
        simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
          add_apply, mul_add]
      map_smul' := fun c β => by
        ext v
        simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
          smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

noncomputable def modelTensorWithCovectorFirstBilinear (r : ℕ) :
    Tensor0SModel 1 𝕜 E →L[𝕜]
      (Tensor0SModel r 𝕜 E →L[𝕜] Tensor0SModel (1 + r) 𝕜 E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α =>
        LinearMap.toContinuousLinearMap
          { toFun := fun β => Bundle.continuousMultilinearMap.modelProduct 1 r α β
            map_add' := fun β₁ β₂ => by
              ext v
              simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
                add_apply, mul_add]
            map_smul' := fun c β => by
              ext v
              simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
                smul_apply, smul_eq_mul, RingHom.id_apply]
              ring }
      map_add' := fun α₁ α₂ => by
        ext β v
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Bundle.continuousMultilinearMap.modelProduct_apply,
          add_apply, add_apply, add_mul]
      map_smul' := fun c α => by
        ext β v
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Bundle.continuousMultilinearMap.modelProduct_apply,
          smul_apply, smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }

theorem model_tensorWithCovector_first_bilinear_apply (r : ℕ)
    (α : Tensor0SModel 1 𝕜 E) (β : Tensor0SModel r 𝕜 E) :
    modelTensorWithCovectorFirstBilinear (𝕜 := 𝕜) (E := E) r α β =
      modelTensorWithCovectorFirst r α β := rfl

noncomputable def modelContractCovariantBilinear (r s : ℕ) :
    E →L[𝕜] (TensorRSModel r (s + 1) 𝕜 E →L[𝕜] TensorRSModel r s 𝕜 E) :=
  (ContinuousLinearMap.compL 𝕜
      (Tensor0SModel r 𝕜 E)
      (Tensor0SModel (s + 1) 𝕜 E)
      (Tensor0SModel s 𝕜 E)).comp
    (modelInteriorBilinear 𝕜 E s)

omit [CompleteSpace 𝕜] in
theorem model_contract_covariant_bilinear_apply (r s : ℕ) (v : E)
    (T : TensorRSModel r (s + 1) 𝕜 E) :
    modelContractCovariantBilinear (𝕜 := 𝕜) (E := E) r s v T =
      (modelInteriorProduct s v).comp T := rfl

noncomputable def modelContractContravariantFirstBilinear (r s : ℕ) :
    Tensor0SModel 1 𝕜 E →L[𝕜]
      (TensorRSModel (1 + r) s 𝕜 E →L[𝕜] TensorRSModel r s 𝕜 E) :=
  (ContinuousLinearMap.compL 𝕜
        (Tensor0SModel r 𝕜 E) (Tensor0SModel (1 + r) 𝕜 E) (Tensor0SModel s 𝕜 E)).flip.comp
    (modelTensorWithCovectorFirstBilinear (𝕜 := 𝕜) (E := E) r)

theorem model_contract_contravariant_first_bilinear_apply (r s : ℕ)
    (α : Tensor0SModel 1 𝕜 E) (T : TensorRSModel (1 + r) s 𝕜 E) :
    modelContractContravariantFirstBilinear (𝕜 := 𝕜) (E := E) r s α T =
      T.comp (modelTensorWithCovectorFirst r α) := rfl

noncomputable def modelCovectorOfCLM :
    (E →L[𝕜] 𝕜) →L[𝕜] Tensor0SModel 1 𝕜 E :=
  (continuousMultilinearCurryFin1 𝕜 E 𝕜).symm.toContinuousLinearMap

@[simp]
theorem model_covectorOfCLM_apply (α : E →L[𝕜] 𝕜) (v : Fin 1 → E) :
    modelCovectorOfCLM (𝕜 := 𝕜) (E := E) α v = α (v 0) := by
  change ((continuousMultilinearCurryFin1 𝕜 E 𝕜).symm α) v = α (v 0)
  rfl

noncomputable def modelContractTrace (r s : ℕ) :
    TensorRSModel (1 + r) (s + 1) 𝕜 E →L[𝕜] TensorRSModel r s 𝕜 E :=
  let d := Module.finrank 𝕜 E
  let B : Module.Basis (Fin d) 𝕜 E := Module.finBasis 𝕜 E
  let b : Module.Basis (Fin d) 𝕜 (E →L[𝕜] 𝕜) := B.cDualBasis
  ∑ i : Fin d,
    (modelContractCovariantBilinear (𝕜 := 𝕜) (E := E) r s (B i)).comp
      (modelContractContravariantFirstBilinear
        (𝕜 := 𝕜) (E := E) r (s + 1)
        (modelCovectorOfCLM (𝕜 := 𝕜) (E := E) (b i)))

theorem model_contract_trace_apply (r s : ℕ)
    (T : TensorRSModel (1 + r) (s + 1) 𝕜 E) :
    modelContractTrace (𝕜 := 𝕜) (E := E) r s T =
      ∑ i : Fin (Module.finrank 𝕜 E),
        (modelContractCovariantBilinear
          (𝕜 := 𝕜) (E := E) r s
          ((Module.finBasis 𝕜 E) i))
          ((modelContractContravariantFirstBilinear
            (𝕜 := 𝕜) (E := E) r (s + 1)
            (modelCovectorOfCLM (𝕜 := 𝕜) (E := E)
              ((Module.finBasis 𝕜 E).cDualBasis i))) T) := by
  simp [modelContractTrace]

private theorem trace_bilinear_change_frame_coord
    (L K : E →L[𝕜] E) (hKL : ∀ z, K (L z) = z)
    (F : (E →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] 𝕜) :
    (∑ i : Fin (Module.finrank 𝕜 E),
        F ((LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 E).coord i)).comp L)
          (K ((Module.finBasis 𝕜 E) i))) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        F (LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 E).coord i))
          ((Module.finBasis 𝕜 E) i) := by
  let d := Module.finrank 𝕜 E
  let b : Module.Basis (Fin d) 𝕜 E := Module.finBasis 𝕜 E
  change (∑ i : Fin d, F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L)
      (K (b i))) =
    ∑ i : Fin d, F (LinearMap.toContinuousLinearMap (b.coord i)) (b i)
  have h_cov : ∀ j : Fin d,
      (∑ i : Fin d, (b.coord j (K (b i))) •
          ((LinearMap.toContinuousLinearMap (b.coord i)).comp L)) =
        LinearMap.toContinuousLinearMap (b.coord j) := by
    intro j
    ext z
    calc
      (∑ i : Fin d, (b.coord j (K (b i))) •
          ((LinearMap.toContinuousLinearMap (b.coord i)).comp L)) z
          = ∑ i : Fin d, b.coord j (K (b i)) * b.coord i (L z) := by
              simp [smul_eq_mul]
      _ = b.coord j (∑ i : Fin d, b.coord i (L z) • K (b i)) := by
              symm
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
              simp [smul_eq_mul, mul_comm]
      _ = b.coord j (K (∑ i : Fin d, b.coord i (L z) • b i)) := by
              congr 1
              symm
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
      _ = b.coord j (K (L z)) := by
              rw [show (∑ i : Fin d, b.coord i (L z) • b i) = L z from b.sum_repr (L z)]
      _ = b.coord j z := by rw [hKL z]
      _ = (LinearMap.toContinuousLinearMap (b.coord j)) z := rfl
  calc
    (∑ i : Fin d, F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L) (K (b i)))
        = ∑ i : Fin d, ∑ j : Fin d,
            (b.coord j (K (b i))) •
              F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L) (b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L) (K (b i))
                = F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L)
                    (∑ j : Fin d, b.coord j (K (b i)) • b j) := by
                  rw [show (∑ j : Fin d, b.coord j (K (b i)) • b j) = K (b i) from
                    b.sum_repr (K (b i))]
            _ = ∑ j : Fin d, (b.coord j (K (b i))) •
                    F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L) (b j) := by
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [map_smul]
    _ = ∑ j : Fin d, ∑ i : Fin d,
            (b.coord j (K (b i))) •
              F ((LinearMap.toContinuousLinearMap (b.coord i)).comp L) (b j) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin d, F
            (∑ i : Fin d, (b.coord j (K (b i))) •
              ((LinearMap.toContinuousLinearMap (b.coord i)).comp L)) (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum]
          simp [map_smul]
    _ = ∑ j : Fin d, F (LinearMap.toContinuousLinearMap (b.coord j)) (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_cov j]

private theorem trace_bilinear_change_frame_cdual
    (L K : E →L[𝕜] E) (hKL : ∀ z, K (L z) = z)
    (F : (E →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] 𝕜) :
    (∑ i : Fin (Module.finrank 𝕜 E),
        F (((Module.finBasis 𝕜 E).cDualBasis i).comp L)
          (K ((Module.finBasis 𝕜 E) i))) =
      ∑ i : Fin (Module.finrank 𝕜 E),
        F ((Module.finBasis 𝕜 E).cDualBasis i)
          ((Module.finBasis 𝕜 E) i) := by
  simpa [Module.Basis.cDualBasis, Module.Basis.coe_dualBasis]
    using trace_bilinear_change_frame_coord (𝕜 := 𝕜) (E := E) L K hKL F

private noncomputable def model_trace_pairing_first (r s : ℕ)
    (T : TensorRSModel (1 + r) (s + 1) 𝕜 E)
    (β : Tensor0SModel r 𝕜 E) (tail : Fin s → E) :
    (E →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] 𝕜 :=
  let covToTensor : (E →L[𝕜] 𝕜) →L[𝕜] Tensor0SModel (1 + r) 𝕜 E :=
    ((ContinuousLinearMap.apply 𝕜 (Tensor0SModel (1 + r) 𝕜 E) β).comp
      ((modelTensorWithCovectorFirstBilinear (𝕜 := 𝕜) (E := E) r).comp
        (modelCovectorOfCLM (𝕜 := 𝕜) (E := E))))
  let covToOutput : (E →L[𝕜] 𝕜) →L[𝕜] Tensor0SModel (s + 1) 𝕜 E :=
    T.comp covToTensor
  let evalTail : Tensor0SModel s 𝕜 E →L[𝕜] 𝕜 :=
    ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin s => E) 𝕜 tail
  let curry :
      Tensor0SModel (s + 1) 𝕜 E →L[𝕜] E →L[𝕜] Tensor0SModel s 𝕜 E :=
    (continuousMultilinearCurryLeftEquiv 𝕜
      (fun _ : Fin (s + 1) => E) 𝕜).toContinuousLinearEquiv.toContinuousLinearMap
  let outputToPair : Tensor0SModel (s + 1) 𝕜 E →L[𝕜] E →L[𝕜] 𝕜 :=
    ((ContinuousLinearMap.compL 𝕜 E (Tensor0SModel s 𝕜 E) 𝕜) evalTail).comp curry
  outputToPair.comp covToOutput

private theorem model_trace_pairing_first_apply (r s : ℕ)
    (T : TensorRSModel (1 + r) (s + 1) 𝕜 E)
    (β : Tensor0SModel r 𝕜 E) (tail : Fin s → E)
    (α : E →L[𝕜] 𝕜) (X : E) :
    model_trace_pairing_first (𝕜 := 𝕜) (E := E) r s T β tail α X =
      (modelInteriorProduct s X
        (T (modelTensorWithCovectorFirst r
          (modelCovectorOfCLM (𝕜 := 𝕜) (E := E) α) β))) tail := by
  simp [model_trace_pairing_first, model_tensorWithCovector_first_bilinear_apply,
    modelInteriorProduct]

private theorem trace_bilinear_basis_coord
    {Idx : Type*} [Fintype Idx]
    (basis : Module.Basis Idx 𝕜 E)
    (F : (E →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] 𝕜) :
    (∑ i : Idx,
        F (LinearMap.toContinuousLinearMap (basis.coord i)) (basis i)) =
      ∑ j : Fin (Module.finrank 𝕜 E),
        F (LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 E).coord j))
          ((Module.finBasis 𝕜 E) j) := by
  let d := Module.finrank 𝕜 E
  let b : Module.Basis (Fin d) 𝕜 E := Module.finBasis 𝕜 E
  change (∑ i : Idx,
      F (LinearMap.toContinuousLinearMap (basis.coord i)) (basis i)) =
    ∑ j : Fin d, F (LinearMap.toContinuousLinearMap (b.coord j)) (b j)
  have h_cov : ∀ j : Fin d,
      (∑ i : Idx, (b.coord j (basis i)) •
          LinearMap.toContinuousLinearMap (basis.coord i)) =
        LinearMap.toContinuousLinearMap (b.coord j) := by
    intro j
    ext z
    calc
      (∑ i : Idx, (b.coord j (basis i)) •
          LinearMap.toContinuousLinearMap (basis.coord i)) z
          = ∑ i : Idx, b.coord j (basis i) * basis.coord i z := by
              simp [smul_eq_mul]
      _ = b.coord j (∑ i : Idx, basis.coord i z • basis i) := by
              symm
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
              simp [smul_eq_mul, mul_comm]
      _ = b.coord j z := by
              rw [show (∑ i : Idx, basis.coord i z • basis i) = z from basis.sum_repr z]
      _ = (LinearMap.toContinuousLinearMap (b.coord j)) z := rfl
  calc
    (∑ i : Idx, F (LinearMap.toContinuousLinearMap (basis.coord i)) (basis i))
        = ∑ i : Idx, ∑ j : Fin d,
            (b.coord j (basis i)) •
              F (LinearMap.toContinuousLinearMap (basis.coord i)) (b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            F (LinearMap.toContinuousLinearMap (basis.coord i)) (basis i)
                = F (LinearMap.toContinuousLinearMap (basis.coord i))
                    (∑ j : Fin d, b.coord j (basis i) • b j) := by
                  rw [show (∑ j : Fin d, b.coord j (basis i) • b j) = basis i from
                    b.sum_repr (basis i)]
            _ = ∑ j : Fin d, (b.coord j (basis i)) •
                    F (LinearMap.toContinuousLinearMap (basis.coord i)) (b j) := by
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [map_smul]
    _ = ∑ j : Fin d, ∑ i : Idx,
            (b.coord j (basis i)) •
              F (LinearMap.toContinuousLinearMap (basis.coord i)) (b j) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin d, F
            (∑ i : Idx, (b.coord j (basis i)) •
              LinearMap.toContinuousLinearMap (basis.coord i)) (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum]
          simp [map_smul]
    _ = ∑ j : Fin d, F (LinearMap.toContinuousLinearMap (b.coord j)) (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_cov j]

theorem model_contract_trace_apply_basis
    {Idx : Type*} [Fintype Idx]
    (basis : Module.Basis Idx 𝕜 E) (r s : ℕ)
    (T : TensorRSModel (1 + r) (s + 1) 𝕜 E)
    (β : Tensor0SModel r 𝕜 E) (tail : Fin s → E) :
    (modelContractTrace (𝕜 := 𝕜) (E := E) r s T β) tail =
      ∑ i : Idx,
        (modelInteriorProduct s (basis i)
          (T (modelTensorWithCovectorFirst r
            (modelCovectorOfCLM (𝕜 := 𝕜) (E := E)
              (LinearMap.toContinuousLinearMap (basis.coord i))) β))) tail := by
  rw [model_contract_trace_apply]
  rw [sum_apply]
  rw [sum_apply]
  symm
  calc
    (∑ i : Idx,
        (modelInteriorProduct s (basis i)
          (T (modelTensorWithCovectorFirst r
            (modelCovectorOfCLM (𝕜 := 𝕜) (E := E)
              (LinearMap.toContinuousLinearMap (basis.coord i))) β))) tail)
        = ∑ i : Idx,
            model_trace_pairing_first (𝕜 := 𝕜) (E := E) r s T β tail
              (LinearMap.toContinuousLinearMap (basis.coord i)) (basis i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [model_trace_pairing_first_apply]
    _ = ∑ j : Fin (Module.finrank 𝕜 E),
          model_trace_pairing_first (𝕜 := 𝕜) (E := E) r s T β tail
            (LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 E).coord j))
            ((Module.finBasis 𝕜 E) j) := by
          exact trace_bilinear_basis_coord (𝕜 := 𝕜) (E := E) basis
            (model_trace_pairing_first (𝕜 := 𝕜) (E := E) r s T β tail)
    _ = ∑ j : Fin (Module.finrank 𝕜 E),
          (modelContractCovariantBilinear
            (𝕜 := 𝕜) (E := E) r s
            ((Module.finBasis 𝕜 E) j))
            ((modelContractContravariantFirstBilinear
              (𝕜 := 𝕜) (E := E) r (s + 1)
              (modelCovectorOfCLM (𝕜 := 𝕜) (E := E)
                ((Module.finBasis 𝕜 E).cDualBasis j))) T) β tail := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [model_trace_pairing_first_apply]
          rw [model_contract_covariant_bilinear_apply]
          rw [model_contract_contravariant_first_bilinear_apply]
          simp [Module.Basis.cDualBasis, Module.Basis.coe_dualBasis]

noncomputable def modelCovariantChange (k : ℕ) (L : E →L[𝕜] E) :
    Tensor0SModel k 𝕜 E →L[𝕜] Tensor0SModel k 𝕜 E :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)

omit [CompleteSpace 𝕜] in
@[simp]
theorem model_covariantChange_apply (k : ℕ) (L : E →L[𝕜] E)
    (T : Tensor0SModel k 𝕜 E) (v : Fin k → E) :
    modelCovariantChange (𝕜 := 𝕜) (E := E) k L T v =
      T (fun i => L (v i)) := by
  rfl

omit [CompleteSpace 𝕜] in
private theorem model_interior_product_covariantChange_apply (s : ℕ)
    (L : E →L[𝕜] E) (X : E) (U : Tensor0SModel (s + 1) 𝕜 E)
    (v : Fin s → E) :
    (modelInteriorProduct s X
      (modelCovariantChange (𝕜 := 𝕜) (E := E) (s + 1) L U)) v =
    (modelInteriorProduct s (L X) U) (fun i => L (v i)) := by
  change (modelCovariantChange (𝕜 := 𝕜) (E := E) (s + 1) L U)
      (Fin.cons X v) =
    U (Fin.cons (L X) (fun i => L (v i)))
  rw [model_covariantChange_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

private theorem model_covariantChange_tensorWithCovector_first (r : ℕ)
    (L : E →L[𝕜] E) (α : E →L[𝕜] 𝕜) (β : Tensor0SModel r 𝕜 E) :
    modelCovariantChange (𝕜 := 𝕜) (E := E) (1 + r) L
      (modelTensorWithCovectorFirst r (modelCovectorOfCLM (𝕜 := 𝕜) (E := E) α) β) =
    modelTensorWithCovectorFirst r
      (modelCovectorOfCLM (𝕜 := 𝕜) (E := E) (α.comp L))
      (modelCovariantChange (𝕜 := 𝕜) (E := E) r L β) := by
  refine ContinuousMultilinearMap.ext fun w => ?_
  change (Bundle.continuousMultilinearMap.modelProduct 1 r
      (modelCovectorOfCLM (𝕜 := 𝕜) (E := E) α) β)
      (fun i => L (w i)) =
    (Bundle.continuousMultilinearMap.modelProduct 1 r
      (modelCovectorOfCLM (𝕜 := 𝕜) (E := E) (α.comp L))
      (modelCovariantChange (𝕜 := 𝕜) (E := E) r L β)) w
  rw [Bundle.continuousMultilinearMap.modelProduct_apply]
  congr 1

theorem model_contract_trace_naturality
    (r s : ℕ) (L Linv : E →L[𝕜] E)
    (hL : L.comp Linv = ContinuousLinearMap.id 𝕜 E)
    (T : TensorRSModel (1 + r) (s + 1) 𝕜 E) :
    modelContractTrace (𝕜 := 𝕜) (E := E) r s
      ((modelCovariantChange (𝕜 := 𝕜) (E := E) (s + 1) L).comp
        (T.comp (modelCovariantChange (𝕜 := 𝕜) (E := E) (1 + r) Linv))) =
    (modelCovariantChange (𝕜 := 𝕜) (E := E) s L).comp
      ((modelContractTrace (𝕜 := 𝕜) (E := E) r s T).comp
        (modelCovariantChange (𝕜 := 𝕜) (E := E) r Linv)) := by
  ext β v
  let β' : Tensor0SModel r 𝕜 E :=
    modelCovariantChange (𝕜 := 𝕜) (E := E) r Linv β
  let tail : Fin s → E := fun i => L (v i)
  let F : (E →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] 𝕜 :=
    model_trace_pairing_first (𝕜 := 𝕜) (E := E) r s T β' tail
  have hKL : ∀ z : E, L (Linv z) = z := by
    intro z
    have h := congrArg (fun f : E →L[𝕜] E => f z) hL
    simpa [ContinuousLinearMap.comp_apply] using h
  calc
    ((modelContractTrace (𝕜 := 𝕜) (E := E) r s
        ((modelCovariantChange (𝕜 := 𝕜) (E := E) (s + 1) L).comp
          (T.comp (modelCovariantChange (𝕜 := 𝕜) (E := E) (1 + r) Linv)))) β) v
        =
      ∑ i : Fin (Module.finrank 𝕜 E),
        F (((Module.finBasis 𝕜 E).cDualBasis i).comp Linv)
          (L ((Module.finBasis 𝕜 E) i)) := by
          rw [model_contract_trace_apply]
          rw [sum_apply]
          rw [sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [model_contract_covariant_bilinear_apply]
          rw [model_contract_contravariant_first_bilinear_apply]
          change (modelInteriorProduct s ((Module.finBasis 𝕜 E) i)
              ((modelCovariantChange (𝕜 := 𝕜) (E := E) (s + 1) L)
                (T ((modelCovariantChange (𝕜 := 𝕜) (E := E) (1 + r) Linv)
                  (modelTensorWithCovectorFirst r
                    (modelCovectorOfCLM (𝕜 := 𝕜) (E := E)
                      ((Module.finBasis 𝕜 E).cDualBasis i)) β))))) v =
            F (((Module.finBasis 𝕜 E).cDualBasis i).comp Linv)
              (L ((Module.finBasis 𝕜 E) i))
          rw [model_interior_product_covariantChange_apply]
          rw [model_covariantChange_tensorWithCovector_first]
          rw [model_trace_pairing_first_apply]
    _ = ∑ i : Fin (Module.finrank 𝕜 E),
        F ((Module.finBasis 𝕜 E).cDualBasis i)
          ((Module.finBasis 𝕜 E) i) := by
          exact trace_bilinear_change_frame_cdual (𝕜 := 𝕜) (E := E)
            (L := Linv) (K := L) hKL F
    _ =
      (((modelCovariantChange (𝕜 := 𝕜) (E := E) s L).comp
        ((modelContractTrace (𝕜 := 𝕜) (E := E) r s T).comp
          (modelCovariantChange (𝕜 := 𝕜) (E := E) r Linv))) β) v := by
          change ∑ i : Fin (Module.finrank 𝕜 E),
              F ((Module.finBasis 𝕜 E).cDualBasis i)
                ((Module.finBasis 𝕜 E) i) =
            (modelCovariantChange (𝕜 := 𝕜) (E := E) s L
              ((modelContractTrace (𝕜 := 𝕜) (E := E) r s T) β')) v
          rw [model_covariantChange_apply]
          rw [model_contract_trace_apply]
          rw [sum_apply]
          rw [sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [model_trace_pairing_first_apply]
          rw [model_contract_covariant_bilinear_apply]
          rw [model_contract_contravariant_first_bilinear_apply]
          rfl


end
end Tensor0SBundle
end DifferentialGeometry
