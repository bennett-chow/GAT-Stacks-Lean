import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Continuation.SignatureTensorFields.TensorFields
import Continuation.SignatureOriginalCurvature.CotangentDual

/-! The original metric converted to a smooth covariant two-tensor. -/

namespace DifferentialGeometry.Tensor.RSTensor
noncomputable section


open _root_.Bundle Manifold DifferentialGeometry.Tensor0SBundle

open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable (n : WithTop ℕ∞)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private noncomputable def to02Tensor_eCLM :
    (E →L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap

private noncomputable def to02Tensor_uCLM :
    (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearMap

private noncomputable def to02TensorFiber {x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    ((to02Tensor_eCLM (E := E)).comp A).uncurryLeft

private lemma to02Tensor_trivialization_eq {x₀ x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (fun y => Tensor0SBundle.Tensor0SSpace 2 I y) x₀
      ⟨x, to02TensorFiber (I := I) (M := M) A⟩).2
      =
    (to02Tensor_uCLM (E := E)) ((to02Tensor_eCLM (E := E)).comp
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨x, A⟩).2)) := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  rw [show to02TensorFiber (I := I) (M := M) A =
      ((to02Tensor_eCLM (E := E)).comp A).uncurryLeft from
    tensor0SSpaceFiberContinuousLinearEquiv_symm_apply (I := I) 2 x _]
  ext m
  change (((e₀.continuousMultilinearMap ℝ 2)
      ⟨x, ((to02Tensor_eCLM (E := E)).comp
        A).uncurryLeft⟩).2) m = _
  rw [_root_.Bundle.Trivialization.continuousMultilinearMap_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ]
  have hx' : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, by simp⟩
  rw [hom_trivializationAt_apply]
  change (to02Tensor_eCLM (E := E)) (A
      ((Trivialization.symmL ℝ e₀ x) (m 0)))
      (Fin.tail fun i => (Trivialization.symmL ℝ e₀ x) (m i)) =
    (to02Tensor_eCLM (E := E)) (ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x
      A (m 0))
      (Fin.tail m)
  change A ((Trivialization.symmL ℝ e₀ x) (m 0))
      ((Trivialization.symmL ℝ e₀ x) (Fin.tail m 0)) =
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x A (m 0) (Fin.tail m 0)
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  dsimp only [e₀]
  simp only [Trivialization.symmL_apply (trivializationAt E (TangentSpace I) x₀) hx,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

def _root_.Bundle.ContMDiffRiemannianMetric.toTensor0S
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [hM : IsManifold I (n + 1) M]
    (g : _root_.Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M -> Type _)) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (I := I) (M := M) (n := n) 2 := by
  unfold Tensor0SBundle.Tensor0SField
  letI := Tensor0SBundle.tensor0SBundleTopology
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  let eCLM := to02Tensor_eCLM (E := E)
  let uCLM := to02Tensor_uCLM (E := E)
  let gI := _root_.Bundle.ContMDiffRiemannianMetric.inner g
  exact ⟨fun x => to02TensorFiber (I := I) (M := M) (gI x), by
    rcases hM with ⟨⟩
    let : IsManifold I (n + 1) M := IsManifold.mk
    have := Tensor0SBundle.tensor0SBundle_smooth
      (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := n) 2
    intro x₀
    refine (contMDiffAt_section (F := Tensor0SModel 2 ℝ E)
      (E := fun x : M => Tensor0SSpace 2 I x)
      (s := fun x => to02TensorFiber (I := I) (M := M) (gI x)) x₀).mpr ?_
    have hTriv := (contMDiffAt_section (F := E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        (s := gI) (x₀ := x₀)).mp (g.contMDiff.contMDiffAt (x := x₀))
    have hCurried :
        ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) n
          (fun x => eCLM.comp ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) x₀
            ⟨x, gI x⟩).2)) x₀ := by
      exact (contMDiffAt_const (c := eCLM)).clm_comp hTriv
    refine (uCLM.contMDiffAt.comp x₀ hCurried).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
    exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := gI x) (x := x) (x₀ := x₀) hx⟩

@[simp]
theorem _root_.Bundle.ContMDiffRiemannianMetric.toTensor0S_apply
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsManifold I (n + 1) M]
    (g : _root_.Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M -> Type _))
    (x : M) (v : Fin 2 -> TangentSpace I x) :
    g.toTensor0S (I := I) (n := n) x v =
      (_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0) (v 1) := by
  simp only [_root_.Bundle.ContMDiffRiemannianMetric.toTensor0S,
    tensor0SBundleFiber.eq_1, id_eq, Fin.isValue]
  change ((_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0)) (Fin.tail v 0) =
    ((_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0)) (v 1)
  simp [Fin.tail]

end

end DifferentialGeometry.Tensor.RSTensor
