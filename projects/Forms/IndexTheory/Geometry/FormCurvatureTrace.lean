import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.Field
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import Mathlib.GroupTheory.Perm.Fin
import IndexTheory.Tensor.MetricTraceOrthonormal

/-! # The signed curvature contraction on forms in every degree

This smooth zero-order operator contracts the actual curvature action of the
Levi-Civita connection. Its first contraction exchanges the second curvature
slot with the first form slot before taking the trace.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

private theorem swap_trace_input {V : Type*} {k : ℕ}
    (a b : V) (v : Fin (k + 1) → V) :
    (Fin.cons a (Fin.cons b v)) ∘
      Equiv.swap (0 : Fin (k + 2)).succ (0 : Fin (k + 1)).succ.succ =
      Fin.cons a (Fin.cons (v 0) (Fin.cons b (Fin.tail v))) := by
  funext j
  dsimp only [Function.comp_apply]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j) j
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · rfl
    · intro h
      have := congrArg Fin.val h
      change (0 : ℕ) = 1 at this
      omega
    · intro h
      have := congrArg Fin.val h
      change (0 : ℕ) = 2 at this
      omega
  · rw [Equiv.swap_apply_left]
    rfl
  · rw [Equiv.swap_apply_right]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_zero] at this
      omega
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_zero] at this
      omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

omit [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
private theorem permute_smul {k l : ℕ} (e : Fin k ≃ Fin l)
    (c : ℝ) (A : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    Tensor0SField.domDomCongr ∞ e (c • A) = c • Tensor0SField.domDomCongr ∞ e A := by
  ext x v
  rfl

private def curvatureActionSection (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    Tensor0SField (I := I) (M := M) (n := ∞) (k + 2) :=
  ⟨fun x => curvatureOperatorOnTensorFib g k x (A x),
    ContMDiff.clm_bundle_apply (b := id) (slotFreeCurvOpFib_contMDiff g k) A.contMDiff⟩

private theorem curvatureActionSection_add (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    curvatureActionSection g (A + B) = curvatureActionSection g A + curvatureActionSection g B := by
  apply DFunLike.ext
  intro x
  exact map_add (curvatureOperatorOnTensorFib g k x) (A x) (B x)

private theorem curvatureActionSection_smul (g : SmoothRiemannianMetric I M) {k : ℕ}
    (c : ℝ) (A : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    curvatureActionSection g (c • A) = c • curvatureActionSection g A := by
  apply DFunLike.ext
  intro x
  exact map_smul (curvatureOperatorOnTensorFib g k x) c (A x)

private def curvatureLeadingTrace (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1)) :
    Tensor0SField (I := I) (M := M) (n := ∞) (k + 1) :=
  metricTraceFirstTwoField g (Tensor0SField.domDomCongr ∞
    (Equiv.swap (0 : Fin (k + 2)).succ (0 : Fin (k + 1)).succ.succ) (curvatureActionSection g A))

private theorem curvatureLeadingTrace_add (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1)) :
    curvatureLeadingTrace g (A + B) = curvatureLeadingTrace g A + curvatureLeadingTrace g B := by
  unfold curvatureLeadingTrace
  rw [curvatureActionSection_add, Tensor0SField.domDomCongr_add, metricTraceFirstTwoField_add]

private theorem curvatureLeadingTrace_smul (g : SmoothRiemannianMetric I M) {k : ℕ}
    (c : ℝ) (A : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1)) :
    curvatureLeadingTrace g (c • A) = c • curvatureLeadingTrace g A := by
  unfold curvatureLeadingTrace
  rw [curvatureActionSection_smul, permute_smul, metricTraceFirstTwoField_smul]

private theorem curvatureLeadingTrace_apply_orthonormal
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin (k + 1) → TangentSpace I x) :
    curvatureLeadingTrace g A x v =
      ∑ a, (curvatureOperatorOnTensorFib g (k + 1) x (A x))
        (Fin.cons (b a) (Fin.cons (v 0) (Fin.cons (b a) (Fin.tail v)))) := by
  unfold curvatureLeadingTrace
  rw [metricTraceFirstTwoField_apply_orthonormal g x _ b hb]
  apply Finset.sum_congr rfl
  intro a _
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change (curvatureOperatorOnTensorFib g (k + 1) x (A x))
    ((Fin.cons (b a) (Fin.cons (b a) v)) ∘
      Equiv.swap (0 : Fin (k + 2)).succ (0 : Fin (k + 1)).succ.succ) = _
  rw [swap_trace_input]

/-- The signed trace of actual induced curvature, zero in degree zero.
Alternation of the resulting tensor is identified through the Hodge identity. -/
def metricCurvatureTraceSum (g : SmoothRiemannianMetric I M) :
    (k : ℕ) → Tensor0SField (I := I) (M := M) (n := ∞) k →ₗ[ℝ]
      Tensor0SField (I := I) (M := M) (n := ∞) k
  | 0 => 0
  | k + 1 =>
    { toFun A := ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
        Tensor0SField.domDomCongr ∞ i.cycleRange.symm (curvatureLeadingTrace g A)
      map_add' A B := by
        simp only [curvatureLeadingTrace_add, Tensor0SField.domDomCongr_add,
          smul_add, Finset.sum_add_distrib]
      map_smul' c A := by
        simp only [curvatureLeadingTrace_smul, permute_smul,
          RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact smul_comm _ _ _ }

/-- Zero-forms have no curvature correction in the Weitzenböck formula. -/
@[simp] theorem metricCurvatureTraceSum_zero (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) 0) :
    metricCurvatureTraceSum g 0 A = 0 := rfl

/-- The intrinsic signed trace formula in any orthonormal basis. In particular,
the curvature and form slots being contracted are different slots. -/
theorem metricCurvatureTraceSum_succ_apply_orthonormal
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin (k + 1) → TangentSpace I x) :
    metricCurvatureTraceSum g (k + 1) A x v =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) *
        ∑ a, (curvatureOperatorOnTensorFib g (k + 1) x (A x))
          (Fin.cons (b a) (Fin.cons (v i) (Fin.cons (b a) (i.removeNth v)))) := by
  let ev : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1) →ₗ[ℝ] ℝ :=
    { toFun T := T x v
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change ev (∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
    Tensor0SField.domDomCongr ∞ i.cycleRange.symm (curvatureLeadingTrace g A)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change curvatureLeadingTrace g A x (v ∘ i.cycleRange.symm) = _
  rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm, curvatureLeadingTrace_apply_orthonormal g A x b hb]
  simp only [Fin.cons_zero, Fin.tail_cons]

/-- The curvature contraction depends only on the tensor value, not its derivatives. -/
theorem metricCurvatureTraceSum_congr (g : SmoothRiemannianMetric I M) (k : ℕ)
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) k) (x : M)
    (h : A x = B x) : metricCurvatureTraceSum g k A x = metricCurvatureTraceSum g k B x := by
  cases k with
  | zero => rfl
  | succ k =>
    have ht : curvatureLeadingTrace g A x = curvatureLeadingTrace g B x := by
      unfold curvatureLeadingTrace
      rw [metricTraceFirstTwoField_apply, metricTraceFirstTwoField_apply,
        Tensor0SField.domDomCongr_apply, Tensor0SField.domDomCongr_apply]
      change metricTraceFirstTwo0STensor g
        (Tensor0SSpace.domDomCongr (curvatureOperatorOnTensorFib g (k + 1) x (A x)) _) =
        metricTraceFirstTwo0STensor g
        (Tensor0SSpace.domDomCongr (curvatureOperatorOnTensorFib g (k + 1) x (B x)) _)
      rw [h]
    let ev : Tensor0SField (I := I) (M := M) (n := ∞) (k + 1) →ₗ[ℝ]
        Tensor0SSpace (k + 1) I x :=
      { toFun T := T x
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    change ev (∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
        Tensor0SField.domDomCongr ∞ i.cycleRange.symm (curvatureLeadingTrace g A)) =
      ev (∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) •
        Tensor0SField.domDomCongr ∞ i.cycleRange.symm (curvatureLeadingTrace g B))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul]
    change ((-1 : ℝ) ^ (i : ℕ)) •
        Tensor0SSpace.domDomCongr (curvatureLeadingTrace g A x) i.cycleRange.symm =
      ((-1 : ℝ) ^ (i : ℕ)) •
        Tensor0SSpace.domDomCongr (curvatureLeadingTrace g B x) i.cycleRange.symm
    rw [ht]

end IndexTheory
