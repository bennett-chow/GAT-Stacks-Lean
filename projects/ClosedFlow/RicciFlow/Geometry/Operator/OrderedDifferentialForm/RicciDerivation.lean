/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import DifferentialGeometry.Tensor.Alternating.Wedge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative

/-! The positive native Ricci correction of the original ordered covector prefix. -/

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
universe uV uE uH uM

namespace DifferentialGeometry.PDE.RicciFlow

private def orderedValue {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ n : ℕ, (Fin n → (V →L[ℝ] ℝ)) → V [⋀^Fin n]→L[ℝ] ℝ :=
  Nat.rec
    (motive := fun n => (Fin n → (V →L[ℝ] ℝ)) → V [⋀^Fin n]→L[ℝ] ℝ)
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1)
    (fun n rec α => ContinuousAlternatingMap.covectorWedge
      (α 0) (rec (fun i : Fin n => α i.succ)))

private theorem ordered_prefix_finite_update :
∀ {V : Type uV} (n : ℕ) (a : Fin (n + 1)) (j : Fin n)
    (v : Fin (n + 1) → V) (L : V → V),
  a.removeNth (Function.update v a (L (v a))) = a.removeNth v ∧
  (Function.update v (a.succAbove j) (L (v (a.succAbove j)))) a = v a ∧
  a.removeNth (Function.update v (a.succAbove j) (L (v (a.succAbove j)))) =
    Function.update (a.removeNth v) j (L ((a.removeNth v) j)) := by
  intro V n a j v L
  classical
  exact ⟨Fin.removeNth_update a _ v,
    Function.update_of_ne (Fin.ne_succAbove a j) _ v,
    Fin.removeNth_update_succAbove a j _ v⟩

private theorem ordered_prefix_cofactor_slot_split :
∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V],
∀ (n : ℕ) (α : V →L[ℝ] ℝ) (β : V [⋀^Fin n]→L[ℝ] ℝ)
    (L : V →L[ℝ] V) (v : Fin (n + 1) → V),
  (∑ q : Fin (n + 1),
    (ContinuousAlternatingMap.covectorWedge α β)
      (Function.update v q (L (v q)))) =
    (ContinuousAlternatingMap.covectorWedge (α.comp L) β) v +
      ∑ a : Fin (n + 1), ((-1 : ℤ) ^ a.val) •
        (α (v a) * ∑ j : Fin n,
          β (Function.update (a.removeNth v) j (L ((a.removeNth v) j)))) := by
  intro V _ _ n α β L v
  classical
  simp only [ContinuousAlternatingMap.covectorWedge,
    ContinuousAlternatingMap.uncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_succAbove _ a]
  apply congrArg₂ (· + ·)
  · rw [Function.update_self, Fin.removeNth_update]
  · rw [Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨_, hhead, htail⟩ := ordered_prefix_finite_update n a j v L
    rw [hhead, htail]

private theorem ordered_prefix_factor_recombination :
∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V],
∀ (n : ℕ) (α η : Fin (n + 1) → (V →L[ℝ] ℝ))
    (v : Fin (n + 1) → V),
  let omega0 : ∀ n : ℕ, (Fin n → (V →L[ℝ] ℝ)) → V [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → (V →L[ℝ] ℝ)) → V [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (α 0) (rec (fun i : Fin n => α i.succ)))
  (∑ i : Fin (n + 1), omega0 (n + 1) (Function.update α i (η i)) v) =
    (ContinuousAlternatingMap.covectorWedge (η 0)
      (omega0 n (fun j : Fin n => α j.succ))) v +
    ∑ j : Fin n,
      (ContinuousAlternatingMap.covectorWedge (α 0)
        (omega0 n (Function.update (fun i : Fin n => α i.succ) j (η j.succ)))) v := by
  intro V _ _ n α η v
  classical
  change (∑ i : Fin (n + 1), orderedValue (n + 1) (Function.update α i (η i)) v) =
    (ContinuousAlternatingMap.covectorWedge (η 0)
      (orderedValue n (fun j : Fin n => α j.succ))) v +
    ∑ j : Fin n, (ContinuousAlternatingMap.covectorWedge (α 0)
      (orderedValue n (Function.update (fun i : Fin n => α i.succ) j (η j.succ)))) v
  rw [Fin.sum_univ_succ]
  have hhead : (fun j : Fin n => Function.update α 0 (η 0) j.succ) =
      (fun j : Fin n => α j.succ) := by
    funext j
    exact Function.update_of_ne (Fin.succ_ne_zero j) _ α
  have htail (j : Fin n) :
      (fun i : Fin n => Function.update α j.succ (η j.succ) i.succ) =
        Function.update (fun i : Fin n => α i.succ) j (η j.succ) := by
    simpa only [Function.comp_def] using
      Function.update_comp_eq_of_injective α (Fin.succ_injective n) j (η j.succ)
  simp only [orderedValue, Function.update_self, hhead,
    Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _)), htail]

private theorem ordered_prefix_sum_update_comp :
∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V],
∀ (l : ℕ) (α : Fin l → (V →L[ℝ] ℝ))
    (L : V →L[ℝ] V) (v : Fin l → V),
  let omega0 : ∀ n : ℕ, (Fin n → (V →L[ℝ] ℝ)) → V [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → (V →L[ℝ] ℝ)) → V [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (α 0) (rec (fun i : Fin n => α i.succ)))
  (∑ q : Fin l, omega0 l α (Function.update v q (L (v q)))) =
    ∑ i : Fin l, omega0 l (Function.update α i ((α i).comp L)) v := by
  intro V _ _ l α L v
  classical
  change (∑ q : Fin l, orderedValue l α (Function.update v q (L (v q)))) =
    ∑ i : Fin l, orderedValue l (Function.update α i ((α i).comp L)) v
  induction l with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    change (∑ q : Fin (n + 1),
      (ContinuousAlternatingMap.covectorWedge (α 0)
        (orderedValue n (fun i : Fin n => α i.succ)))
          (Function.update v q (L (v q)))) = _
    rw [ordered_prefix_cofactor_slot_split]
    have hr : (∑ i : Fin (n + 1),
        orderedValue (n + 1) (Function.update α i ((α i).comp L)) v) =
        (ContinuousAlternatingMap.covectorWedge ((α 0).comp L)
          (orderedValue n (fun j : Fin n => α j.succ))) v +
        ∑ j : Fin n, (ContinuousAlternatingMap.covectorWedge (α 0)
          (orderedValue n (Function.update (fun i : Fin n => α i.succ) j
            ((α j.succ).comp L)))) v :=
      ordered_prefix_factor_recombination n α (fun i => (α i).comp L) v
    rw [hr]
    apply congrArg₂ (· + ·) rfl
    simp only [ContinuousAlternatingMap.covectorWedge,
      ContinuousAlternatingMap.uncurryFin_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (α := fun i : Fin n => α i.succ) (v := a.removeNth v)]
    rw [Finset.mul_sum, Finset.smul_sum]

private theorem ordered_prefix_cotangent_comp :
∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M],
∀ (x : M) (α : Tensor0SSpace 1 I x)
    (L : TangentSpace I x →L[ℝ] TangentSpace I x),
  cotangentToCLM (I := I)
    (dualToCotangent (I := I) (((cotangentToCLM (I := I) α).comp L).toLinearMap)) =
      (cotangentToCLM (I := I) α).comp L := by
  intro E _ _ _ H _ I M _ _ _ x α L
  ext X
  change dualToCotangent (I := I)
    (((cotangentToCLM (I := I) α).comp L).toLinearMap)
      (fun _ : Fin 1 => X) = (cotangentToCLM (I := I) α) (L X)
  exact dualToCotangent_apply _ X

private theorem ordered_prefix_sum_update_comp_raw :
∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M],
∀ (x : M) (l : ℕ) (α : Fin l → Tensor0SSpace 1 I x)
    (L : TangentSpace I x →L[ℝ] TangentSpace I x)
    (v : Fin l → TangentSpace I x),
  let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    cotangentToCLM (I := I)
  let omega0 : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
  (∑ q : Fin l, omega0 l α (Function.update v q (L (v q)))) =
    ∑ i : Fin l, omega0 l (Function.update α i
      (dualToCotangent (I := I) (((q0 (α i)).comp L).toLinearMap))) v := by
  intro E _ _ _ H _ I M _ _ _ x l α L v
  classical
  let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) := cotangentToCLM (I := I)
  let raw : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
  have hraw (n : ℕ) (α : Fin n → Tensor0SSpace 1 I x) :
      raw n α = orderedValue n (fun i => q0 (α i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ContinuousAlternatingMap.covectorWedge (q0 (α 0))
        (raw n (fun i : Fin n => α i.succ)) = _
      rw [ih]
      rfl
  change (∑ q : Fin l, raw l α (Function.update v q (L (v q)))) =
    ∑ i : Fin l, raw l (Function.update α i
      (dualToCotangent (I := I) (((q0 (α i)).comp L).toLinearMap))) v
  simp_rw [hraw]
  have hupd (i : Fin l) :
      (fun j => q0 (Function.update α i
        (dualToCotangent (I := I) (((q0 (α i)).comp L).toLinearMap)) j)) =
      Function.update (fun j => q0 (α j)) i ((q0 (α i)).comp L) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact ordered_prefix_cotangent_comp x (α i) L
    · simp only [Function.update_of_ne h]
  simp_rw [hupd]
  exact ordered_prefix_sum_update_comp l (fun i => q0 (α i)) L v

private theorem ordered_prefix_ricci_degree_one :
∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M],
∀ (g : SmoothRiemannianMetric I M) (x : M) (α : Tensor0SSpace 1 I x),
  ricciTimeCorrection g α =
    dualToCotangent (I := I)
      (((cotangentToCLM (I := I) α).comp (ricciSharp g x)).toLinearMap) := by
  intro E _ _ _ H _ I M _ _ _ _ _ g x α
  apply tensor0SSpace_ext 1 x
  intro v
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    exact congrArg v (Subsingleton.elim i 0)
  rw [ricciTimeCorrection_apply, Fin.sum_univ_one]
  have hu : Function.update v 0 (ricciSharp g x (v 0)) =
      fun _ : Fin 1 => ricciSharp g x (v 0) := by
    funext i
    fin_cases i
    exact Function.update_self _ _ _
  rw [hu, hv, dualToCotangent_apply]
  rfl

/-- The positive Ricci slot sum equals canonical replacements of the original ordered factors. -/
theorem ricciTimeCorrection_ordered_prefix :
∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M],
∀ (g : SmoothRiemannianMetric I M) (x : M) (l : ℕ)
    (α : Fin l → Tensor0SSpace 1 I x),
  let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    cotangentToCLM (I := I)
  let omega0 : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
  let toTensor := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
  ricciTimeCorrection g (toTensor (omega0 l α).toContinuousMultilinearMap) =
    toTensor ((∑ i : Fin l, omega0 l (Function.update α i
      (dualToCotangent (I := I)
        (((q0 (α i)).comp (ricciSharp g x)).toLinearMap)))).toContinuousMultilinearMap) := by
  intro E _ _ _ H _ I M _ _ _ _ _ g x l α
  dsimp only
  have hEval (n : ℕ) (form : (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (w : Fin n → TangentSpace I x) :
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) n x).symm
        form.toContinuousMultilinearMap) w = form w := by
    rfl
  apply tensor0SSpace_ext l x
  intro v
  rw [ricciTimeCorrection_apply]
  simp_rw [hEval, ContinuousAlternatingMap.sum_apply]
  exact ordered_prefix_sum_update_comp_raw x l α (ricciSharp g x) v

end DifferentialGeometry.PDE.RicciFlow
