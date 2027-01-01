/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
/-
Copyright (c) 2026. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Tensor.Alternating.BundleMaps
import DifferentialGeometry.Tensor.Alternating.Wedge
import DifferentialGeometry.Tensor.Multilinear.Bundle.Evaluation
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Connection.TensorNabla.Multilinear
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import DifferentialGeometry.Geometry.Operator.MetricTraceOrthonormalFrame

/-! # Native rough Laplacian of an ordered differential prefix -/

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
universe uE uH uM uF
namespace DifferentialGeometry.Geometry.Operator

private theorem ordered_covectorWedge_pullback
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (a : F →L[ℝ] ℝ) (b : F [⋀^Fin n]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (ContinuousAlternatingMap.covectorWedge a b).compContinuousLinearMap L =
      ContinuousAlternatingMap.covectorWedge (a.comp L) (b.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.covectorWedge, ContinuousAlternatingMap.uncurryFin_apply]
  apply Finset.sum_congr rfl
  intro k _
  rfl

private theorem ordered_cotangent_coordinate_curry
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (a : (z : M) → Tensor0SSpace 1 I z) (x z : M) :
    continuousMultilinearCurryFin1 ℝ E ℝ
      ((trivializationAt (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z) x ⟨z, a z⟩).2) =
      (cotangentToCLM (I := I) (a z)).comp
        ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ z) := by
  ext v
  rw [continuousMultilinearCurryFin1_apply,
    DifferentialGeometry.TensorMultilinear.trivializationAt_tensor0SBundle_succ_fibre]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.snoc_zero]
  rfl

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


private theorem contMDiff_ordered_raw_covector_list
    {l : ℕ} (A : (z : M) → Fin l → Tensor0SSpace 1 I z)
    (hA : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z)))) :
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (A z)).toContinuousMultilinearMap
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z, omega0 z l (A z)⟩ :
        TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin l) E
            (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)))) ∧
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun z => (⟨z, T z⟩ : TotalSpace (Tensor0SModel l ℝ E)
        (fun z : M => Tensor0SSpace l I z))) := by
  classical
  let form (n : ℕ) (z : M) (α : Fin n → Tensor0SSpace 1 I z) :
      (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I z) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (cotangentToCLM (I := I) (α 0)) (rec (fun i : Fin n => α i.succ))) n α
  have hform : ∀ n : ℕ, ∀ (B : (z : M) → Fin n → Tensor0SSpace 1 I z),
      (∀ i : Fin n, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
        (fun z => (⟨z, B z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
          (fun z : M => Tensor0SSpace 1 I z)))) →
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z, form n z (B z)⟩ :
          TotalSpace (E [⋀^Fin n]→L[ℝ] ℝ)
            (Bundle.continuousAlternatingMap ℝ (Fin n) E
              (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)))) := by
    intro n
    induction n with
    | zero =>
      intro B _ x
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      simp only [continuousAlternatingMap_trivializationAt_apply]
      have heq : (fun z : M => (form 0 z (B z)).compContinuousLinearMap
          ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ z)) =
          fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
        funext z
        ext v
        rfl
      rw [heq]
      exact contMDiffAt_const
    | succ n ih =>
      intro B hB x
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      let head (z : M) : E →L[ℝ] ℝ :=
        continuousMultilinearCurryFin1 ℝ E ℝ
          ((trivializationAt (Tensor0SModel 1 ℝ E)
            (fun z : M => Tensor0SSpace 1 I z) x ⟨z, B z 0⟩).2)
      have hhead : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ head x := by
        have h := hB 0 x
        rw [Bundle.contMDiffAt_totalSpace] at h
        let L := (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv
        exact L.toContinuousLinearMap.contMDiffAt.comp x h.2
      let tail (z : M) := form n z (fun i => B z i.succ)
      let coordTail (z : M) : E [⋀^Fin n]→L[ℝ] ℝ :=
        (tail z).compContinuousLinearMap
          ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ z)
      have htail := ih (fun z i => B z i.succ) (fun i => hB i.succ) x
      rw [Bundle.contMDiffAt_totalSpace] at htail
      have hcoordTail : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞ coordTail x := by
        simpa only [continuousAlternatingMap_trivializationAt_apply] using htail.2
      have hprod := hhead.prodMk_space hcoordTail
      have hsmul := (isBoundedBilinearMap_smulRight (𝕜 := ℝ)
        (E := E) (F := E [⋀^Fin n]→L[ℝ] ℝ)).contDiff.comp_contMDiffAt hprod
      have hrec := (ContinuousAlternatingMap.uncurryFinCLM
        (𝕜 := ℝ) (E := E) (F := ℝ) (n := n)).contMDiffAt.comp x hsmul
      have heq (z : M) :
          (trivializationAt (E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
            (Bundle.continuousAlternatingMap ℝ (Fin (n + 1)) E
              (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)) x
                ⟨z, form (n + 1) z (B z)⟩).2 =
          ContinuousAlternatingMap.covectorWedge (head z) (coordTail z) := by
        rw [continuousAlternatingMap_trivializationAt_apply]
        change (ContinuousAlternatingMap.covectorWedge
            (cotangentToCLM (I := I) (B z 0)) (tail z)).compContinuousLinearMap
              ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ z) = _
        rw [ordered_covectorWedge_pullback]
        rw [show head z = (cotangentToCLM (I := I) (B z 0)).comp
          ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ z) from
            ordered_cotangent_coordinate_curry (fun z => B z 0) x z]
      exact hrec.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have ha := hform l A hA
  refine ⟨ha, ?_⟩
  exact ha.alternating_bundle_toMultilinear

private theorem ordered_raw_update_isLinearMap
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x : M) {l : ℕ} (a : Fin l → Tensor0SSpace 1 I x) (i : Fin l) :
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
          (q0 (α 0)) (rec (fun j : Fin n => α j.succ)))
    IsLinearMap ℝ (fun b : Tensor0SSpace 1 I x =>
      omega0 l (Function.update a i b)) := by
  classical
  let form (n : ℕ) (α : Fin n → Tensor0SSpace 1 I x) :
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (cotangentToCLM (I := I) (α 0)) (rec (fun j : Fin n => α j.succ))) n α
  let Q : Tensor0SSpace 1 I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    { toFun := cotangentToCLM (I := I)
      map_add' := by intro b c; ext v; rfl
      map_smul' := by intro c b; ext v; rfl }
  change IsLinearMap ℝ (fun b => form l (Function.update a i b))
  have lin : ∀ n : ℕ, ∀ (α : Fin n → Tensor0SSpace 1 I x) (j : Fin n),
      IsLinearMap ℝ (fun b => form n (Function.update α j b)) := by
    intro n
    induction n with
    | zero => intro α j; exact Fin.elim0 j
    | succ n ih =>
      intro α j
      refine Fin.cases ?_ (fun j => ?_) j
      · let U := ContinuousAlternatingMap.uncurryFinCLM
          (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (n := n)
        let S := (ContinuousLinearMap.smulRightL ℝ (TangentSpace I x)
          ((TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)).flip (form n (Fin.tail α))
        let L := U.toLinearMap.comp (S.toLinearMap.comp Q)
        convert L.isLinear using 1
        funext b
        change ContinuousAlternatingMap.covectorWedge
          (cotangentToCLM (I := I) (Function.update α 0 b 0))
          (form n (Fin.tail (Function.update α 0 b))) = _
        rw [Function.update_self, Fin.tail_update_zero]
        rfl
      · let U := ContinuousAlternatingMap.uncurryFinCLM
          (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (n := n)
        let S := ContinuousLinearMap.smulRightL ℝ (TangentSpace I x)
          ((TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ) (Q (α 0))
        let R := IsLinearMap.mk' _ (ih (Fin.tail α) j)
        let L := U.toLinearMap.comp (S.toLinearMap.comp R)
        convert L.isLinear using 1
        funext b
        change ContinuousAlternatingMap.covectorWedge
          (cotangentToCLM (I := I) (Function.update α j.succ b 0))
          (form n (Fin.tail (Function.update α j.succ b))) = _
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ]
        rfl
  exact lin l a i

omit [FiniteDimensional ℝ E] in
private theorem ordered_raw_update_sum_eval
    (x : M) {l : ℕ} {ι : Type uF} [Fintype ι]
    (a : Fin l → Tensor0SSpace 1 I x) (i : Fin l)
    (b : ι → Tensor0SSpace 1 I x) (v : Fin l → TangentSpace I x) :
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
          (q0 (α 0)) (rec (fun j : Fin n => α j.succ)))
    omega0 l (Function.update a i (∑ j, b j)) v =
      ∑ j, omega0 l (Function.update a i (b j)) v := by
  classical
  dsimp only
  let L := IsLinearMap.mk' _ (ordered_raw_update_isLinearMap x a i)
  have h := congrArg (fun f : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ => f v)
    (map_sum L b Finset.univ)
  rw [ContinuousAlternatingMap.sum_apply] at h
  exact h

variable [T2Space M]

private theorem mvfderiv_ordered_raw_covector_eval
    (C : CovariantDerivative I E (TangentSpace I : M → Type _))
    {l : ℕ} (A : (z : M) → Fin l → Tensor0SSpace 1 I z)
    (hA : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))))
    (Z : Fin l → (z : M) → TangentSpace I z)
    (hZ : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun z => (⟨z, Z i z⟩ : TangentBundle I M)))
    (x : M) (X : TangentSpace I x) :
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (A z)).toContinuousMultilinearMap
    mvfderiv (I := I) (fun z => T z (fun i => Z i z)) x X =
      (toTensor x ((∑ i : Fin l,
        omega0 x l (Function.update (A x) i
          ((C.multilinear 1) (fun z => A z i) x X))).toContinuousMultilinearMap))
        (fun i => Z i x) +
      ∑ q : Fin l, T x (Function.update (fun i => Z i x) q (C (Z q) x X)) := by
  classical
  let form (n : ℕ) (z : M) (α : Fin n → Tensor0SSpace 1 I z) :
      (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I z) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (cotangentToCLM (I := I) (α 0)) (rec (fun j : Fin n => α j.succ))) n α
  have deriv : ∀ n : ℕ, ∀ (B : (z : M) → Fin n → Tensor0SSpace 1 I z),
      (∀ i : Fin n, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
        (fun z => (⟨z, B z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
          (fun z : M => Tensor0SSpace 1 I z)))) →
      ∀ (V : Fin n → (z : M) → TangentSpace I z),
      (∀ i : Fin n, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun z => (⟨z, V i z⟩ : TangentBundle I M))) →
      mvfderiv (I := I) (fun z => form n z (B z) (fun i => V i z)) x X =
        (∑ i : Fin n, form n x (Function.update (B x) i
          ((C.multilinear 1) (fun z => B z i) x X)) (fun i => V i x)) +
        ∑ q : Fin n, form n x (B x)
          (Function.update (fun i => V i x) q (C (V q) x X)) := by
    intro n
    induction n with
    | zero =>
      intro B _ V _
      change mvfderiv (I := I) (fun _ : M => (1 : ℝ)) x X = _
      simp only [mvfderiv_const, zero_apply,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    | succ n ih =>
      intro B hB V hV
      let β (i : Fin (n + 1)) : Tensor0SSpace 1 I x :=
        (C.multilinear 1) (fun z => B z i) x X
      let v (i : Fin (n + 1)) := V i x
      let w (i : Fin (n + 1)) := C (V i) x X
      have cofac (z : M) (α : Fin (n + 1) → Tensor0SSpace 1 I z)
          (v : Fin (n + 1) → TangentSpace I z) :
          form (n + 1) z α v = ∑ a : Fin (n + 1),
            (-1 : ℝ) ^ a.val * (cotangentToCLM (I := I) (α 0)) (v a) *
              form n z (Fin.tail α) (a.removeNth v) := by
        simp only [form, ContinuousAlternatingMap.covectorWedge,
          ContinuousAlternatingMap.uncurryFin_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousAlternatingMap.smul_apply, zsmul_eq_mul, Int.cast_pow,
          Int.cast_neg, Int.cast_one, smul_eq_mul, mul_assoc]
        rfl
      let f (a : Fin (n + 1)) (z : M) :=
        (cotangentToCLM (I := I) (B z 0)) (V a z)
      let t (a : Fin (n + 1)) (z : M) :=
        form n z (Fin.tail (B z)) (a.removeNth (fun q => V q z))
      have hf (a : Fin (n + 1)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f a) :=
        DifferentialGeometry.TensorMultilinear.contMDiff_section_apply
          (fun z => B z 0) (hB 0) (fun _ : Fin 1 => V a) (fun _ => hV a)
      have ht (a : Fin (n + 1)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (t a) := by
        have h := (contMDiff_ordered_raw_covector_list
          (fun z i => B z i.succ) (fun i => hB i.succ)).2
        exact DifferentialGeometry.TensorMultilinear.contMDiff_section_apply
          _ h (fun i => V (a.succAbove i)) (fun i => hV (a.succAbove i))
      have hdf (a : Fin (n + 1)) :
          mvfderiv (I := I) (f a) x X =
            (cotangentToCLM (I := I)
              ((C.multilinear 1) (fun z => B z 0) x X)) (V a x) +
            (cotangentToCLM (I := I) (B x 0)) (C (V a) x X) := by
        have h := C.multilinear_apply 1 (fun _ : Fin 1 => V a)
          ((hB 0 x).mdifferentiableAt (by norm_num))
          (fun _ => (hV a x).mdifferentiableAt (by norm_num)) X
        have hu : Function.update (fun _ : Fin 1 => V a x) 0 (C (V a) x X) =
            (fun _ : Fin 1 => C (V a) x X) := by
          funext j
          fin_cases j
          rfl
        simp only [Fin.sum_univ_one, hu] at h
        change _ = _ - _ at h
        exact (eq_sub_iff_add_eq.mp h).symm
      have hdt (a : Fin (n + 1)) : mvfderiv (I := I) (t a) x X =
          (∑ i : Fin n, form n x (Function.update (Fin.tail (B x)) i (β i.succ))
            (a.removeNth v)) +
          ∑ q : Fin n, form n x (Fin.tail (B x))
            (Function.update (a.removeNth v) q (w (a.succAbove q))) :=
        ih (fun z i => B z i.succ) (fun i => hB i.succ)
          (fun i => V (a.succAbove i)) (fun i => hV (a.succAbove i))
      have hd : mvfderiv (I := I)
          (fun z => form (n + 1) z (B z) (fun i => V i z)) x X =
          ∑ a : Fin (n + 1), (-1 : ℝ) ^ a.val *
            (f a x * mvfderiv (I := I) (t a) x X +
              t a x * mvfderiv (I := I) (f a) x X) := by
        have heq : (fun z => form (n + 1) z (B z) (fun i => V i z)) =
            Finset.univ.sum (fun a z => (-1 : ℝ) ^ a.val * (f a z * t a z)) := by
          funext z
          simpa only [Finset.sum_apply, f, t, mul_assoc] using cofac z (B z) (fun i => V i z)
        rw [heq, DifferentialGeometry.mvfderiv_finset_sum_at]
        · apply Finset.sum_congr rfl
          intro a _
          erw [DifferentialGeometry.mvfderiv_const_mul I ((-1 : ℝ) ^ a.val)
            (f := fun z => f a z * t a z)
            ((hf a).mdifferentiable (by norm_num) x |>.mul
              ((ht a).mdifferentiable (by norm_num) x))]
          change ((-1 : ℝ) ^ a.val) *
            mvfderiv (I := I) (fun z => f a z * t a z) x X = _
          rw [DifferentialGeometry.mvfderiv_mul_at X
            ((hf a).mdifferentiable (by norm_num) x)
            ((ht a).mdifferentiable (by norm_num) x)]
        · intro a _
          exact mdifferentiableAt_const.mul
            (((hf a).mdifferentiable (by norm_num) x).mul
              ((ht a).mdifferentiable (by norm_num) x))
      have upd0 (b : Tensor0SSpace 1 I x) :
          form (n + 1) x (Function.update (B x) 0 b) v =
          ∑ a : Fin (n + 1), (-1 : ℝ) ^ a.val *
            (cotangentToCLM (I := I) b) (v a) *
              form n x (Fin.tail (B x)) (a.removeNth v) := by
        rw [cofac]
        simp only [Function.update_self, Fin.tail_update_zero]
      have upds (i : Fin n) (b : Tensor0SSpace 1 I x) :
          form (n + 1) x (Function.update (B x) i.succ b) v =
          ∑ a : Fin (n + 1), (-1 : ℝ) ^ a.val *
            (cotangentToCLM (I := I) (B x 0)) (v a) *
              form n x (Function.update (Fin.tail (B x)) i b) (a.removeNth v) := by
        rw [cofac]
        simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
      have slots : (∑ q : Fin (n + 1), form (n + 1) x (B x)
          (Function.update v q (w q))) =
          ∑ a : Fin (n + 1), (-1 : ℝ) ^ a.val *
            ((cotangentToCLM (I := I) (B x 0)) (w a) *
                form n x (Fin.tail (B x)) (a.removeNth v) +
              (cotangentToCLM (I := I) (B x 0)) (v a) *
                ∑ r : Fin n, form n x (Fin.tail (B x))
                  (Function.update (a.removeNth v) r (w (a.succAbove r)))) := by
        simp_rw [cofac]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Fin.sum_univ_succAbove _ a]
        simp only [Function.update_self, Fin.removeNth_update,
          Function.update_of_ne (Fin.succAbove_ne a _).symm,
          Fin.removeNth_update_succAbove]
        simp only [mul_add, Finset.mul_sum, mul_assoc]
      have factors : (∑ i : Fin (n + 1),
          form (n + 1) x (Function.update (B x) i (β i)) v) =
          ∑ a : Fin (n + 1), (-1 : ℝ) ^ a.val *
            ((cotangentToCLM (I := I) (β 0)) (v a) *
                form n x (Fin.tail (B x)) (a.removeNth v) +
              (cotangentToCLM (I := I) (B x 0)) (v a) *
                ∑ i : Fin n, form n x
                  (Function.update (Fin.tail (B x)) i (β i.succ)) (a.removeNth v)) := by
        erw [Fin.sum_univ_succ, upd0]
        simp_rw [upds, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro a _
          ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro i _
          ring
      rw [hd, factors, slots, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      erw [hdf, hdt]
      dsimp only [f, t, v, w]
      ring
  change mvfderiv (I := I) (fun z => form l z (A z) (fun i => Z i z)) x X =
    (∑ i : Fin l, form l x (Function.update (A x) i
      ((C.multilinear 1) (fun z => A z i) x X))) (fun i => Z i x) +
    ∑ q : Fin l, form l x (A x)
      (Function.update (fun i => Z i x) q (C (Z q) x X))
  rw [ContinuousAlternatingMap.sum_apply]
  exact deriv l A hA Z hZ

private theorem multilinear_ordered_raw_covector_list
    (C : CovariantDerivative I E (TangentSpace I : M → Type _))
    {l : ℕ} (A : (z : M) → Fin l → Tensor0SSpace 1 I z)
    (hA : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))))
    (x : M) (X : TangentSpace I x) :
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (A z)).toContinuousMultilinearMap
    (C.multilinear l) T x X =
      toTensor x ((∑ i : Fin l,
        omega0 x l (Function.update (A x) i
          ((C.multilinear 1) (fun z => A z i) x X))).toContinuousMultilinearMap) := by
  classical
  dsimp only
  ext v
  choose Z hZ using (fun i : Fin l =>
    ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (v i))
  have hT := (contMDiff_ordered_raw_covector_list A hA).2
  have hnative := C.multilinear_apply l (fun i z => Z i z)
    ((hT x).mdifferentiableAt (by norm_num))
    (fun i => (Z i).mdifferentiableAt) X
  have hscalar := mvfderiv_ordered_raw_covector_eval C A hA (fun i z => Z i z)
    (fun i => (Z i).contMDiff) x X
  erw [hscalar, add_sub_cancel_right] at hnative
  have hv : (fun i => Z i x) = v := funext hZ
  erw [hv] at hnative
  exact hnative

private theorem hessian_ordered_raw_covector_list
    (C : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative C ∞]
    {l : ℕ} (A : (z : M) → Fin l → Tensor0SSpace 1 I z)
    (hA : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))))
    (x : M) (X Y : TangentSpace I x) :
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (A z)).toContinuousMultilinearMap
    let nablaA : Fin l → TangentSpace I x → Tensor0SSpace 1 I x := fun i Z =>
      (C.multilinear 1) (fun z => A z i) x Z
    let hessA : Fin l → Tensor0SSpace 1 I x := fun i =>
      (C.multilinear 1).hessian C (fun z => A z i) x X Y
    (C.multilinear l).hessian C T x X Y =
      toTensor x (((∑ i : Fin l,
        omega0 x l (Function.update (A x) i (hessA i))) +
        ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          (omega0 x l (Function.update
            (Function.update (A x) p.1 (nablaA p.1 X)) p.2 (nablaA p.2 Y)) +
           omega0 x l (Function.update
            (Function.update (A x) p.1 (nablaA p.1 Y)) p.2
              (nablaA p.2 X)))).toContinuousMultilinearMap) := by
  classical
  let form (n : ℕ) (z : M) (α : Fin n → Tensor0SSpace 1 I z) :
      (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I z) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (cotangentToCLM (I := I) (α 0)) (rec (fun j : Fin n => α j.succ))) n α
  let K (z : M) := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
  let raw (B : (z : M) → Fin l → Tensor0SSpace 1 I z) (z : M) :
      Tensor0SSpace l I z := K z (form l z (B z)).toContinuousMultilinearMap
  let D := C.multilinear l
  let D1 := C.multilinear 1
  obtain ⟨Ybar, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x Y
  let B (i : Fin l) (z : M) : Tensor0SSpace 1 I z :=
    D1 (fun z => A z i) z (Ybar z)
  have hcov1 : CovariantDerivative.ContMDiffCovariantDerivative D1 ∞ := inferInstance
  have hDA (i : Fin l) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, D1 (fun z => A z i) z⟩ :
        TotalSpace (E →L[ℝ] Tensor0SModel 1 ℝ E)
          (fun z => TangentSpace I z →L[ℝ] Tensor0SSpace 1 I z))) :=
    contMDiffOn_univ.mp
      (hcov1.contMDiff.contMDiff (by exact (hA i).contMDiffOn.of_le (by simp)))
  have hB (i : Fin l) : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, B i z⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))) :=
    (hDA i).clm_bundle_apply Ybar.contMDiff
  let U (i : Fin l) (z : M) := Function.update (A z) i (B i z)
  have hU (i j : Fin l) : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, U i z j⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))) := by
    by_cases h : j = i
    · subst j
      simpa only [U, Function.update_self] using hB i
    · simpa only [U, Function.update_of_ne h] using hA j
  let R (i : Fin l) := raw (U i)
  have hR (i : Fin l) : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun z => (⟨z, R i z⟩ : TotalSpace (Tensor0SModel l ℝ E)
        (fun z : M => Tensor0SSpace l I z))) :=
    (contMDiff_ordered_raw_covector_list (U i) (hU i)).2
  have hraw := (contMDiff_ordered_raw_covector_list A hA).2
  have rawsum (z : M) (f : Fin l → (TangentSpace I z) [⋀^Fin l]→L[ℝ] ℝ) :
      K z (∑ i, f i).toContinuousMultilinearMap =
        ∑ i, K z (f i).toContinuousMultilinearMap := by
    ext v
    erw [Tensor0SSpace.sum_apply]
    change (∑ i, f i) v = ∑ i, f i v
    rw [ContinuousAlternatingMap.sum_apply]
  have hsection : (fun z => D (raw A) z (Ybar z)) = fun z => ∑ i, R i z := by
    funext z
    have h := multilinear_ordered_raw_covector_list C A hA z (Ybar z)
    change D (raw A) z (Ybar z) = K z
      (∑ i, form l z (Function.update (A z) i (B i z))).toContinuousMultilinearMap at h
    erw [rawsum z] at h
    exact h
  have sumrule : ∀ s : Finset (Fin l),
      D (fun z => ∑ i ∈ s, R i z) x X = ∑ i ∈ s, D (R i) x X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (D 0 x) X = 0
      rw [CovariantDerivative.zero]
      rfl
    | @insert i s his ih =>
      have hs : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
          (fun z => (⟨z, ∑ j ∈ s, R j z⟩ : TotalSpace (Tensor0SModel l ℝ E)
            (fun z : M => Tensor0SSpace l I z))) :=
        ContMDiff.sum_section (fun j _ => hR j)
      have hadd := D.isCovariantDerivativeOnUniv.add
        ((hR i x).mdifferentiableAt (by norm_num))
        ((hs x).mdifferentiableAt (by norm_num))
      have hfun : (fun z => ∑ j ∈ insert i s, R j z) =
          R i + (fun z => ∑ j ∈ s, R j z) := by
        funext z
        simp only [Finset.sum_insert his, Pi.add_apply]
      erw [hfun, hadd]
      change D (R i) x X + D (fun z => ∑ j ∈ s, R j z) x X = _
      rw [ih, Finset.sum_insert his]
  have hH := D.hessian_apply_of_contMDiffAt
    (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞) C
    ((hraw x).of_le (by norm_num)) Ybar.mdifferentiableAt X
  have hHeq : D.hessian C (raw A) x X Y =
      D (fun z => D (raw A) z (Ybar z)) x X - D (raw A) x (C Ybar x X) := by
    simpa only [hY] using hH
  have hAi (i : Fin l) : D1.hessian C (fun z => A z i) x X Y =
      D1 (B i) x X - D1 (fun z => A z i) x (C Ybar x X) := by
    simpa only [hY] using D1.hessian_apply_of_contMDiffAt
      (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D1 ∞) C
      ((hA i x).of_le (by norm_num)) Ybar.mdifferentiableAt X
  let HX (i : Fin l) : Tensor0SSpace 1 I x := D1.hessian C (fun z => A z i) x X Y
  let DX (i : Fin l) : Tensor0SSpace 1 I x := D1 (fun z => A z i) x X
  let DY (i : Fin l) : Tensor0SSpace 1 I x := D1 (fun z => A z i) x Y
  have hBx (i : Fin l) : B i x = DY i := by
    dsimp only [B, DY]
    rw [hY]
  ext v
  change (D.hessian C (raw A) x X Y) v =
    ((∑ i : Fin l, form l x (Function.update (A x) i (HX i))) +
      ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
        (form l x (Function.update (Function.update (A x) p.1 (DX p.1)) p.2 (DY p.2)) +
         form l x (Function.update (Function.update (A x) p.1 (DY p.1)) p.2 (DX p.2)))) v
  let diag (i : Fin l) : ℝ := form l x
    (Function.update (A x) i (D1 (B i) x X)) v
  let corr (i : Fin l) : ℝ := form l x
    (Function.update (A x) i (D1 (fun z => A z i) x (C Ybar x X))) v
  let S (i j : Fin l) : ℝ := form l x
    (Function.update (Function.update (A x) i (B i x)) j (DX j)) v
  have hDR (i : Fin l) : (D (R i) x X) v =
      ∑ j : Fin l, if j = i then diag i else S i j := by
    have h := multilinear_ordered_raw_covector_list C (U i) (hU i) x X
    have he := congrArg (fun t : Tensor0SSpace l I x => t v) h
    change (D (R i) x X) v =
      (∑ j, form l x (Function.update (U i x) j (D1 (fun z => U i z j) x X))) v at he
    rw [ContinuousAlternatingMap.sum_apply] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j = i
    · subst j
      have hfield : (fun z => U i z i) = B i := by
        funext z
        exact Function.update_self ..
      erw [hfield]
      simp only [U, diag, eq_self, ite_true]
      erw [Function.update_idem]
    · have hfield : (fun z => U i z j) = fun z => A z j := by
        funext z
        exact Function.update_of_ne hij ..
      erw [hfield]
      simp [hij, U, S, DX]
  have splitdiag (i : Fin l) :
      (∑ j : Fin l, if j = i then diag i else S i j) =
        diag i + ∑ j : Fin l, if j = i then 0 else S i j := by
    have he (j : Fin l) : (if j = i then diag i else S i j) =
        (if j = i then diag i else 0) + (if j = i then 0 else S i j) := by
      by_cases h : j = i <;> simp [h]
    simp_rw [he, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have pair : (∑ i : Fin l, ∑ j : Fin l, if j = i then 0 else S i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
        (S p.1 p.2 + S p.2 p.1) := by
    have he (i j : Fin l) : (if j = i then 0 else S i j) =
        (if i < j then S i j else 0) + (if j < i then S i j else 0) := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hne : j ≠ i := (ne_of_lt hlt).symm
        have hn : ¬ j < i := not_lt_of_ge hlt.le
        simp only [hne, hlt, hn, ite_false, ite_true, add_zero]
      · simp only [lt_self_iff_false, ite_true, ite_false, add_zero]
      · have hne : j ≠ i := ne_of_lt hgt
        have hn : ¬ i < j := not_lt_of_ge hgt.le
        simp only [hne, hgt, hn, ite_false, ite_true, zero_add]
    simp_rw [he, Finset.sum_add_distrib]
    rw [← Finset.sum_product (Finset.univ : Finset (Fin l)) Finset.univ
      (fun p : Fin l × Fin l => if p.1 < p.2 then S p.1 p.2 else 0)]
    rw [← Finset.sum_product (Finset.univ : Finset (Fin l)) Finset.univ
      (fun p : Fin l × Fin l => if p.2 < p.1 then S p.1 p.2 else 0)]
    simp only [Finset.univ_product_univ]
    have hswap : (∑ p : Fin l × Fin l, if p.2 < p.1 then S p.1 p.2 else 0) =
        ∑ p : Fin l × Fin l, if p.1 < p.2 then S p.2 p.1 else 0 := by
      exact (Equiv.sum_comp (Equiv.prodComm (Fin l) (Fin l))
        (fun p => if p.2 < p.1 then S p.1 p.2 else 0)).symm
    rw [hswap]
    simp only [Finset.sum_filter]
  have diagonal (i : Fin l) : diag i - corr i =
      form l x (Function.update (A x) i (HX i)) v := by
    have hl : IsLinearMap ℝ (fun b : Tensor0SSpace 1 I x =>
        form l x (Function.update (A x) i b)) := ordered_raw_update_isLinearMap x (A x) i
    have h := congrArg (fun a : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ => a v)
      (hl.map_sub (D1 (B i) x X) (D1 (fun z => A z i) x (C Ybar x X)))
    change form l x (Function.update (A x) i
      (D1 (B i) x X - D1 (fun z => A z i) x (C Ybar x X))) v = diag i - corr i at h
    erw [← hAi i] at h
    exact h.symm
  have hcalc : (D.hessian C (raw A) x X Y) v =
      (∑ i, diag i) - (∑ i, corr i) +
        ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          (S p.1 p.2 + S p.2 p.1) := by
    rw [hHeq, hsection]
    have hc := multilinear_ordered_raw_covector_list C A hA x (C Ybar x X)
    have hcv := congrArg (fun t : Tensor0SSpace l I x => t v) hc
    change (D (raw A) x (C Ybar x X)) v = (∑ i,
      form l x (Function.update (A x) i (D1 (fun z => A z i) x (C Ybar x X)))) v at hcv
    rw [ContinuousAlternatingMap.sum_apply] at hcv
    change (D (fun z => ∑ i, R i z) x X) v - (D (raw A) x (C Ybar x X)) v = _
    erw [sumrule Finset.univ]
    erw [Tensor0SSpace.sum_apply]
    have hrulesum : (∑ i, (D (R i) x X) v) =
        ∑ i, (diag i + ∑ j : Fin l, if j = i then 0 else S i j) :=
      Finset.sum_congr rfl (fun i _ => (hDR i).trans (splitdiag i))
    erw [hrulesum, hcv, Finset.sum_add_distrib, pair]
    dsimp only [corr]
    ring
  erw [hcalc, ← Finset.sum_sub_distrib]
  erw [Finset.sum_congr rfl (fun i _ => diagonal i)]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [S, hBx]
  rw [Function.update_comm (ne_of_gt (Finset.mem_filter.mp hp).2)]
  exact add_comm _ _

private theorem ordered_hessian_diagonal_eval
    (C : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative C ∞]
    {l : ℕ} (A : (z : M) → Fin l → Tensor0SSpace 1 I z)
    (hA : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))))
    (x : M) (X : TangentSpace I x) (v : Fin l → TangentSpace I x) :
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (A z)).toContinuousMultilinearMap
    let NA : Fin l → Tensor0SSpace 1 I x := fun i =>
      (C.multilinear 1) (fun z => A z i) x X
    let HA : Fin l → Tensor0SSpace 1 I x := fun i =>
      (C.multilinear 1).hessian C (fun z => A z i) x X X
    (C.multilinear l).hessian C T x X X v =
      (∑ i : Fin l, omega0 x l (Function.update (A x) i (HA i)) v) +
        (2 : ℝ) * (∑ p ∈
          (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
            omega0 x l (Function.update
              (Function.update (A x) p.1 (NA p.1)) p.2 (NA p.2)) v) := by
  classical
  let form (n : ℕ) (z : M) (α : Fin n → Tensor0SSpace 1 I z) :
      (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I z) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (cotangentToCLM (I := I) (α 0)) (rec (fun j : Fin n => α j.succ))) n α
  let K (z : M) := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
  let raw (z : M) : Tensor0SSpace l I z := K z (form l z (A z)).toContinuousMultilinearMap
  let D := C.multilinear l
  let D1 := C.multilinear 1
  let HF (i : Fin l) : Tensor0SSpace 1 I x := D1.hessian C (fun z => A z i) x X X
  let NF (i : Fin l) : Tensor0SSpace 1 I x := D1 (fun z => A z i) x X
  change (D.hessian C raw x X X) v =
    (∑ i : Fin l, form l x (Function.update (A x) i (HF i)) v) +
      (2 : ℝ) * (∑ p ∈
        (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          form l x (Function.update (Function.update (A x) p.1 (NF p.1)) p.2 (NF p.2)) v)
  have h := hessian_ordered_raw_covector_list C A hA x X X
  have he := congrArg (fun t : Tensor0SSpace l I x => t v) h
  change (D.hessian C raw x X X) v =
    ((∑ i : Fin l, form l x (Function.update (A x) i (HF i))) +
      ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
        (form l x (Function.update (Function.update (A x) p.1 (NF p.1)) p.2 (NF p.2)) +
         form l x (Function.update (Function.update (A x) p.1 (NF p.1)) p.2 (NF p.2)))) v at he
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    Finset.sum_add_distrib] at he
  rw [he]
  ring

variable [I.Boundaryless]

private theorem native_tensor_raw_trace
    (g : SmoothRiemannianMetric I M) {n : ℕ}
    (σ : (z : M) → Bundle.continuousMultilinearMap ℝ n E (TangentSpace I) z)
    (hσ : ContMDiff I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)) ∞
      (fun z => (⟨z, σ z⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ n E (TangentSpace I))))) (x : M) :
    rawBundleConnLap g ((LeviCivita g).multilinear n) σ x =
      ∑ m : Fin (Module.finrank ℝ E),
        ((LeviCivita g).multilinear n).hessian (LeviCivita g) σ x
          (smoothOrthoFrame g x m x) (smoothOrthoFrame g x m x) := by
  classical
  rw [rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro m _
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le m.val) m.isLt)⟩
  exact (((LeviCivita g).multilinear n).hessian_apply_of_contMDiffAt
    (CovariantDerivative.multilinear_contMDiff (LeviCivita g) n) (LeviCivita g)
    (hσ.contMDiffAt.of_le (by norm_num))
    ((smoothOrthoFrame_smooth g x m).mdifferentiableAt (by simp))
    (smoothOrthoFrame g x m x)).symm

private theorem rawBundleConnLap_ordered_raw_covector_list
    (g : SmoothRiemannianMetric I M) {l : ℕ}
    (A : (z : M) → Fin l → Tensor0SSpace 1 I z)
    (hA : ∀ i : Fin l, ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z)))) (x : M) :
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (A z)).toContinuousMultilinearMap
    let nablaA : Fin l → TangentSpace I x → Tensor0SSpace 1 I x := fun i X =>
      ((LeviCivita g).multilinear 1)
        (fun z => A z i) x X
    let pairSum : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      ∑ m : Fin (Module.finrank ℝ E),
        ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          omega0 x l (Function.update
            (Function.update (A x) p.1
              (nablaA p.1 (smoothOrthoFrame g x m x))) p.2
              (nablaA p.2 (smoothOrthoFrame g x m x)))
    let lapA : Fin l → Tensor0SSpace 1 I x := fun i =>
      rawBundleConnLap g ((LeviCivita g).multilinear 1) (fun z => A z i) x
    rawBundleConnLap g ((LeviCivita g).multilinear l) T x =
      toTensor x ((∑ i : Fin l,
        omega0 x l (Function.update (A x) i (lapA i))) +
          (2 : ℝ) • pairSum).toContinuousMultilinearMap := by
  classical
  extract_lets (config := { descend := false }) q0 omega0 K raw NA pairs LF
  let form (n : ℕ) (z : M) (a : Fin n → Tensor0SSpace 1 I z) := omega0 z n a
  let C : CovariantDerivative I E (TangentSpace I : M → Type _) := LeviCivita g
  let _ : CovariantDerivative.ContMDiffCovariantDerivative C ∞ := LeviCivita_isContMDiff g
  let D := C.multilinear l
  let D1 := C.multilinear 1
  let _ : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    CovariantDerivative.multilinear_contMDiff C l
  let _ : CovariantDerivative.ContMDiffCovariantDerivative D1 ∞ :=
    CovariantDerivative.multilinear_contMDiff C 1
  let e (m : Fin (Module.finrank ℝ E)) := smoothOrthoFrame g x m x
  let HF (i : Fin l) (m : Fin (Module.finrank ℝ E)) : Tensor0SSpace 1 I x :=
    D1.hessian C (fun z => A z i) x (e m) (e m)
  let NF (i : Fin l) (m : Fin (Module.finrank ℝ E)) : Tensor0SSpace 1 I x :=
    NA i (e m)
  have hraw : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun z => (⟨z, raw z⟩ : TotalSpace (Tensor0SModel l ℝ E)
        (fun z : M => Tensor0SSpace l I z))) :=
    (contMDiff_ordered_raw_covector_list A hA).2
  have htrace : rawBundleConnLap g D raw x =
      ∑ m : Fin (Module.finrank ℝ E), D.hessian C raw x (e m) (e m) :=
    native_tensor_raw_trace g raw hraw x
  have hfactortrace (i : Fin l) : LF i = ∑ m : Fin (Module.finrank ℝ E), HF i m :=
    native_tensor_raw_trace g (fun z => A z i) (hA i) x
  apply tensor0SSpace_ext l x
  intro v
  change (rawBundleConnLap g D raw x) v =
    ((∑ i : Fin l, form l x (Function.update (A x) i (LF i))) +
      (2 : ℝ) • (∑ m : Fin (Module.finrank ℝ E),
        ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          form l x (Function.update
            (Function.update (A x) p.1 (NF p.1 m)) p.2 (NF p.2 m)))) v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hH (m : Fin (Module.finrank ℝ E)) :
      (D.hessian C raw x (e m) (e m)) v =
        (∑ i : Fin l, form l x (Function.update (A x) i (HF i m)) v) +
          (2 : ℝ) * (∑ p ∈
            (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
              form l x (Function.update
                (Function.update (A x) p.1 (NF p.1 m)) p.2 (NF p.2 m)) v) := by
    exact ordered_hessian_diagonal_eval C A hA x (e m) v
  have hdiag : (∑ m : Fin (Module.finrank ℝ E),
      ∑ i : Fin l, form l x (Function.update (A x) i (HF i m)) v) =
      ∑ i : Fin l, form l x (Function.update (A x) i (LF i)) v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    erw [hfactortrace i]
    exact (ordered_raw_update_sum_eval x (A x) i (HF i) v).symm
  have hsum : (∑ m : Fin (Module.finrank ℝ E),
      D.hessian C raw x (e m) (e m)) v =
      ∑ m : Fin (Module.finrank ℝ E), (D.hessian C raw x (e m) (e m)) v :=
    Tensor0SSpace.sum_apply Finset.univ l x
      (fun m => D.hessian C raw x (e m) (e m)) v
  have hleft := (congrArg (fun t : Tensor0SSpace l I x => t v) htrace).trans hsum
  refine hleft.trans ?_
  erw [Finset.sum_congr rfl (fun m _ => hH m)]
  rw [Finset.sum_add_distrib, hdiag, ← Finset.mul_sum]

/-- The positive native rough trace of the original ordered differential prefix. -/
theorem rawBundleConnLap_ordered_differential_prefix
    (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (y : Fin k → M → ℝ) (hl : l ≤ k)
    (hy : ∀ i : Fin l, ContMDiff I 𝓘(ℝ) ∞ (y (Fin.castLE hl i))) (x : M) :
    let df0 : (z : M) → Fin l → Tensor0SSpace 1 I z := fun z i =>
      differential1FormFun (I := I) (y (Fin.castLE hl i)) z
    let q0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun _z => cotangentToCLM (I := I)
    let omega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let toTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let T : (z : M) → Tensor0SSpace l I z := fun z =>
      toTensor z (omega0 z l (df0 z)).toContinuousMultilinearMap
    let nablaDf : Fin l → TangentSpace I x → Tensor0SSpace 1 I x := fun i X =>
      ((LeviCivita g).multilinear 1)
        (fun z => df0 z i) x X
    let pairSum : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      ∑ m : Fin (Module.finrank ℝ E),
        ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          omega0 x l (Function.update
            (Function.update (df0 x) p.1
              (nablaDf p.1 (smoothOrthoFrame g x m x))) p.2
              (nablaDf p.2 (smoothOrthoFrame g x m x)))
    let lapDf : Fin l → Tensor0SSpace 1 I x := fun i =>
      rawBundleConnLap g ((LeviCivita g).multilinear 1) (fun z => df0 z i) x
    rawBundleConnLap g ((LeviCivita g).multilinear l) T x =
      toTensor x ((∑ i : Fin l,
        omega0 x l (Function.update (df0 x) i (lapDf i))) +
          (2 : ℝ) • pairSum).toContinuousMultilinearMap := by
  let A (z : M) (i : Fin l) : Tensor0SSpace 1 I z :=
    differential1FormFun (I := I) (y (Fin.castLE hl i)) z
  have hA (i : Fin l) : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun z => (⟨z, A z i⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun z : M => Tensor0SSpace 1 I z))) :=
    (duSec (I := I) (y (Fin.castLE hl i)) (hy i)).contMDiff
  exact rawBundleConnLap_ordered_raw_covector_list g A hA x

end DifferentialGeometry.Geometry.Operator
