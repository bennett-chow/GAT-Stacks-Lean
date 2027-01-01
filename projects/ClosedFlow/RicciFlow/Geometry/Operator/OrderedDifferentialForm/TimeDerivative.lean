/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Tensor.Alternating.Wedge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Ordered differential forms: within time derivative

The whole fixed-fiber tensor derivative precedes the symbolic Ricci-slot evaluation.
This makes no arbitrary-family metric-compatibility or heat-equation assertion.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

universe uE uH uM

namespace DifferentialGeometry.PDE.RicciFlow
section FiniteCalculus
variable {V C : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

private def orderedValue (q : C → (V →L[ℝ] ℝ)) :
    ∀ n : ℕ, (Fin n → C) → V [⋀^Fin n]→L[ℝ] ℝ :=
  Nat.rec
    (motive := fun n => (Fin n → C) → V [⋀^Fin n]→L[ℝ] ℝ)
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1)
    (fun n rec α => ContinuousAlternatingMap.covectorWedge
      (q (α 0)) (rec (fun i : Fin n => α i.succ)))

private theorem prefix_deriv (q : C → (V →L[ℝ] ℝ))
    (Q : C →L[ℝ] (V →L[ℝ] ℝ)) (hQ : ∀ a, Q a = q a)
    (n : ℕ) (a : ℝ → Fin n → C) (b : Fin n → C) (J : Set ℝ) (t : ℝ)
    (ha : ∀ i, HasDerivWithinAt (fun r => a r i) (b i) J t) :
    HasDerivWithinAt (fun r => orderedValue q n (a r))
      (∑ i : Fin n, orderedValue q n (Function.update (a t) i (b i))) J t := by
  induction n with
  | zero => simpa [orderedValue] using
      (hasDerivWithinAt_const t J (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1))
  | succ n ih =>
    let B := ContinuousLinearMap.smulRightL ℝ V (V [⋀^Fin n]→L[ℝ] ℝ)
    let U := ContinuousAlternatingMap.uncurryFinCLM (𝕜 := ℝ) (E := V) (F := ℝ) (n := n)
    have hhead : HasDerivWithinAt (fun r => q (a r 0)) (q (b 0)) J t := by
      simpa only [Function.comp_def, hQ] using Q.hasFDerivAt.comp_hasDerivWithinAt t (ha 0)
    have htail := ih (fun r i => a r i.succ) (fun i => b i.succ)
      (fun i => ha i.succ)
    have hbil := ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := B) hhead htail
    have hder := U.hasFDerivAt.comp_hasDerivWithinAt t hbil
    have hheadUpdate : (fun i : Fin n => Function.update (a t) 0 (b 0) i.succ) =
        (fun i : Fin n => a t i.succ) := by
      funext i
      simp
    have htailUpdate (j : Fin n) :
        (fun i : Fin n => Function.update (a t) j.succ (b j.succ) i.succ) =
          Function.update (fun i : Fin n => a t i.succ) j (b j.succ) := by
      funext i
      by_cases h : i = j
      · subst i; simp
      · have hs : i.succ ≠ j.succ := fun hh => h (Fin.succ_injective _ hh)
        simp [Function.update_of_ne h, Function.update_of_ne hs]
    have hsum : (∑ i : Fin (n + 1), orderedValue q (n + 1) (Function.update (a t) i (b i))) =
        U (B (q (b 0)) (orderedValue q n (fun i => a t i.succ))) +
          U (B (q (a t 0))
            (∑ i : Fin n, orderedValue q n
              (Function.update (fun j : Fin n => a t j.succ) i (b i.succ)))) := by
      rw [Fin.sum_univ_succ]
      simp only [orderedValue, Function.update_self, hheadUpdate]
      rw [map_sum, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [htailUpdate]
      simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm]
      rfl
    apply hder.congr_deriv
    rw [hsum]
    change U (B (q (a t 0)) _ + B (q (b 0)) _) = _
    rw [map_add]
    exact add_comm _ _

end FiniteCalculus

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- Ordinary derivative of the literal ordered prefix and evaluation of
its existing Ricci-slot corrected time derivative. This is not a metric-compatibility
or heat-equation assertion for an arbitrary metric family. -/
theorem covariantTimeDerivWithin_ordered_prefix_eval
    (g : ℝ → SmoothRiemannianMetric I M)
    {k l : ℕ} (y : Fin k → ℝ → M → ℝ) (hl : l ≤ k)
    (J : Set ℝ) (t : ℝ) (hJ : UniqueDiffWithinAt ℝ J t) (x : M)
    (hdy : ∀ i : Fin l,
      HasDerivWithinAt
        (fun r => differential1FormFun (I := I) (y (Fin.castLE hl i) r) x)
        (differential1FormFun (I := I)
          (fun z => derivWithin (fun r => y (Fin.castLE hl i) r z) J t) x) J t) :
    let ydot : Fin k → M → ℝ := fun i z =>
      derivWithin (fun r => y i r z) J t
    let df0 : ℝ → Fin l → Tensor0SSpace 1 I x := fun r i =>
      differential1FormFun (I := I) (y (Fin.castLE hl i) r) x
    let dfDot : Fin l → Tensor0SSpace 1 I x := fun i =>
      differential1FormFun (I := I) (ydot (Fin.castLE hl i)) x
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
    let Ω : ℝ → (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      fun r => omega0 l (df0 r)
    let Ωdot : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      ∑ i : Fin l, omega0 l (Function.update (df0 t) i (dfDot i))
    let toTensor := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
    let T : ℝ → Tensor0SSpace l I x := fun r =>
      toTensor (Ω r).toContinuousMultilinearMap
    HasDerivWithinAt T (toTensor Ωdot.toContinuousMultilinearMap) J t ∧
    ∀ v : Fin l → TangentSpace I x,
      covariantTimeDerivWithin g T J t v =
        Ωdot v + ∑ q : Fin l,
          Ω t (Function.update v q (ricciSharp (g t) x (v q)))
 := by
  dsimp only
  let unary := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
  let Q : Tensor0SSpace 1 I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.comp
      unary.toContinuousLinearEquiv.toContinuousLinearMap
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).toContinuousLinearMap
  have hQ (α : Tensor0SSpace 1 I x) : Q α = cotangentToCLM (I := I) α := by
    ext v
    change α (Fin.snoc 0 v) = α (fun _ => v)
    congr 1
  have hΩ := prefix_deriv (cotangentToCLM (I := I)) Q hQ l
    (fun r i => differential1FormFun (I := I) (y (Fin.castLE hl i) r) x)
    (fun i => differential1FormFun (I := I)
      (fun z => derivWithin (fun r => y (Fin.castLE hl i) r z) J t) x) J t hdy
  let K := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm.toContinuousLinearMap.comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI
      (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (ι := Fin l)).toContinuousLinearMap
  have hT := K.hasFDerivAt.comp_hasDerivWithinAt t hΩ
  refine ⟨hT, ?_⟩
  intro v
  refine (congrArg (fun U : Tensor0SSpace l I x =>
    (U + ricciTimeCorrection (g t) (K (orderedValue (cotangentToCLM (I := I)) l
      (fun i => differential1FormFun (I := I) (y (Fin.castLE hl i) t) x)))) v)
    (hT.derivWithin hJ)).trans ?_
  change _ + ricciTimeCorrection (g t) _ v = _
  rw [ricciTimeCorrection_apply]
  rfl

end DifferentialGeometry.PDE.RicciFlow
