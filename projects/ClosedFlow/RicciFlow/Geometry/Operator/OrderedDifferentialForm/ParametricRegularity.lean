/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.ParametricWithinRegularity
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Tensor.Alternating.Wedge
import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.Calculus.ContDiff.Comp

import DifferentialGeometry.Tensor.Multilinear.PredualBasis
/-! # Joint relative regularity of ordered spatial differential forms

The literal ordered wedge of the actual spatial differentials is smooth over
`Prod.snd` on the same arbitrary time set times an open spatial set. The native
alternating bundle topology is fixed throughout. No time derivative is taken.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Tensor.Coordinates
open Filter

private theorem covectorWedge_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (α : F →L[ℝ] ℝ) (β : F [⋀^Fin n]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (ContinuousAlternatingMap.covectorWedge α β).compContinuousLinearMap L =
      ContinuousAlternatingMap.covectorWedge (α.comp L) (β.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.covectorWedge, ContinuousAlternatingMap.uncurryFin_apply]
  apply Finset.sum_congr rfl
  intro k _
  rfl

section ActualOrderedField
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual ordered spatial differentials are jointly smooth on the original relative domain. -/
theorem contMDiffOn_ordered_differentialForm
    {J : Set ℝ} {U : Set M} (hU : IsOpen U) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (J ×ˢ U)) :
    let Ω : (p : ℝ × M) → (TangentSpace I p.2) [⋀^Fin l]→L[ℝ] ℝ :=
      fun p =>
        let df0 : Fin l → Tensor0SSpace 1 I p.2 :=
          fun i => differential1FormFun (I := I) (f i p.1) p.2
        let q0 : Tensor0SSpace 1 I p.2 → (TangentSpace I p.2 →L[ℝ] ℝ) :=
          cotangentToCLM (I := I)
        (Nat.rec
          (motive := fun n => (Fin n → Tensor0SSpace 1 I p.2) →
            (TangentSpace I p.2) [⋀^Fin n]→L[ℝ] ℝ)
          (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
            (TangentSpace I p.2) (Fin 0) 1)
          (fun n rec α => ContinuousAlternatingMap.covectorWedge
            (q0 (α 0)) (rec (fun i : Fin n => α i.succ))) l df0)
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, Ω p⟩ :
        TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin l) E
            (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ))))
      (J ×ˢ U) := by
  classical
  let form (n : ℕ) (p : ℝ × M) (α : Fin n → Tensor0SSpace 1 I p.2) :
      (TangentSpace I p.2) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I p.2) →
        (TangentSpace I p.2) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I p.2) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (cotangentToCLM (I := I) (α 0)) (rec (fun i : Fin n => α i.succ))) n α
  change ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, form l p
      (fun i => differential1FormFun (I := I) (f i p.1) p.2)⟩ :
      TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin l) E
          (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)))) (J ×ˢ U)
  induction l with
  | zero =>
    intro p _
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    simp only [continuousAlternatingMap_trivializationAt_apply]
    have heq : (fun q : ℝ × M =>
        (form 0 q (fun i => differential1FormFun (I := I) (f i q.1) q.2)).compContinuousLinearMap
          ((trivializationAt E (TangentSpace I : M → Type _) p.2).symmL ℝ q.2)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
      funext q
      ext v
      rfl
    rw [heq]
    exact contMDiffWithinAt_const
  | succ n ih =>
    intro p hp
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    let V : Set M := U ∩ coordinateFrameSet (I := I) p.2
    have hV : IsOpen V := hU.inter (coordinateFrameSet_open (I := I) p.2)
    have hpV : p ∈ J ×ˢ V := ⟨hp.1, hp.2, coordinateFrameAt_mem (I := I) p.2⟩
    let b := Module.finBasis ℝ E
    let c (a : Fin (Module.finrank ℝ E)) (q : ℝ × M) : ℝ :=
      mvfderiv I (f 0 q.1) q.2 (coordinateFrameAt (I := I) p.2 a q.2)
    let A (q : ℝ × M) : E →L[ℝ] ℝ := ∑ a, c a q • b.cDualBasis a
    have hc (a : Fin (Module.finrank ℝ E)) :
        ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (c a) (J ×ˢ V) :=
      contMDiffOn_partial_mvfderiv_apply hV
        ((hf 0).mono (fun _ hq => ⟨hq.1, hq.2.1⟩))
        (((coordinateFrameAt_isLocalFrame (I := I) p.2).contMDiffOn a).mono
          (fun _ hq => hq.2))
    have hA : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ A (J ×ˢ V) :=
      contMDiffOn_finsetSum (fun a _ => (hc a).smul contMDiffOn_const)
    have hAeq (q : ℝ × M) (hq : q ∈ J ×ˢ V) :
        A q = (cotangentToCLM (I := I)
          (differential1FormFun (I := I) (f 0 q.1) q.2)).comp
            ((trivializationAt E (TangentSpace I : M → Type _) p.2).symmL ℝ q.2) := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro a
      change (∑ i, c i q • b.cDualBasis i) (b a) = _
      simp only [sum_apply, smul_apply,
        Module.Basis.cDualBasis_apply_self, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change mvfderiv I (f 0 q.1) q.2 (coordinateFrameAt (I := I) p.2 a q.2) =
        differential1FormFun (I := I) (f 0 q.1) q.2 (fun _ =>
          (trivializationAt E (TangentSpace I : M → Type _) p.2).symmL ℝ q.2 (b a))
      rw [differential1FormFun_apply_eq_mvfderiv]
      congr 1
      have hsource : q.2 ∈ (chartAt H p.2).source := by
        simpa [coordinateFrameSet, coordinateTrivializationAt] using hq.2.2
      rw [coordinateFrameAt_apply_of_mem (I := I) hq.2.2 a]
      exact congrArg (fun L : E →L[ℝ] TangentSpace I q.2 => L (b a))
        (TangentBundle.symmL_trivializationAt (I := I) (𝕜 := ℝ) hsource).symm
    let tail (q : ℝ × M) := form n q
      (fun i => differential1FormFun (I := I) (f i.succ q.1) q.2)
    let B (q : ℝ × M) : E [⋀^Fin n]→L[ℝ] ℝ :=
      (tail q).compContinuousLinearMap
        ((trivializationAt E (TangentSpace I : M → Type _) p.2).symmL ℝ q.2)
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ) p hp
    rw [Bundle.contMDiffWithinAt_totalSpace] at htail
    have hB : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ) ∞
        B (J ×ˢ U) p := by
      simpa only [continuousAlternatingMap_trivializationAt_apply] using htail.2
    have hprod := (hA p hpV).prodMk_space (hB.mono (fun _ hq => ⟨hq.1, hq.2.1⟩))
    have hsmul := (isBoundedBilinearMap_smulRight (𝕜 := ℝ)
      (E := E) (F := E [⋀^Fin n]→L[ℝ] ℝ)).contDiff.comp_contMDiffWithinAt hprod
    have hrec := (ContinuousAlternatingMap.uncurryFinCLM
      (𝕜 := ℝ) (E := E) (F := ℝ) (n := n)).contMDiffAt.comp_contMDiffWithinAt p hsmul
    have hcoord : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ, E [⋀^Fin (n + 1)]→L[ℝ] ℝ) ∞
        (fun q : ℝ × M =>
          (trivializationAt (E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
            (Bundle.continuousAlternatingMap ℝ (Fin (n + 1)) E
              (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ)) p.2
              ⟨q.2, form (n + 1) q
                (fun i => differential1FormFun (I := I) (f i q.1) q.2)⟩).2)
        (J ×ˢ V) p := by
      apply hrec.congr_of_eventuallyEq_of_mem ?_ hpV
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [continuousAlternatingMap_trivializationAt_apply]
      change (ContinuousAlternatingMap.covectorWedge
          (cotangentToCLM (I := I) (differential1FormFun (I := I) (f 0 q.1) q.2))
          (tail q)).compContinuousLinearMap
            ((trivializationAt E (TangentSpace I : M → Type _) p.2).symmL ℝ q.2) =
          ContinuousAlternatingMap.covectorWedge (A q) (B q)
      rw [covectorWedge_pullback, hAeq q hq]
    apply hcoord.congr_set
    have hevent : ∀ᶠ q : ℝ × M in 𝓝 p,
        q.2 ∈ coordinateFrameSet (I := I) p.2 :=
      continuous_snd.continuousAt.preimage_mem_nhds
        ((coordinateFrameSet_open (I := I) p.2).mem_nhds
          (coordinateFrameAt_mem (I := I) p.2))
    filter_upwards [hevent] with q hq
    simp only [Set.mem_prod, V, Set.mem_inter_iff]
    exact propext (and_congr_right (fun _ => and_iff_left hq))

end ActualOrderedField
end DifferentialGeometry.Geometry.Operator
