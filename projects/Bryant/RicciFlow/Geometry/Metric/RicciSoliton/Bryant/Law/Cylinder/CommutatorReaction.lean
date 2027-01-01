/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.StabilityReaction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ActionSlots

/-! # Curvature contraction for the derivative commutator

The smooth reaction is a finite sum of doubly contracted curvature products,
one for each original tensor slot. Its equality to the geometric commutator
is independent of the choice of orthonormal basis. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Contract the curvature into each original covariant slot of a derivative. -/
def commutatorReaction (g : SmoothRiemannianMetric I₄ M) {k : ℕ}
    (D : Field (k + 1)) : Field (k + 1) :=
  (-2 : ℝ) • ∑ q : Fin k, doubleContract g (actionPermutation q) (metricRm04 g) D

omit [T3Space M] [IsManifold I₄ ∞ M] in
private theorem trace_as_cons {k : ℕ} {x : M} (v w : TangentSpace I₄ x)
    (vs : Fin k → TangentSpace I₄ x) :
    metricTraceInput (I := I₄) v w vs = Fin.cons v (Fin.cons w vs) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

private theorem contracted_slot (g : SmoothRiemannianMetric I₄ M) {k : ℕ}
    (D : Field (k + 1)) (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (q : Fin k)
    (v : TangentSpace I₄ x) (vs : Fin k → TangentSpace I₄ x) :
    doubleContract g (actionPermutation q) (metricRm04 g) D x (Fin.cons v vs) =
      ∑ i, D x (Fin.cons (e i) (Function.update vs q
        (riemannOp (LeviCivita g) x (e i) v (vs q)))) := by
  rw [doubleContract_frame g _ _ _ x e he]
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let L := (D x).toMultilinearMap.toLinearMap (Fin.cons (e i) vs) q.succ
  have hl (Z : TangentSpace I₄ x) : L Z = D x (Fin.cons (e i) (Function.update vs q Z)) := by
    change D x (Function.update (Fin.cons (e i) vs) q.succ Z) = _
    rw [← Fin.cons_update]
  rw [← hl,riemannOp_eq_sum_orthonormal g x e he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨hr,hd⟩ := actionPermutation_slots q (e j) (e i) v vs
  simp only [trace_as_cons]
  rw [hr,hd,map_smul,hl,smul_eq_mul]
  rfl

/-- The commutator as a global smooth field equality on any steady soliton. -/
theorem weightedRoughField_covariantDerivative (hs : gradientRicciSoliton g p 0)
    {k : ℕ} (A : Field k) :
    weightedRoughField g p (metricNabla0S g A) =
      metricNabla0S g (weightedRoughField g p A) + commutatorReaction g (metricNabla0S g A) := by
  apply DFunLike.ext _ _ fun x => ?_
  apply ContinuousMultilinearMap.ext
  intro z
  let vs := Fin.tail z
  have hz : Fin.cons (z 0) vs = z := Fin.cons_self_tail z
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  have h := steady_weighted_commutator hs A x e he (z 0) vs
  rw [hz] at h
  rw [weightedRoughField_apply]
  change _ = metricNabla0S g (weightedRoughField g p A) x z + commutatorReaction g _ x z
  apply (sub_eq_iff_eq_add.mp ?_).trans (add_comm (commutatorReaction g _ x z) _)
  refine h.trans ?_
  change -2 * _ = -2 * ((∑ q, doubleContract g (actionPermutation q) (metricRm04 g) _) x z)
  congr 1
  rw [Finset.sum_comm, ← hz]
  have heval {ι : Type} (s : Finset ι) (U : ι → Field (k + 1))
      (zz : Fin (k+1) → TangentSpace I₄ x) :
      (∑ i ∈ s, U i) x zz = ∑ i ∈ s, U i x zz := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      change U i x zz + (∑ j ∈ s, U j) x zz = _
      rw [ih]
  refine Eq.trans ?_ (heval Finset.univ
    (fun q : Fin k => doubleContract g (actionPermutation q) (metricRm04 g) (metricNabla0S g A))
    (Fin.cons (z 0) vs)).symm
  apply Finset.sum_congr rfl
  intro q _
  exact (contracted_slot g _ x e he q (z 0) vs).symm

end BryantLaw
