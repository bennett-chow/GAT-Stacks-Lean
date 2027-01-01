/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionInsertion

/-! # Polynomial numerators for iterated level derivatives

With `u = 1 - R`, an expression of the form `u⁻ᵐ F* A` has derivative of the
form `u⁻⁽ᵐ⁺¹⁾ F* A'`. Its ambient numerator is built without division and is
smooth even at the critical points of the potential.
-/

noncomputable section
open Function Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {k d : ℕ}
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

private def scalarProduct (S : Field 0) (A : Field k) : Field k :=
  Tensor0SField.domDomCongr ∞ (finCongr (Nat.zero_add k)) (tensor0SFieldProduct ∞ S A)

private def oneFormProduct (S : Field 1) (A : Field k) : Field (k + 1) :=
  Tensor0SField.domDomCongr ∞ (finCongr (Nat.add_comm 1 k)) (tensor0SFieldProduct ∞ S A)

omit [T3Space M] in
private theorem scalarProduct_apply (S : Field 0) (A : Field k) (p : M) (v : Fin k → _) :
    scalarProduct S A p v = S p Fin.elim0 * A p v := by
  rw [scalarProduct,Tensor0SField.domDomCongr_apply,Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 1
  · exact congrArg (S p) (funext fun i => i.elim0)
  · apply congrArg (A p)
    funext i
    exact congrArg v (Fin.ext (by simp))

omit [T3Space M] in
private theorem oneFormProduct_apply (S : Field 1) (A : Field k) (p : M)
    (X : TangentSpace I₄ p) (v : Fin k → _) :
    oneFormProduct S A p (Fin.cons X v) = S p (fun _ => X) * A p v := by
  rw [oneFormProduct,Tensor0SField.domDomCongr_apply,Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 1
  · apply congrArg (S p)
    funext i
    fin_cases i
    rfl
  · apply congrArg (A p)
    funext j
    have he : Fin.cast (Nat.add_comm 1 k) (Fin.natAdd 1 j) = j.succ :=
      Fin.ext (show 1+j.val = j.val+1 from Nat.add_comm ..)
    exact (congrArg (Fin.cons (α := fun _ => TangentSpace I₄ p) X v) he).trans
      (Fin.cons_succ _ _ _)

/-- Smooth ambient numerator after one application of the intrinsic connection. -/
def levelNumeratorStep (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (m : ℕ) (A : Field k) : Field (k + 1) :=
  (covStep g k A - scalarProduct (scalarCurvatureTensor g) (covStep g k A)) -
    (-(m : ℝ)) • oneFormProduct (covStep g 0 (scalarCurvatureTensor g)) A -
    ∑ i, levelNormalInsertion g f A i

theorem levelNumeratorStep_apply (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (m : ℕ) (A : Field k) (p : M) (X : TangentSpace I₄ p) (v : Fin k → TangentSpace I₄ p) :
    levelNumeratorStep g f m A p (Fin.cons X v) =
      (1 - metricScalarAt g p) * covStep g k A p (Fin.cons X v) +
      m * mvfderiv I₄ (metricScalarAt g) p X * A p v -
      ∑ i, ricciTensor g p X (v i) * A p (update v i (gradFun g f p)) := by
  let L (B : Field (k + 1)) := B p (Fin.cons X v)
  have hsum (s : Finset (Fin k)) : L (∑ i ∈ s, levelNormalInsertion g f A i) =
      ∑ i ∈ s, ricciTensor g p X (v i) * A p (update v i (gradFun g f p)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [L]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, ← levelNormalInsertion_apply]
      rfl
  change (covStep g k A p _ - scalarProduct _ _ p _ - (- (m : ℝ)) * oneFormProduct _ A p _) -
    L (∑ i, levelNormalInsertion g f A i) = _
  rw [hsum,scalarProduct_apply,oneFormProduct_apply,scalarCurvatureTensor_apply]
  have hd := scalarCurvatureTensor_covStep_apply (g := g) p X
  change covStep g 0 (scalarCurvatureTensor g) p (fun _ => X) = _ at hd
  rw [hd]
  ring

theorem levelNumeratorStep_scaleJets {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (hs : PositiveSolitonChart g f) (hr : EndScaleJets g f (metricRicci g) 2)
    (hR : EndScaleJets g f (scalarCurvatureTensor g) 2) (m : ℕ)
    {A : Field k} (hA : EndScaleJets g f A d) :
    EndScaleJets g f (levelNumeratorStep g f m A) (d + 1) := by
  have h₁ := hA.covStep
  have h₂ := ((hR.product h₁).permute (finCongr (Nat.zero_add (k+1)))).of_le_weight
    (show d+1 ≤ 2+(d+1) by omega)
  have h₃ := (((hR.covStep.product hA).permute (finCongr (Nat.add_comm 1 k))).of_le_weight
    (show d+1 ≤ (2+1)+d by omega)).smul (-(m : ℝ))
  exact ((h₁.sub h₂).sub h₃).sub (EndScaleJets.finset_sum _ _ fun i _ =>
    (levelNormalInsertion_scaleJets hs hr hA i).of_le_weight (by omega))

end BryantBlueprint.NormalEndChart
