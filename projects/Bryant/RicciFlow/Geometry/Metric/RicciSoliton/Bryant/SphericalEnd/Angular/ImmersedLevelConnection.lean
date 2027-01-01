/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionConnection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionRecurrence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussShape
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedLevelShape

/-! # Intrinsic covariant differentiation along an exact steady potential level -/

noncomputable section
open Bundle Function Filter Manifold Set Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow BryantLaw
namespace BryantBlueprint.SphericalEnd
open NormalEndChart
local notation "I₄" => 𝓡 4
local notation "I₃" => 𝓡 3
variable {k : ℕ} {L : Type*} [TopologicalSpace L] [ChartedSpace (Euc 3) L]
  [IsManifold I₃ ∞ L] [T3Space L]
private theorem covStep_smulFun (g : SmoothRiemannianMetric I₃ L) (b : L → ℝ)
    (hb : ContMDiff I₃ 𝓘(ℝ) ∞ b) (B : Tensor0SField (I := I₃) (M := L) ∞ k)
    (q : L) (X : TangentSpace I₃ q) (v : Fin k → TangentSpace I₃ q) :
    covStep g k (tensor0SFieldSmulByFun ∞ b hb B) q (Fin.cons X v) =
      b q * covStep g k B q (Fin.cons X v) + mvfderiv I₃ b q X * B q v := by
  let sec (z : TangentSpace I₃ q) := (ContMDiffSection.exists_eq_at
    (I := I₃) (F := Euc 3) (V := TangentSpace I₃) (n := (⊤ : ℕ∞)) q z).choose
  have hs (z : TangentSpace I₃ q) : sec z q = z := (ContMDiffSection.exists_eq_at
    (I := I₃) (F := Euc 3) (V := TangentSpace I₃) (n := (⊤ : ℕ∞)) q z).choose_spec
  let W := fun i => sec (v i)
  let T := tensor0SFieldSmulByFun ∞ b hb B
  have hev (A : Tensor0SField (I := I₃) (M := L) ∞ k) :=
    (totalNabla0S_realizes k (LeviCivita g) A
      (totalNabla0S_regularity k (LeviCivita g) (metricCov_smooth g) A)).eval_smooth_slots
      (sec X) W q
  have hw : (fun i => W i q) = v := funext fun i => hs (v i)
  have hT := hev T
  have hB := hev B
  have he (p : L) (w : Fin k → TangentSpace I₃ p) : T p w = b p * B p w := rfl
  simp only [he, hw, hs] at hT hB
  rw [← Finset.mul_sum, DifferentialGeometry.Geometry.Operator.mvfderiv_mul _
    (hb.mdifferentiableAt (by simp))
    ((tensor0SField_eval_smooth_slots_contMDiffAt B W q).mdifferentiableAt (by simp))] at hT
  change covStep g k T q (Fin.cons X v) = _
  change covStep g k T q (Fin.cons X v) = _ at hT
  change covStep g k B q (Fin.cons X v) = _ at hB
  rw [hT,hB,hw]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {h : SmoothRiemannianMetric I₃ L} {F : L → M} (H : IsPotentialLevelImmersion g f h F)
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

/-- The undivided ambient tensor representing one more intrinsic derivative
at Hamilton energy E. Multiplication by one more squared gradient clears the
normal denominator without extending the normal across critical points. -/
def levelCovNumerator (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (E : ℝ) (m : ℕ) (A : Field k) : Field (k+1) :=
  levelNumeratorStep g f m A + (E-1) • covStep g k A

theorem levelCovNumerator_apply (E : ℝ) (m : ℕ) (A : Field k)
    (p : M) (X : TangentSpace I₄ p) (v : Fin k → TangentSpace I₄ p) :
    levelCovNumerator g f E m A p (Fin.cons X v) =
      (E - metricScalarAt g p) * covStep g k A p (Fin.cons X v) +
      m * mvfderiv I₄ (metricScalarAt g) p X * A p v -
      ∑ i, ricciTensor g p X (v i) * A p (update v i (gradFun g f p)) := by
  change levelNumeratorStep g f m A p _ + (E-1) * covStep g k A p _ = _
  rw [levelNumeratorStep_apply]
  ring

omit [T3Space L] in
include H in
private theorem level_speed_derivative (E : ℝ) (q : L) (X : TangentSpace I₃ q) (n : ℕ) :
    let u := fun z => E - metricScalarAt g (F z)
    mvfderiv I₃ (fun z => u z ^ (n+1)) q X =
      -((n+1 : ℕ) : ℝ) * u q ^ n *
        mvfderiv I₄ (metricScalarAt g) (F q) (mfderiv I₃ I₄ F q X) := by
  let R := metricScalarAt g ∘ F
  let u : L → ℝ := fun z => E - R z
  have hR := (metricScalar_smooth g).comp H.smooth
  have hu : ContMDiff I₃ 𝓘(ℝ) ∞ u := contMDiff_const.sub hR
  have hu₁ : mvfderiv I₃ u q X = -mvfderiv I₄ (metricScalarAt g) (F q) (mfderiv I₃ I₄ F q X) := by
    change mvfderiv I₃ ((fun _ => E) - R) q X = _
    rw [mvfderiv_sub mdifferentiableAt_const (hR.mdifferentiableAt (by simp)),
      mvfderiv_const, sub_apply, zero_apply, zero_sub]
    apply congrArg Neg.neg
    exact DFunLike.congr_fun (mvfderiv_comp q ((metricScalar_smooth g).mdifferentiableAt (by simp))
      (H.smooth.mdifferentiableAt (by simp))) X
  change mvfderiv I₃ (fun z => u z ^ (n+1)) q X = _
  rw [← inner_gradientFun h,gradientFun_pow h n (hu.mdifferentiableAt (by simp))]
  simp only [map_smul,smul_apply,smul_eq_mul,inner_gradientFun,hu₁]
  dsimp only [u,R,Function.comp_apply]
  ring

include H in
/-- One step of the numerator recurrence for the actual Levi-Civita connection
of the normalized level metric. The hypothesis is an equality of tensor evaluations. -/
theorem IsPotentialLevelImmersion.weighted_covStep
    (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (he : ∀ x, hamiltonEnergy g f x = E)
    (hR : ∀ q : L, metricScalarAt g (F q) < E) (n : ℕ)
    (A : Field k) (B : Tensor0SField (I := I₃) (M := L) ∞ k)
    (hAB : ∀ (q : L) (v : Fin k → TangentSpace I₃ q),
      (E - metricScalarAt g (F q)) ^ (n+1) * B q v =
        A (F q) (fun i => mfderiv I₃ I₄ F q (v i)))
    (q : L) (X : TangentSpace I₃ q) (v : Fin k → TangentSpace I₃ q) :
    let D := mfderiv I₃ I₄ F q
    (E - metricScalarAt g (F q)) ^ (n+2) *
        covStep h k B q (Fin.cons X v) =
      levelCovNumerator g f E (n+1) A (F q) (Fin.cons (D X) (fun i => D (v i))) := by
  let p := F q
  let D := mfderiv I₃ I₄ F q
  let u (z : L) := E - metricScalarAt g (F z)
  have hu : ContMDiff I₃ 𝓘(ℝ) ∞ u :=
    contMDiff_const.sub ((metricScalar_smooth g).comp H.smooth)
  let T := tensor0SFieldSmulByFun ∞ (fun z => u z ^ (n+1)) (hu.pow _) B
  have ht := SphericalEnd.covStep_restriction h g H.smooth A T (fun z w => hAB z w) q X v
  have hn := covStep_smulFun h _ (hu.pow (n+1)) B q X v
  rw [level_speed_derivative H] at hn
  let G := gradFun g f p
  have hG : g.inner p G G = u q := by
    change g.inner p G G = E - metricScalarAt g p
    have hp := he p
    change metricScalarAt g p + g.inner p G G = E at hp
    linarith only [hp]
  have huq : 0 < u q := sub_pos.mpr (hR q)
  have hin (i : Fin k) : u q * A p (update (fun j => D (v j)) i
      (secondFundamentalFormAmbientAt h g F q X (v i))) =
      -(ricciTensor g p (D X) (D (v i)) * A p (update (fun j => D (v j)) i G)) := by
    rw [H.secondFundamental_eq q X (v i) (hG.trans_gt huq)]
    change u q * A p (update _ i ((-abstractHessian g f p (D X) (D (v i)) /
      g.inner p G G) • G)) = _
    rw [hG, ← hessFun_eq_abstract g f.contMDiff, hessian_outward_potential g f hs,
      (A p).map_update_smul, smul_eq_mul]
    field_simp [huq.ne']
  change covStep h k T q (Fin.cons X v) =
    covStep g k A p (Fin.cons (D X) (fun i => D (v i))) +
    ∑ i, A p (update (fun j => D (v j)) i (secondFundamentalFormAmbientAt h g F q X (v i))) at ht
  change u q ^ (n+2) * covStep h k B q (Fin.cons X v) = _
  rw [levelCovNumerator_apply]
  change _ = u q * covStep g k A p (Fin.cons (D X) (fun i => D (v i))) +
    (n+1 : ℕ) * mvfderiv I₄ (metricScalarAt g) p (D X) * A p (fun i => D (v i)) -
    ∑ i, ricciTensor g p (D X) (D (v i)) * A p (update (fun j => D (v j)) i G)
  have h := congrArg (u q * ·) (hn.symm.trans ht)
  change u q * (u q ^ (n+1) * _ + (-((n+1 : ℕ) : ℝ) * u q ^ n *
    mvfderiv I₄ (metricScalarAt g) p (D X)) * B q v) = u q * (_ + _) at h
  simp only [mul_add, Finset.mul_sum, hin, Finset.sum_neg_distrib] at h
  have hbase := hAB q v
  change u q ^ (n+1) * B q v = A p (fun i => D (v i)) at hbase
  rw [← hbase,pow_succ (u q) (n+1),pow_succ (u q) n]
  rw [pow_succ (u q) n] at h
  linear_combination h

end BryantBlueprint.SphericalEnd
