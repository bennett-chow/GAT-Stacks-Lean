/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionConnection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionRecurrence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussShape
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Covariant differentiation of a weighted ambient restriction

The vector-valued second form of the level produces the normal insertion in each
slot. Multiplication by the next power of `1-R` gives a globally smooth ambient
numerator, without differentiating an ambient reciprocal across a critical point.
-/

noncomputable section
open Bundle Function Filter Manifold Set Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "V₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "S" => sphere (0 : V₄) 1
local notation "J" => 𝓡 3
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {k : ℕ}

private theorem covStep_smulFun (g : SmoothRiemannianMetric J S) (b : S → ℝ)
    (hb : ContMDiff J 𝓘(ℝ) ∞ b) (B : Tensor0SField (I := J) (M := S) ∞ k)
    (q : S) (X : TangentSpace J q) (v : Fin k → TangentSpace J q) :
    covStep g k (tensor0SFieldSmulByFun ∞ b hb B) q (Fin.cons X v) =
      b q * covStep g k B q (Fin.cons X v) + mvfderiv J b q X * B q v := by
  let sec (z : TangentSpace J q) := (ContMDiffSection.exists_eq_at
    (I := J) (F := Euc 3) (V := TangentSpace J) (n := (⊤ : ℕ∞)) q z).choose
  have hs (z : TangentSpace J q) : sec z q = z := (ContMDiffSection.exists_eq_at
    (I := J) (F := Euc 3) (V := TangentSpace J) (n := (⊤ : ℕ∞)) q z).choose_spec
  let W := fun i => sec (v i)
  let T := tensor0SFieldSmulByFun ∞ b hb B
  have hev (A : Tensor0SField (I := J) (M := S) ∞ k) :=
    (totalNabla0S_realizes k (LeviCivita g) A
      (totalNabla0S_regularity k (LeviCivita g) (metricCov_smooth g) A)).eval_smooth_slots
      (sec X) W q
  have hw : (fun i => W i q) = v := funext fun i => hs (v i)
  have hT := hev T
  have hB := hev B
  have he (p : S) (w : Fin k → TangentSpace J p) : T p w = b p * B p w := rfl
  simp only [he, hw, hs] at hT hB
  rw [← Finset.mul_sum, DifferentialGeometry.Geometry.Operator.mvfderiv_mul _
    (hb.mdifferentiableAt (by simp))
    ((tensor0SField_eval_smooth_slots_contMDiffAt B W q).mdifferentiableAt (by simp))] at hT
  change covStep g k T q (Fin.cons X v) = _
  change covStep g k T q (Fin.cons X v) = _ at hT
  change covStep g k B q (Fin.cons X v) = _ at hB
  rw [hT,hB,hw]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

private theorem level_speed_derivative (s : Ioi C.start) (q : S) (X : TangentSpace J q) (n : ℕ) :
    let F := C.levelSphereMap s
    let u := fun z => 1 - metricScalarAt g (F z)
    mvfderiv J (fun z => u z ^ (n+1)) q X =
      -((n+1 : ℕ) : ℝ) * u q ^ n *
        mvfderiv I₄ (metricScalarAt g) (F q) (mfderiv J I₄ F q X) := by
  let F := C.levelSphereMap s
  let R := metricScalarAt g ∘ F
  let u : S → ℝ := fun z => 1 - R z
  have hR := (metricScalar_smooth g).comp (C.levelSphereMap_smooth s.prop)
  have hu : ContMDiff J 𝓘(ℝ) ∞ u := contMDiff_const.sub hR
  have hu₁ : mvfderiv J u q X = -mvfderiv I₄ (metricScalarAt g) (F q) (mfderiv J I₄ F q X) := by
    change mvfderiv J ((fun _ => (1 : ℝ)) - R) q X = _
    rw [mvfderiv_sub mdifferentiableAt_const (hR.mdifferentiableAt (by simp)),
      mvfderiv_const, sub_apply, zero_apply, zero_sub]
    apply congrArg Neg.neg
    exact DFunLike.congr_fun (mvfderiv_comp q ((metricScalar_smooth g).mdifferentiableAt (by simp))
      ((C.levelSphereMap_smooth s.prop).mdifferentiableAt (by simp))) X
  let H := C.normalizedLevelMetric s
  change mvfderiv J (fun z => u z ^ (n+1)) q X = _
  rw [← inner_gradientFun H,gradientFun_pow H n (hu.mdifferentiableAt (by simp))]
  simp only [map_smul,smul_apply,smul_eq_mul,inner_gradientFun,hu₁]
  dsimp only [u,R,F,Function.comp_apply]
  ring

/-- One step of the numerator recurrence for the actual Levi-Civita connection
of the normalized level metric. The hypothesis is an equality of tensor evaluations. -/
theorem covStep_weighted_level_restriction (hs : PositiveSolitonChart g f)
    (s : Ioi C.start) (hR : ∀ q : S, metricScalarAt g (C.levelSphereMap s q) < 1) (n : ℕ)
    (A : Field k) (B : Tensor0SField (I := J) (M := S) ∞ k)
    (hAB : ∀ (q : S) (v : Fin k → TangentSpace J q),
      (1 - metricScalarAt g (C.levelSphereMap s q)) ^ (n+1) * B q v =
        A (C.levelSphereMap s q) (fun i => mfderiv J I₄ (C.levelSphereMap s) q (v i)))
    (q : S) (X : TangentSpace J q) (v : Fin k → TangentSpace J q) :
    let F := C.levelSphereMap s
    let D := mfderiv J I₄ F q
    (1 - metricScalarAt g (F q)) ^ (n+2) *
        covStep (C.normalizedLevelMetric s) k B q (Fin.cons X v) =
      levelNumeratorStep g f (n+1) A (F q) (Fin.cons (D X) (fun i => D (v i))) := by
  let F := C.levelSphereMap s
  let p := F q
  let D := mfderiv J I₄ F q
  let u (z : S) := 1 - metricScalarAt g (F z)
  have hu : ContMDiff J 𝓘(ℝ) ∞ u :=
    contMDiff_const.sub ((metricScalar_smooth g).comp (C.levelSphereMap_smooth s.prop))
  let T := tensor0SFieldSmulByFun ∞ (fun z => u z ^ (n+1)) (hu.pow _) B
  have ht := SphericalEnd.covStep_restriction (C.inducedLevelMetric s) g (C.levelSphereMap_smooth
    s.prop) A T (fun z w => hAB z w) q X v
  have hm (Y : Tensor0SField (I := J) (M := S) ∞ k) :
      covStep (C.inducedLevelMetric s) k Y = covStep (C.normalizedLevelMetric s) k Y :=
    Geometry.Tensor.iterCov_scaleMetric (C.normalizedLevelMetric s) _ _ k Y 1
  rw [hm] at ht
  have hn := covStep_smulFun (C.normalizedLevelMetric s) _ (hu.pow (n+1)) B q X v
  rw [C.level_speed_derivative] at hn
  let G := gradFun g f p
  have hG : g.inner p G G = u q := by
    change g.inner p G G = 1 - metricScalarAt g p
    linarith only [hs.hamilton p]
  have huq : 0 < u q := sub_pos.mpr (hR q)
  have hin (i : Fin k) : u q * A p (update (fun j => D (v j)) i
      (C.levelSecondFundamental s q X (v i))) =
      -(ricciTensor g p (D X) (D (v i)) * A p (update (fun j => D (v j)) i G)) := by
    rw [C.levelSecondFundamental_eq s q X (v i) (hG.trans_gt huq)]
    change u q * A p (update _ i ((-abstractHessian g f p (D X) (D (v i)) /
      g.inner p G G) • G)) = _
    rw [hG, ← hessFun_eq_abstract g f.contMDiff, BryantComparison.Local.hessian_eq_ricci hs,
      (A p).map_update_smul, smul_eq_mul]
    field_simp [huq.ne']
  change covStep (C.normalizedLevelMetric s) k T q (Fin.cons X v) =
    covStep g k A p (Fin.cons (D X) (fun i => D (v i))) +
    ∑ i, A p (update (fun j => D (v j)) i (C.levelSecondFundamental s q X (v i))) at ht
  change u q ^ (n+2) * covStep (C.normalizedLevelMetric s) k B q (Fin.cons X v) = _
  rw [levelNumeratorStep_apply]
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

end BryantBlueprint.NormalEndChart
