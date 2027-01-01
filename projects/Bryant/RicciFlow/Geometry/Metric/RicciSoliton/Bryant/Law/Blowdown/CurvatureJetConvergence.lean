/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CovariantJetConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.TimeLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Commutation

/-! # Curvature and the differential of scalar curvature from metric jets

Apply the Ricci commutation identity to the metric dual of a constant
Cartesian vector. Antisymmetrizing its second derivative recovers each
fully covariant component of the original Riemann tensor.
-/

noncomputable section
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Cov" => Tensor0SField (I := I₄) (M := Cart) ∞
local notation "e₄" => EuclideanSpace.basisFun (Fin 4) ℝ
variable {ι : Type*} {L : Filter ι} {p : ι → Cart} {x : Cart} {g : ι → Metric₄} {G : Metric₄}

private def modelDual (g : Metric₄) (w : Cart) : Cov 1 :=
  metricDualOneForm g (constantModelVectorFieldSection w)

private theorem modelDual_apply (g : Metric₄) (w : Cart) (x : Cart) (vs : Fin 1 → Cart) :
    modelDual g w x vs = euclideanGram g x w (vs 0) := by
  have he : vs = fun _ => vs 0 := funext fun i => congrArg vs (Subsingleton.elim i 0)
  calc modelDual g w x vs = modelDual g w x (fun _ => vs 0) := congrArg (modelDual g w x) he
       _ = _ := metricDualOneForm_apply g (constantModelVectorFieldSection w) x (vs 0)

set_option backward.isDefEq.respectTransparency false in
private theorem curvature_modelDual (g : Metric₄) (x u v z w : Cart) :
    metricRm04StandardAt g x u v z w =
      modelCovComponent g (modelDual g w) 2 (Fin.cons v (Fin.cons u (fun _ => z))) x -
        modelCovComponent g (modelDual g w) 2 (Fin.cons u (Fin.cons v (fun _ => z))) x := by
  let A := modelDual g w
  have hh := metricNabla2_comm_apply g A x u v (fun _ : Fin 1 => z)
  simp only [Fin.sum_univ_one] at hh
  rw [metricRm04StandardAt_eq_inner_riemannOp]
  have he := modelDual_apply g w x
    (Function.update (fun _ : Fin 1 => z) 0 (riemannOp (LeviCivita g) x u v z))
  rw [Function.update_self] at he
  change modelCovComponent g A 2 (Fin.cons u (Fin.cons v (fun _ => z))) x -
    modelCovComponent g A 2 (Fin.cons v (Fin.cons u (fun _ => z))) x = -_ at hh
  rw [he] at hh
  change euclideanGram g x w (riemannOp (LeviCivita g) x u v z) = _
  linarith

/-- All ordinary jets of every fully covariant curvature component converge. -/
theorem metricRm04_jetsConverge (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) (u v z w : Cart) :
    JetsConverge L p x (fun i y => metricRm04StandardAt (g i) y u v z w)
      (fun y => metricRm04StandardAt G y u v z w) := by
  have hA (vs : Fin 1 → Cart) : JetsConverge L p x (fun i y => modelDual (g i) w y vs)
      (fun y => modelDual G w y vs) := by
    simp only [modelDual_apply]
    exact (hg.clm (ContinuousLinearMap.apply ℝ _ w)).clm
      (ContinuousLinearMap.apply ℝ ℝ (vs 0))
  simp_rw [curvature_modelDual]
  exact (modelCovComponent_jetsConverge hg hA 2 _).sub (modelCovComponent_jetsConverge hg hA 2 _)

/-- Spatial jet convergence as consumed by the invariant Lichnerowicz
operator, deduced from the ordinary Cartesian metric and tensor jets. -/
theorem spatialJetConvergence_of_euclidean {A : ι → Cov 2} {U : Cov 2}
    (hg : JetsConverge L (fun _ => x) x (fun i => euclideanGram (g i)) (euclideanGram G))
    (hA : ∀ v : Fin 2 → Cart, JetsConverge L (fun _ => x) x (fun i y => A i y v) (fun y => U y v)) :
    SpatialJetConvergence L g G A U x := by
  refine ⟨fun u v => ?_,fun u v => (hA (vec2 (I := I₄) u v)).value,
    fun i j u v => (modelCovComponent_jetsConverge hg hA 2 (vec4 (I := I₄) i j u v)).value,
    fun u i j v => (metricRm04_jetsConverge hg u i j v).value⟩
  exact ((hg.clm (ContinuousLinearMap.apply ℝ _ u)).clm (ContinuousLinearMap.apply ℝ ℝ v)).value

end BryantLaw
