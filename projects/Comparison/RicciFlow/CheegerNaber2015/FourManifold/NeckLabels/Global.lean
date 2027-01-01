/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Separation
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ConeChartLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! A marked isometry on a single ball determines the global Euclidean quotient model. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- Isometry of the two complete cones carrying the zero orbit to the zero orbit. -/
def HasMarkedQuotientIsometry (Q D : RoundSphereQuotient E 3) : Prop :=
  letI := deckFintype Q
  letI := deckFintype D
  ∃ F : euclideanOrbitSpace Q.ρ.range ≃ᵢ euclideanOrbitSpace D.ρ.range,
    F (orbitProjection Q.ρ.range 0) = orbitProjection D.ρ.range 0

/-- Dilating the marked ball gives exact comparisons on every radius. Proper pointed
uniqueness gives a single isometry on the whole cone. -/
theorem HasMarkedQuotientBallIsometry.global {Q D : RoundSphereQuotient E 3} {R : ℝ≥0}
    (H : HasMarkedQuotientBallIsometry Q D R) (hR : 0 < R) : HasMarkedQuotientIsometry Q D := by
  let := deckFintype Q
  let := deckFintype D
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  let := properSpace_euclideanOrbitSpace D.ρ.range
  let x := orbitProjection Q.ρ.range 0
  let y := orbitProjection D.ρ.range 0
  obtain ⟨e,he⟩ := H
  let B : BallCorrespondence x y R 0 := {
    rel := fun a b => ∃ ha : a ∈ closedBall x R, (e ⟨a,ha⟩).val = b
    center := ⟨mem_closedBall_self R.property,he⟩
    distortion := by
      rintro a b w z ⟨ha,rfl⟩ ⟨hw,rfl⟩
      change |dist (⟨a,ha⟩ : closedBall x R) ⟨w,hw⟩ - dist (e ⟨a,ha⟩) (e ⟨w,hw⟩)| ≤ 0
      rw [e.dist_eq,sub_self,abs_zero]
    cover_left := fun a ha => ⟨(e ⟨a,ha⟩).val,ha,rfl⟩
    cover_right := fun b hb => ⟨(e.symm ⟨b,hb⟩).val,(e.symm ⟨b,hb⟩).property,
      congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)⟩ }
  have cmp (t : ℝ) (ht : 0 < t) : BallCorrespondence x y t 0 := by
    let c := t/(R:ℝ)
    have hc : 0 < c := div_pos ht (show (0:ℝ) < R from hR)
    let C := B.mapSimilarities (orbitDilationEquiv Q.ρ.range c hc)
      (orbitDilationEquiv D.ρ.range c hc) hc (dist_orbitDilationEquiv _ _ _)
      (dist_orbitDilationEquiv _ _ _) (orbitDilationEquiv_origin ..) (orbitDilationEquiv_origin ..)
    exact (show c*(R:ℝ) = t from div_mul_cancel₀ _ (ne_of_gt (show (0:ℝ) < R from hR))) ▸
      (show BallCorrespondence x y (c*(R:ℝ)) 0 from by simpa only [mul_zero] using C)
  let X (_ : ℕ) := euclideanOrbitSpace Q.ρ.range
  have left : TendstoPointedGromovHausdorff X (fun _ => x) x := by
    intro t ht ε hε
    apply Eventually.of_forall
    intro i
    refine ⟨Subtype.val,rfl,fun a b => ?_,fun z hz => ?_⟩
    · change |dist a.val b.val - dist a.val b.val| ≤ ε
      simpa only [sub_self,abs_zero] using hε.le
    · exact ⟨⟨z,ball_subset_ball (sub_le_self t hε.le) hz⟩,(dist_self _).le.trans hε.le⟩
  apply left.exists_isometryEquiv
  intro t ht ε hε
  exact Eventually.of_forall fun _ =>
    ((cmp t ht).weaken le_rfl hε.le).exists_pointed_openBall_map ht

end DifferentialGeometry.FourManifold
