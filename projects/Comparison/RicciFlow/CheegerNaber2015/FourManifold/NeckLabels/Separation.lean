/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Similarity

/-! Exact marked isometry from small error inside a finite round quotient catalogue. -/
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace Metric

/-- For fixed proper pointed spaces, either the closed marked observation balls are isometric
or there is a positive lower bound on the distortion of a correspondence covering them. -/
theorem exists_marked_ball_rigidity_threshold {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] (x : X) (y : Y) (R : ℝ≥0) :
    ∃ ε > 0, Nonempty (BallCorrespondence x y R ε) →
      ∃ e : closedBall x R ≃ᵢ closedBall y R, (e ⟨x,mem_closedBall_self R.property⟩).val = y := by
  classical
  by_contra! h
  let d (i : ℕ) := 1/((i:ℝ)+1)
  have hd (i : ℕ) : 0 < d i := by dsimp [d]; positivity
  let C (i : ℕ) : BallCorrespondence x y R (d i) := (h (d i) (hd i)).1.some
  obtain ⟨e,he⟩ := BallCorrespondence.exists_isometryEquiv R.property
    tendsto_one_div_add_atTop_nhds_zero_nat C
  exact (h 1 zero_lt_one).2 e he
end Metric

namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- The observed isometry matches the tips, so it also identifies the angular spheres of
any positive radius within the observation ball. -/
def HasMarkedQuotientBallIsometry (Q D : RoundSphereQuotient E 3) (R : ℝ≥0) : Prop :=
  letI := deckFintype Q
  letI := deckFintype D
  let x := orbitProjection Q.ρ.range 0
  let y := orbitProjection D.ρ.range 0
  ∃ e : closedBall x R ≃ᵢ closedBall y R, (e ⟨x,mem_closedBall_self R.property⟩).val = y

/-- A finite collection has one positive rigidity threshold for every pair of labels. -/
theorem exists_finite_quotient_ball_rigidity (models : Finset (RoundSphereQuotient.{0, 0} E 3))
    (R : ℝ≥0) : ∃ η > 0, ∀ Q ∈ models, ∀ D ∈ models,
      letI := deckFintype Q
      letI := deckFintype D
      Nonempty (BallCorrespondence (orbitProjection Q.ρ.range 0)
        (orbitProjection D.ρ.range 0) R η) →
        HasMarkedQuotientBallIsometry Q D R := by
  classical
  let I := ↥models × ↥models
  have pair (i : I) : ∃ ε > 0,
      letI := deckFintype i.1.val
      letI := deckFintype i.2.val
      Nonempty (BallCorrespondence (orbitProjection i.1.val.ρ.range 0)
        (orbitProjection i.2.val.ρ.range 0) R ε) →
        HasMarkedQuotientBallIsometry i.1 i.2 R := by
    let Q := i.1.val
    let D := i.2.val
    let := deckFintype Q
    let := deckFintype D
    let := properSpace_euclideanOrbitSpace Q.ρ.range
    let := properSpace_euclideanOrbitSpace D.ρ.range
    exact exists_marked_ball_rigidity_threshold (orbitProjection Q.ρ.range 0)
      (orbitProjection D.ρ.range 0) R
  choose e he hgood using pair
  let S := insert 1 (Finset.univ.image e)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let η := S.min' hS
  have hp : 0 < η := by
    have h := S.min'_mem hS
    change η ∈ insert 1 (Finset.univ.image e) at h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact hi ▸ he i
  refine ⟨η,hp,?_⟩
  intro Q hQ D hD h
  let i : I := (⟨Q,hQ⟩,⟨D,hD⟩)
  have hl : η ≤ e i := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp)))
  exact hgood i ⟨h.some.weaken le_rfl hl⟩
end DifferentialGeometry.FourManifold
