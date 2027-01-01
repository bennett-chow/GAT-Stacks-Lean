/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ProjectionNeighborhood
import HarmonicMaps.Analysis.InnerProductSpace.ProjectionGraphImage

/-!
# Local graph images under the constructed Reifenberg projection

The neighborhood estimates apply to an old graph contained in the comparison
ball. The resulting graph is the actual projected image, with its exact domain,
height and scale-normalized derivative bounds. The hypotheses on the old patch
remain to be supplied by the finite-stage geometric induction.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual finite projection sends a controlled old graph patch to a
graph on its exact open horizontal image. All ambient projection estimates
are derived from the original family and the constructed cutoffs. -/
theorem exists_projection_image_graph
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1) :
    let r := partitionScale d.cutoff n x
    let A := extendedPlane c L (partitionScale d.cutoff n) x r
    letI : NormedSpace ℝ A.direction := A.direction.normedSpace
    letI : NormedSpace ℝ A.directionᗮ := A.directionᗮ.normedSpace
    let η := (coherenceError (ball 0 1) c L x (2 * r) (10 ^ 7)).toReal
    let C₁ := 2002000000 * (M₁ : ℝ)
    let C₂ := 2000000000000 * (1000001 * (M₂ : ℝ) + 2000 * (M₁ : ℝ) ^ 2)
    let ε : ℝ≥0 := ⟨(1 + 6 * C₁ + 4 * C₂) * (32 * η), by positivity⟩
    4 * ε < 1 → ∀ (a : A) (u : A.direction → A.directionᗮ) (U : Set A.direction),
      IsOpen U → Convex ℝ U → ContDiffOn ℝ 2 u U →
      (∀ y ∈ U, ‖fderiv ℝ u y‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 1 / r) →
      (∀ y ∈ U, (a : E) + (y : E) + (u y : E) ∈
        ball x (r / (1000 * (1 + 1000000 * (M₁ : ℝ))))) →
      let R : A.direction → E := fun y => (a : E) + (y : E) + (u y : E)
      let H : A.direction → A.direction := fun y =>
        A.direction.orthogonalProjectionOnto (d.projection hF n (R y) - a)
      ∃ g : A.direction → A.directionᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
        (d.projection hF n ∘ R) '' U =
          (fun y : A.direction => (a : E) + (y : E) + (g y : E)) '' (H '' U) ∧
        (∀ y ∈ U, g (H y) = A.directionᗮ.orthogonalProjectionOnto (d.projection hF n (R y) - a)) ∧
        (∀ y ∈ U, ‖g (H y)‖ ≤ 32 * η * r) ∧
        (∀ y ∈ U, ‖fderiv ℝ g (H y)‖ ≤ 4 * (ε : ℝ) / (1 - 4 * (ε : ℝ))) ∧
        (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H y)‖ ≤
          8 * (ε : ℝ) / (r * (1 - 4 * (ε : ℝ)) ^ 3)) ∧
        LipschitzOnWith (4 * ε) (fun y => H y - y) U ∧ IsOpen (H '' U) ∧
        InjOn (d.projection hF n ∘ R) U ∧
        ∀ (b : A.direction) (s : ℝ), 0 ≤ s → closedBall b s ⊆ U →
          closedBall (H b) ((1 - 4 * (ε : ℝ)) * s) ⊆ H '' U := by
  let r := partitionScale d.cutoff n x
  let A := extendedPlane c L (partitionScale d.cutoff n) x r
  let : NormedSpace ℝ A.direction := A.direction.normedSpace
  let : NormedSpace ℝ A.directionᗮ := A.directionᗮ.normedSpace
  let η := (coherenceError (ball 0 1) c L x (2 * r) (10 ^ 7)).toReal
  let C₁ := 2002000000 * (M₁ : ℝ)
  let C₂ := 2000000000000 * (1000001 * (M₂ : ℝ) + 2000 * (M₁ : ℝ) ^ 2)
  let ε : ℝ≥0 := ⟨(1 + 6 * C₁ + 4 * C₂) * (32 * η), by positivity⟩
  have hr : 0 < r :=
    (by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ n).trans_le
      (partitionScale_mem_Icc (fun i => d.cutoff_range i x)
        (antitone_of_nested_cutoffs d.cutoff_range d.nesting x) n).1
  dsimp only
  intro hε a u U hU hUc hu hu1 hu2 hball
  let R : A.direction → E := fun y => (a : E) + (y : E) + (u y : E)
  let : Nonempty A := ⟨a⟩
  have hε₁ : (1 + 2 * C₁) * (32 * η) ≤ (ε : ℝ) := by
    change (1 + 2 * C₁) * (32 * η) ≤ (1 + 6 * C₁ + 4 * C₂) * (32 * η)
    have h₁ : 0 ≤ C₁ := by positivity
    have h₂ : 0 ≤ C₂ := by positivity
    have hη : 0 ≤ η := ENNReal.toReal_nonneg
    nlinarith
  have hε₂ : (4 * C₁ + 4 * C₂) * (32 * η) ≤ (ε : ℝ) := by
    change (4 * C₁ + 4 * C₂) * (32 * η) ≤ (1 + 6 * C₁ + 4 * C₂) * (32 * η)
    have h₁ : 0 ≤ C₁ := by positivity
    have hη : 0 ≤ η := ENNReal.toReal_nonneg
    nlinarith
  have hD (y : A.direction) (hy : y ∈ U) :
      ‖fderiv ℝ (d.projection hF n) (R y) - A.direction.starProjection‖ ≤ ε :=
    (d.projection_bounds_on_ball hF hδ n hx (hball y hy)).2.1.trans hε₁
  have hD2 (y : A.direction) (hy : y ∈ U) :
      ‖fderiv ℝ (fderiv ℝ (d.projection hF n)) (R y)‖ ≤ (ε : ℝ) / r := by
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm]
    exact (d.projection_bounds_on_ball hF hδ n hx (hball y hy)).2.2.trans hε₂
  obtain ⟨g, hg, himage, hparam, hheight, hg1, hg2, hHl, hopen, hinj, hcover⟩ :=
    A.direction.exists_contDiffOn_graph_image_of_approx_projection (a : E)
      hr hU hUc hu ((d.projection_contDiff hF n).of_le (by norm_num)) hε hu1 hu2 hD hD2
  refine ⟨g, hg, himage, hparam, ?_, hg1, hg2, hHl, hopen, hinj, hcover⟩
  intro y hy
  have hPa : (orthogonalProjection A (a : E) : E) = a :=
    orthogonalProjection_eq_self_iff.mpr a.property
  have hab : A.direction.starProjection (a : E) + (orthogonalProjection A 0 : E) = a := by
    rw [← A.orthogonalProjection_eq_starProjection_add]
    exact hPa
  have hproj : (orthogonalProjection A (R y) : E) = (a : E) + (y : E) := by
    rw [A.orthogonalProjection_eq_starProjection_add]
    dsimp only [R]
    rw [map_add, map_add, A.direction.starProjection_mem_subspace_eq_self,
      A.direction.starProjection_apply_eq_zero_iff.mpr (u y).property, add_zero]
    calc
      _ = (A.direction.starProjection (a : E) + (orthogonalProjection A 0 : E)) + (y : E) := by
        abel
      _ = (a : E) + (y : E) := by rw [hab]
  have hv := (d.projection_bounds_on_ball hF hδ n hx (hball y hy)).1
  change ‖d.projection hF n (R y) - (orthogonalProjection A (R y) : E)‖ ≤ 32 * η * r at hv
  rw [hproj] at hv
  exact (hheight y hy).trans hv

end Reifenberg.CutoffData
