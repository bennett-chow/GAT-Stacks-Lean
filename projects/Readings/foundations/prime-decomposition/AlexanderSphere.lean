import DifferentialGeometry.Topology.ThreeManifold.SphereBallAvoidingPoint
import DifferentialGeometry.Topology.PlanarJordan.InnermostSmoothDisk
import Mathlib.Tactic

/-!
# A smooth sphere bounds a ball, and the horizontal sections of a two-lobed sphere

We use the smooth three-dimensional Schoenflies theorem and the planar disk with
positive clearance from the pinned geometric library. The explicit models describe
the nested reverse surgery and the polynomial level surface crossing its saddle.
-/

open Set Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace RicciFlowStacksProject.AlexanderSphere

local notation "E³" => EuclideanSpace ℝ (Fin 3)
local notation "E⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S²" => Metric.sphere (0 : E³) 1
local notation "S³" => Metric.sphere (0 : E⁴) 1

-- BEGIN READER ambient_round_ball
/-- A smooth ambient change of coordinates carries the standard unit sphere to the
given embedded sphere. Its restriction to the closed unit ball fills that sphere. -/
theorem ambient_round_ball (e : S² → E³) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ F : E³ ≃ₘ[ℝ] E³, F '' sphere (0 : E³) 1 = range e := by
  exact smooth_schoenflies_three e he
-- END READER ambient_round_ball

-- BEGIN READER ball_away_from_point
/-- The filling in the three-sphere can be chosen to omit any named point off the sphere. -/
theorem ball_away_from_point (e : S² → S³) (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (p : S³) (hp : p ∉ range e) :
    ∃ B : PartialDiffeomorph (𝓡 3) (𝓡 3) E³ S³ ∞,
      closedBall (0 : E³) 1 ⊆ B.source ∧ B '' sphere (0 : E³) 1 = range e ∧
        p ∉ B '' closedBall (0 : E³) 1 := by
  exact exists_ball_chart_of_sphere_embedding_avoiding_point e he p hp
-- END READER ball_away_from_point

-- BEGIN READER innermost_plane_disk
/-- In a finite family of disjoint smooth planar circles, choose a smooth
closed disk with one circle as its rim, positively separated from every other circle. -/
theorem innermost_plane_disk {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (e : ι → AddCircle (1 : ℝ) → Schoenflies.Plane)
    (he : ∀ i ∈ s, IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ (e i))
    (hd : (s : Set ι).Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ i ∈ s, ∃ F : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane,
      F '' sphere (0 : Schoenflies.Plane) 1 = range (e i) ∧
      F '' closedBall (0 : Schoenflies.Plane) 1 = closure (Schoenflies.inside (range (e i))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ s, j ≠ i →
        Disjoint (cthickening δ (F '' closedBall (0 : Schoenflies.Plane) 1)) (range (e j)) := by
  obtain ⟨i, hi, F, hrim, _, hclosed, δ, hδ, hsep⟩ :=
    PlanarJordan.exists_innermost_smooth_disk s hs e he hd
  exact ⟨i, hi, F, hrim, hclosed, δ, hδ, hsep⟩
-- END READER innermost_plane_disk

-- BEGIN READER nested_half_shell
/-- Every point left between two nested upper half-balls has unique radial
coordinates in the closed upper unit hemisphere times the closed interval [1, 2]. -/
theorem nested_half_shell (p : E³) (hl : 1 ≤ ‖p‖) (hr : ‖p‖ ≤ 2) (hz : 0 ≤ p 2) :
    ∃! q : Set.Icc (1 : ℝ) 2 × {u : E³ // ‖u‖ = 1 ∧ 0 ≤ u 2},
      (q.1 : ℝ) • (q.2 : E³) = p := by
  have hn : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one hl
  let v : E³ := ‖p‖⁻¹ • p
  have hu : ‖v‖ = 1 := by
    simp [v, norm_smul, hn.ne']
  have hv : 0 ≤ v 2 := by
    change 0 ≤ ‖p‖⁻¹ * p 2
    exact mul_nonneg (inv_nonneg.mpr hn.le) hz
  refine ⟨(⟨‖p‖, hl, hr⟩, ⟨v, hu, hv⟩), ?_, ?_⟩
  · change ‖p‖ • (‖p‖⁻¹ • p) = p
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · rintro ⟨⟨r, hrange⟩, ⟨u, hu₁, _⟩⟩ h
    change r • u = p at h
    have hrad : r = ‖p‖ := by
      have he := congrArg norm h
      rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hrange.1]),
        hu₁, mul_one] at he
    apply Prod.ext
    · exact Subtype.ext hrad
    · apply Subtype.ext
      change u = ‖p‖⁻¹ • p
      have hrpos : 0 < r := hrad ▸ hn
      calc
        u = r⁻¹ • (r • u) := by rw [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
        _ = ‖p‖⁻¹ • p := by rw [h, hrad]
-- END READER nested_half_shell

/-- In the illustration the first coordinate is unchanged and both transverse
coordinates are multiplied by a smooth positive function of it. -/
noncomputable def scaleTransverse (a : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2.1 * Real.sqrt (v.1 ^ 2 + (a - 1)), v.2.2 * Real.sqrt (v.1 ^ 2 + (a - 1)))

/-- The inverse map in the same Euclidean coordinates. -/
noncomputable def unscaleTransverse (a : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2.1 / Real.sqrt (v.1 ^ 2 + (a - 1)), v.2.2 / Real.sqrt (v.1 ^ 2 + (a - 1)))

-- BEGIN READER smooth_quartic_model
/-- The quartic sphere is exhibited in actual ambient smooth coordinates. -/
theorem smooth_quartic_model (a : ℝ) (ha : 1 < a) :
    ContDiff ℝ ∞ (scaleTransverse a) ∧ ContDiff ℝ ∞ (unscaleTransverse a) ∧
      Function.LeftInverse (unscaleTransverse a) (scaleTransverse a) ∧
      Function.RightInverse (unscaleTransverse a) (scaleTransverse a) := by
  have hpos : 0 < a - 1 := sub_pos.mpr ha
  have hq (x : ℝ) : Real.sqrt (x ^ 2 + (a - 1)) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold scaleTransverse
    fun_prop (disch := intro x; positivity)
  · unfold unscaleTransverse
    fun_prop (disch := intro x; positivity)
  · rintro ⟨x, y, z⟩
    simp [scaleTransverse, unscaleTransverse, hq x]
  · rintro ⟨x, y, z⟩
    simp [scaleTransverse, unscaleTransverse, hq x]
-- END READER smooth_quartic_model

-- BEGIN READER round_coordinates
/-- The transverse scale is positive everywhere and takes each point of the
entire round solid ball to the solid quartic region, including its boundary. -/
theorem round_coordinates (a x y z : ℝ) (ha : 1 < a) :
    0 < Real.sqrt (x ^ 2 + a - 1) ∧
    (((x ^ 2 - 1) ^ 2 + (y * Real.sqrt (x ^ 2 + a - 1)) ^ 2 +
      (z * Real.sqrt (x ^ 2 + a - 1)) ^ 2 ≤ a ^ 2) ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 + a) ∧
    (((x ^ 2 - 1) ^ 2 + (y * Real.sqrt (x ^ 2 + a - 1)) ^ 2 +
      (z * Real.sqrt (x ^ 2 + a - 1)) ^ 2 = a ^ 2) ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 + a) := by
  have hp : 0 < x ^ 2 + a - 1 := by nlinarith [sq_nonneg x]
  have hfac :
      (x ^ 2 - 1) ^ 2 + (y * Real.sqrt (x ^ 2 + a - 1)) ^ 2 +
        (z * Real.sqrt (x ^ 2 + a - 1)) ^ 2 - a ^ 2 =
        (x ^ 2 + y ^ 2 + z ^ 2 - (1 + a)) * (x ^ 2 + a - 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    ring
  refine ⟨Real.sqrt_pos.mpr hp, ?_, ?_⟩
  · rw [← sub_nonpos, hfac]
    constructor
    · intro h
      by_contra! hn
      exact (not_le_of_gt (mul_pos (sub_pos.mpr hn) hp)) h
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
  · rw [← sub_eq_zero, hfac, mul_eq_zero, or_iff_left hp.ne', sub_eq_zero]
-- END READER round_coordinates

-- BEGIN READER horizontal_projection
/-- The projection of the actual horizontal section is given by this exact inequality. -/
theorem horizontal_projection (x z : ℝ) (hz : 0 ≤ 2 - z ^ 2) :
    (∃ y : ℝ, (x ^ 2 - 1) ^ 2 + y ^ 2 + z ^ 2 = 2) ↔
      |x ^ 2 - 1| ≤ Real.sqrt (2 - z ^ 2) := by
  rw [Real.le_sqrt (abs_nonneg _) hz, sq_abs]
  constructor
  · rintro ⟨y, hy⟩
    nlinarith [sq_nonneg y]
  · intro h
    refine ⟨Real.sqrt (2 - z ^ 2 - (x ^ 2 - 1) ^ 2), ?_⟩
    rw [Real.sq_sqrt (by linarith)]
    ring
-- END READER horizontal_projection

-- BEGIN READER saddle_branches
/-- At height one the two local branches have the indicated exact equations. -/
theorem saddle_branches (x y : ℝ) (hx : x ^ 2 ≤ 2) :
    ((x ^ 2 - 1) ^ 2 + y ^ 2 + 1 = 2) ↔
      y = x * Real.sqrt (2 - x ^ 2) ∨ y = -(x * Real.sqrt (2 - x ^ 2)) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, Real.sq_sqrt (by linarith)]
  constructor <;> intro h <;> nlinarith
-- END READER saddle_branches

end RicciFlowStacksProject.AlexanderSphere

#print axioms RicciFlowStacksProject.AlexanderSphere.ambient_round_ball
#print axioms RicciFlowStacksProject.AlexanderSphere.ball_away_from_point
#print axioms RicciFlowStacksProject.AlexanderSphere.innermost_plane_disk
#print axioms RicciFlowStacksProject.AlexanderSphere.nested_half_shell
#print axioms RicciFlowStacksProject.AlexanderSphere.smooth_quartic_model
#print axioms RicciFlowStacksProject.AlexanderSphere.round_coordinates
#print axioms RicciFlowStacksProject.AlexanderSphere.horizontal_projection
#print axioms RicciFlowStacksProject.AlexanderSphere.saddle_branches
