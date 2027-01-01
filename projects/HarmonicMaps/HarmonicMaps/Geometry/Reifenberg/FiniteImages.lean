/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash
import HarmonicMaps.Geometry.Reifenberg.StoppingRegion
import HarmonicMaps.Topology.MetricSpace.FrozenImage

/-!
# Actual finite images of the seed plane

The finite images are formed by composing the actual stopped transitions,
starting with the admissible seed. Smoothness and properness of the ambient
compositions imply closed nonempty image sets. They do not imply injectivity
on the seed or the required uniform local graph estimates.
-/
open Set Metric
open scoped NNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Compose the first n actual stopped transitions in increasing stage order. -/
def finiteMap : ℕ → E → E
  | 0 => id
  | n + 1 => d.squash hF n ∘ finiteMap n

/-- The actual finite image of the admissible seed plane. -/
def finiteImage (n : ℕ) : Set E :=
  d.finiteMap hF n '' (L 0 ((c 0 + 2) / 2) : Set E)

@[simp] theorem finiteImage_zero :
    d.finiteImage hF 0 = (L 0 ((c 0 + 2) / 2) : Set E) := by
  simp only [finiteImage, finiteMap, image_id]

/-- Successive image sets use exactly the transition at the preceding stage. -/
theorem finiteImage_succ (n : ℕ) :
    d.finiteImage hF (n + 1) = d.squash hF n '' d.finiteImage hF n := by
  simp only [finiteImage, finiteMap, image_image, Function.comp_def]

theorem finiteMap_contDiff (n : ℕ) : ContDiff ℝ ∞ (d.finiteMap hF n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact (d.squash_contDiff hF n).comp ih

theorem finiteMap_isProperMap (n : ℕ) : IsProperMap (d.finiteMap hF n) := by
  induction n with
  | zero => exact isProperMap_id
  | succ n ih => exact (d.squash_isProperMap hF n).comp ih

/-- Closedness follows for the actual finite images before any graph or
injectivity assertion is available. -/
theorem finiteImage_isClosed (n : ℕ) : IsClosed (d.finiteImage hF n) := by
  have hs : IsClosed (L 0 ((c 0 + 2) / 2) : Set E) :=
    (AffineSubspace.isClosed_direction_iff _).mp
      (L 0 ((c 0 + 2) / 2)).direction.closed_of_finiteDimensional
  exact (d.finiteMap_isProperMap hF n).isClosedMap _ hs

theorem finiteImage_nonempty (n : ℕ) : (d.finiteImage hF n).Nonempty := by
  obtain ⟨a, ha, _⟩ := hF.seed_scale_properties.2.2.2
  exact ⟨d.finiteMap hF n a, mem_image_of_mem _ ha⟩

/-- A positive stopping scale and a displacement margin preserve the actual
image sets on a smaller ball at every later stage. The displacement assumption
must be established separately, for example from the uniform graph invariant. -/
theorem finiteImage_inter_ball_eq_of_displacement_le {n m : ℕ} (hnm : n ≤ m)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4)
    (hmove : ∀ j, n ≤ j → ∀ z ∈ d.finiteImage hF j,
      dist (d.squash hF j z) z ≤ c x / 40) :
    d.finiteImage hF m ∩ ball x (c x / 40) =
      d.finiteImage hF n ∩ ball x (c x / 40) := by
  have ht : 0 < 2 * (1 / 1000 : ℝ) ^ n := by positivity
  have hc : 0 ≤ c x / 40 := by linarith
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [d.finiteImage_succ hF m,
      Set.image_inter_ball_eq_of_eqOn_id_of_dist_le
        (d.squash_eqOn_id_of_le_stage hF hnm hx hscale) (hmove m hnm)
        (by linarith : c x / 40 + c x / 40 ≤ c x / 20) hc]
    exact ih

end Reifenberg.CutoffData
