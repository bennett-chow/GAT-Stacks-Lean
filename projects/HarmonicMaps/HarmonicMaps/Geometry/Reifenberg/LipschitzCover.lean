/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.CountableLipschitzCover
import HarmonicMaps.Geometry.Reifenberg.LimitSmoothness
import HarmonicMaps.Geometry.Reifenberg.Parametrization
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Countable Lipschitz coverage of the actual positive-cutoff image

The graph budget is the existing one, the actual limit map is unchanged, and the only
selected charts are extensions of local restrictions of that same map in
fixed seed coordinates. No zero-cutoff rectifiability is claimed.
Source: Chapter6 `c:reifenberg:positive_cutoff_rectifiability`, working book v60.
-/
open Set Metric
open scoped NNReal Topology
noncomputable section
namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The positive-cutoff part of the actual limit image inside the original
unit ball has a countable cover by global Lipschitz images of R^k. This is
exact coverage, without any assumed Hausdorff-null exceptional set. -/
theorem exists_countable_lipschitz_cover_limitMap_positive_cutoff
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) :
    ∃ C : Set (EuclideanSpace ℝ (Fin k) → E), C.Countable ∧
      (∀ f ∈ C, ∃ K : ℝ≥0, LipschitzWith K f) ∧
      {x | x ∈ range (d.limitMap hF) ∧ x ∈ ball (0 : E) 1 ∧ 0 < c x} ⊆
        ⋃ f ∈ C, range f := by
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  obtain ⟨a, _ha0, _ha⟩ := hF.exists_seed_affine_isometry
  let f : EuclideanSpace ℝ (Fin k) → E := d.limitMap hF ∘ a
  let T : Set (EuclideanSpace ℝ (Fin k)) :=
    {u | f u ∈ ball (0 : E) 1 ∧ 0 < c (f u)}
  have hsmooth (u : EuclideanSpace ℝ (Fin k)) (hu : u ∈ T) :
      ContDiffAt ℝ 1 f u := by
    exact (d.contDiffAt_limitMap_comp_affineIsometry_of_cutoff_pos hF hsmall
      a u hu.1 hu.2).of_le (by simp)
  obtain ⟨C, hC, hLip, hcover⟩ :=
    Set.exists_countable_lipschitz_cover_image_of_contDiffAt hsmooth
  refine ⟨C, hC, hLip, ?_⟩
  rintro x ⟨⟨p, hp⟩, hxball, hcx⟩
  obtain ⟨u, hu⟩ := a.surjective p
  have hfu : f u = x := by
    dsimp only [f, Function.comp_apply]
    rw [hu]
    exact hp
  apply hcover
  refine ⟨u, ?_, hfu⟩
  change f u ∈ ball (0 : E) 1 ∧ 0 < c (f u)
  rw [hfu]
  exact ⟨hxball, hcx⟩

end Reifenberg.CutoffData
