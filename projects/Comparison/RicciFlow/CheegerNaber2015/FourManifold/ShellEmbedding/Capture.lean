/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Assemble
import RicciFlow.CheegerNaber2015.RegularConvergence.Windows

/-! Capture of bounded original points by the same buffered windows as the smooth inverses. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {Y : Type*} [MetricSpace Y] {U : TopologicalSpace.Opens Y}
  [ChartedSpace (Coordinates n) U] [IsManifold (𝓡 n) ∞ U]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {J : Type*} [Finite J] {C : RegularChartFamily J U M g} {q : SmoothRiemannianMetric (𝓡 n) U}
  {p : ∀ i, M i} {F : ∀ i, M i → Y} {K L : Set U}

/-- Every bounded original point whose GH mark is near the compact set belongs to the actual
source window. The buffer is uniform in the sequence and can be chosen before the bound D. -/
theorem IsRegularChartCover.captures_sourceWindow
    (H : IsRegularChartCover q C p F ((Subtype.val : U → Y) '' K))
    (hK : IsCompact K) (hKL : K ⊆ interior L) :
    ∃ d > 0, ∀ D : ℝ, ∀ᶠ i in atTop, ∀ z, (riemannianEDistOf (g i) z (p i)).toReal < D →
      F i z ∈ cthickening d ((Subtype.val : U → Y) '' K) → z ∈ C.sourceWindow L i := by
  let K' := (Subtype.val : U → Y) '' K
  let L' := (Subtype.val : U → Y) '' interior L
  have hopen : IsOpen L' := U.isOpen.isOpenMap_subtype_val _ isOpen_interior
  obtain ⟨d,hd,hsub⟩ := (hK.image continuous_subtype_val).exists_cthickening_subset_open
    hopen (image_mono hKL)
  obtain ⟨ρ,hρ,_,hc⟩ := H.neighborhoods
  let t := min ρ (d/3)
  have ht : 0 < t := lt_min hρ (by positivity)
  refine ⟨t,ht,fun D => ?_⟩
  filter_upwards [hc D,eventually_all.mpr fun j => H.comparison j t ht] with i hi hi'
  intro z hz hnear
  obtain ⟨j,w,hw,hwz⟩ := hi z hz (cthickening_mono (min_le_left ρ (d/3)) K' hnear)
  have hw' : w ∈ ball 0 (C.inner j) := ball_subset_ball (half_le_self (C.inner_pos j).le) hw
  have hmid := ball_subset_closedBall (ball_subset_ball (C.inner_lt j).le hw')
  have hdw : dist (C.model j w : Y) (F i z) < t := hwz ▸ hi' j w hmid
  have hmem : (C.model j w : Y) ∈ cthickening t (cthickening t K') :=
    mem_cthickening_of_dist_le _ _ _ _ hnear hdw.le
  have hbound : t + t ≤ d := by linarith [min_le_right ρ (d/3)]
  have hL : (C.model j w : Y) ∈ L' :=
    hsub (cthickening_mono hbound K' (cthickening_cthickening_subset ht.le ht.le _ hmem))
  obtain ⟨y,hy,he⟩ := hL
  have hwL : C.model j w ∈ interior L := (Subtype.ext he : y = C.model j w) ▸ hy
  exact mem_iUnion.mpr ⟨j,w,⟨hw', hwL⟩,hwz⟩

end DifferentialGeometry.HarmonicRadius
