/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Bamler.MetricFlow.StarDimensionGeneral

/-! # Restricting finite spacetime covers to conjugate heat-kernel support

A covering center on a terminal slice may lie outside the pole support.
Recenter every ball meeting the set at one of its covered support points.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {J : Set ℝ} {F : MetricFlow.{u} J} (μ : F.ConjugateHeatFlow)

/-- The underlying full-flow spacetime point of a point in kernel support. -/
def supportCoverPoint (x : (ofConjugateHeatFlowSupport μ).flow.SpaceTime) : F.SpaceTime :=
  ⟨x.time, x.point.val⟩

/-- The native P-star ball on the supported flow is the inverse image of
the ambient ball, including when its base time is outside the flow. -/
theorem mem_support_starBall_iff
    (x y : (ofConjugateHeatFlowSupport μ).flow.SpaceTime) (r : ℝ≥0) :
    y ∈ (ofConjugateHeatFlowSupport μ).flow.starBall x r ↔
      supportCoverPoint μ y ∈ F.starBall (supportCoverPoint μ x) r := by
  constructor
  · intro hy
    obtain ⟨hb, hm⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨hb, (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
      μ x y r (r^2) (r^2) hb).mp hm⟩
  · intro hy
    obtain ⟨hb, hm⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨hb, (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
      μ x y r (r^2) (r^2) hb).mpr hm⟩

/-- A cover whose centers are allowed anywhere in the full flow gives a
supported cover with no more centers and twice the radius. Only the target
set needs the backward time buffer for the enlarged balls. -/
theorem exists_supported_cover_of_full_cover
    (S : Set (ofConjugateHeatFlowSupport μ).flow.SpaceTime) (r : ℝ≥0)
    (hb : ∀ x ∈ S, (x.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ J)
    (C : Finset F.SpaceTime) (hc : supportCoverPoint μ '' S ⊆ ⋃ c ∈ C, F.starBall c r) :
    ∃ D : Finset (ofConjugateHeatFlowSupport μ).flow.SpaceTime,
      D.card ≤ C.card ∧ (D : Set _) ⊆ S ∧
      S ⊆ ⋃ d ∈ D, (ofConjugateHeatFlowSupport μ).flow.starBall d (2*r) := by
  classical
  let D := C.filter (fun c => ∃ x ∈ S, supportCoverPoint μ x ∈ F.starBall c r)
  have hit (c : D) : ∃ x ∈ S, supportCoverPoint μ x ∈ F.starBall c.val r :=
    (Finset.mem_filter.mp c.property).2
  let pick := fun c : D => (hit c).choose
  have hp (c : D) := (hit c).choose_spec
  refine ⟨D.attach.image pick, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · simpa only [Finset.card_attach] using Finset.card_filter_le C
      (fun c => ∃ x ∈ S, supportCoverPoint μ x ∈ F.starBall c r)
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hp c).1
  · intro y hy
    obtain ⟨c, hc', hyc⟩ := mem_iUnion₂.mp (hc (mem_image_of_mem _ hy))
    let c' : D := ⟨c, Finset.mem_filter.mpr ⟨hc', y, hy, hyc⟩⟩
    let x := pick c'
    refine mem_iUnion₂.mpr ⟨x, Finset.mem_image_of_mem pick (Finset.mem_attach D c'), ?_⟩
    apply (mem_support_starBall_iff μ x y (2*r)).mpr
    obtain ⟨hcbase, hxc⟩ := mem_iUnion.mp (hp c').2
    obtain ⟨_, hy'⟩ := mem_iUnion.mp hyc
    have htime : r^2+r^2 ≤ (2*r)^2 := by
      calc
        r^2+r^2 = 2*(r^2) := (two_mul _).symm
        _ ≤ 4*(r^2) := mul_le_mul_of_nonneg_right (by norm_num) bot_le
        _ = (2*r)^2 := by ring
    exact mem_iUnion.mpr ⟨hb x (hp c').1, F.parabolicNeighborhood_subset_reverse_of_le
      (supportCoverPoint μ x) c r (r^2) (r^2) (2*r) ((2*r)^2) ((2*r)^2)
      le_rfl htime htime hcbase (hb x (hp c').1) hxc hy'⟩

end RicciFlow.VolumeDichotomy
