/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalHeatTimeWindowAfter
import RicciFlow.VolumeDichotomy.ClosedSignedChartHeatCommutation

/-! # A single signed heat direction for every ordered pair of chart slices

At the later time we use a rational outer interval above the earlier test.
Agreement of all the signed limits on overlaps then makes the resulting
identity independent of both interval choices.
-/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Compatible directions on the countable refinement give one spacetime
function. Its spatial restrictions commute with heat on every ordered pair
of interior slices before the terminal time, including nearby times. -/
theorem regularChart_signed_heat_on_all_ordered_slices {ι : Type*} (φ : ι → F.RegularChart)
    (h : ℝ) :
    let A := (i : ι) × OriginalChartTimeWindow (φ i) h
    let J (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ)
    ∀ v : ∀ k : A, ℝ × (φ k.1).Carrier → ℝ,
      (∀ (i j : A) t (x : (φ i.1).Carrier) (y : (φ j.1).Carrier),
        t ∈ J i → t ∈ J j → ∀ (hi : t ∈ (φ i.1).times) (hj : t ∈ (φ j.1).times),
          (φ i.1).toSpaceTime (x,⟨t,hi⟩) = (φ j.1).toSpaceTime (y,⟨t,hj⟩) →
            v i (t,x) = v j (t,y)) →
      (∀ (i j : A) {s t : ℝ}, s ∈ J i → t ∈ J j → s ≤ j.2.outerLeft →
        ∀ (hs : s ∈ (φ i.1).times) (ht : t ∈ (φ j.1).times)
          (U : Opens (φ i.1).Carrier) (V : Opens (φ j.1).Carrier),
          (U : Set (φ i.1).Carrier).Nonempty → (V : Set (φ j.1).Carrier).Nonempty →
          RegularChartSignedHeatCommutation (φ i.1) (φ j.1) hs ht U V
            (fun z => v i (s,z)) (fun z => v j (t,z))) →
      ∃ u : F.SpaceTime → ℝ,
        (∀ (k : A) {t : ℝ}, t ∈ J k → ∀ (ht : t ∈ (φ k.1).times) (x : (φ k.1).Carrier),
          u ((φ k.1).toSpaceTime (x,⟨t,ht⟩)) = v k (t,x)) ∧
        ∀ i j {s t : ℝ}, s < t → t < h → ∀ (hs : s ∈ interior (φ i).times)
          (ht : t ∈ interior (φ j).times) (U : Opens (φ i).Carrier) (V : Opens (φ j).Carrier),
          (U : Set (φ i).Carrier).Nonempty → (V : Set (φ j).Carrier).Nonempty →
          RegularChartSignedHeatCommutation (φ i) (φ j) (interior_subset hs) (interior_subset ht)
            U V (fun x => u ((φ i).toSpaceTime (x,⟨s,interior_subset hs⟩)))
            (fun y => u ((φ j).toSpaceTime (y,⟨t,interior_subset ht⟩))) := by
  classical
  intro A J v overlap comm
  let represents (z : F.SpaceTime) (w : ℝ) := ∃ (k : A) (x : (φ k.1).Carrier),
    ∃ ht : (z.time : ℝ) ∈ (φ k.1).times, (z.time : ℝ) ∈ J k ∧
      (φ k.1).toSpaceTime (x,⟨_,ht⟩) = z ∧ v k (z.time,x) = w
  let u (z : F.SpaceTime) := if hrep : ∃ w, represents z w then hrep.choose else 0
  have onChart (k : A) {t : ℝ} (ht : t ∈ J k) (hin : t ∈ (φ k.1).times)
      (x : (φ k.1).Carrier) : u ((φ k.1).toSpaceTime (x,⟨t,hin⟩)) = v k (t,x) := by
    let z := (φ k.1).toSpaceTime (x,⟨t,hin⟩)
    have ex : ∃ w, represents z w := ⟨v k (t,x), k, x, hin, ht, rfl, rfl⟩
    change (if hrep : ∃ w, represents z w then hrep.choose else 0) = _
    rw [dite_eq_left ex]
    obtain ⟨l,y,hl,hJ,eqn,valeq⟩ := ex.choose_spec
    exact valeq.symm.trans (overlap l k t y x hJ ht hl hin eqn)
  refine ⟨u, onChart, ?_⟩
  intro i j s t hst hth hs ht U V hU hV
  obtain ⟨k,hk⟩ := exists_originalChartTimeWindow (φ i) hU.choose hs (hst.trans hth)
  obtain ⟨l,hsl,hl⟩ := exists_originalChartTimeWindow_after (φ j) hV.choose hst ht hth
  have e₁ := funext (onChart (⟨i,k⟩ : A) hk (interior_subset hs))
  have e₂ := funext (onChart (⟨j,l⟩ : A) hl (interior_subset ht))
  rw [e₁,e₂]
  exact comm ⟨i,k⟩ ⟨j,l⟩ hk hl hsl.le _ _ U V hU hV

end RicciFlow.VolumeDichotomy
