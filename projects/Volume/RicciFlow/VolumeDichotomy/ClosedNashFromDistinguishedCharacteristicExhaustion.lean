/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNashOnExhaustingCharacteristicCharts
import RicciFlow.VolumeDichotomy.ClosedHeatLawOnOverlappingCharacteristicCharts
import RicciFlow.VolumeDichotomy.ClosedDistinguishedExhaustionForOrdinaryRows

/-! # Pointed Nash entropy from the distinguished exhaustion of overlapping charts -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- On the prescribed slices, a single exhaustion in the distinguished measure
suffices for equality of the original pointed Nash entropies. The chart images
may overlap; only their actual endpoint agreement and restricted laws are used. -/
theorem ambientPointedNashBefore_eq_of_distinguished_characteristic_exhaustion {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (X Y : Q.flow.SpaceTime)
    (s : Iio (X.time : ℝ)) (t : Iio (Y.time : ℝ))
    {U : ℕ → ℕ → Type*} :
    let s' : Q.times := ⟨s,full.ge ((show (s : ℝ) < X.time from s.2).le.trans
      (Q.subset X.time.2))⟩
    let t' : Q.times := ⟨t,full.ge ((show (t : ℝ) < Y.time from t.2).le.trans
      (Q.subset Y.time.2))⟩
    let μ := Q.flow.kernel s' X.time s.2.le X.point
    let ν := Q.flow.kernel t' Y.time t.2.le Y.point
    let k (x : Q.flow.Slice s') := Q.flow.regularPartHeatKernel X ⟨s',x⟩
    let l (y : Q.flow.Slice t') := Q.flow.regularPartHeatKernel Y ⟨t',y⟩
    let a := 4*Real.pi*((X.time : ℝ)-s)
    let b := 4*Real.pi*((Y.time : ℝ)-t)
    ∀ (e : (n i : ℕ) → U n i → Q.flow.Slice s') (k' : (n i : ℕ) → U n i → Q.flow.Slice t'),
      (∀ n i, MeasurableSet (range (e n i))) → (∀ n i, MeasurableSet (range (k' n i))) →
      (∀ n i j x y, e n i x = e n j y ↔ k' n i x = k' n j y) →
      (∀ n i, ∃ (A : Q.flow.RegularChart) (hs : (s : ℝ) ∈ A.openTimes) (V : Opens A.Carrier),
        range (e n i) ⊆ range (A.slice ⟨s, hs.1⟩ ∘ (Subtype.val : V → A.Carrier))) →
      Tendsto (fun n => (Q.conjugate.probability s' : Measure (Q.flow.Slice s'))
        (⋃ i, range (e n i))ᶜ) atTop (𝓝 0) →
      (∀ n i (C : Set (U n i)), (μ.restrict (e n i '' C)).map (fun x => a^2 * k x) =
        (ν.restrict (k' n i '' C)).map (fun y => b^2 * l y)) →
      ambientPointedNashBefore Q full X s = ambientPointedNashBefore Q full Y t := by
  intro s' t' μ ν k l a b e k' me mk ids chart loss law
  let S n i := range (e n i)
  let T n i := range (k' n i)
  have rowLoss : Tendsto (fun n => μ (⋃ i, S n i)ᶜ) atTop (𝓝 0) :=
    closedKernel_loss_tends_to_zero_of_distinguished_loss Q.flow Q.conjugate s' X.time
      s.2 X.point (fun n => (⋃ i, S n i)ᶜ) loss
  apply ambientPointedNashBefore_eq_of_exhausting_regular_pieces Q full X Y s t
    (fun n => disjointed (S n)) (fun n => disjointed (T n))
    (fun n => MeasurableSet.disjointed (me n)) (fun n => MeasurableSet.disjointed (mk n))
    (fun n => disjoint_disjointed _) (fun n => disjoint_disjointed _)
  · intro n i
    obtain ⟨A, hs, V, sub⟩ := chart n i
    exact ⟨A, hs, V, (disjointed_subset (S n) i).trans sub⟩
  · simpa only [iUnion_disjointed] using rowLoss
  · intro n i
    obtain ⟨C, src, dst⟩ :=
      closedChart_disjointed_images_of_matching_endpoints (e n) (k' n) (ids n) i
    exact src ▸ dst ▸ law n i C

end RicciFlow.VolumeDichotomy
