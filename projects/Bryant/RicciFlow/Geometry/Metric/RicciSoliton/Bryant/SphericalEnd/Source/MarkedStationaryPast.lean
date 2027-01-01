/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedPointedPast
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat

/-! # The probability on a supported strict-past slice in stationary coordinates -/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal
universe u v
namespace BryantBlueprint.SphericalEnd
variable {X : Type v} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hdom : Iio (0 : ℝ) ⊆ P.times)
  (e : SliceCoordinates X (P.flow.restrict hdom)) (b : Iio (0 : ℝ)) (x : X)
  {a : ℝ} (hW : Ioc a (b : ℝ) ⊆ P.times) (hT : IsGreatest (Ioc a (b : ℝ)) b)
local notation "pb" => (Subtype.mk (b : ℝ) (hdom (Subtype.property b)) : Subtype P.times)
local notation "Q" => P.closedPointedPast pb (e b x) hW hT

/-- Removing the terminal time recovers the entire stationary slice with its Borel structure. -/
def markedPastCoordinates (s : Ioc a (b : ℝ)) (hs : (s : ℝ) < b) :
    (Q).flow.Slice s ≃ᵐ X :=
  let j := P.closedPointedPastFlowIsometry pb (e b x) hW hT Ioo_subset_Ioc_self Ioo_subset_Iio_self
  ((j.slice ⟨s,s.2.1,hs⟩).toHomeomorph.toMeasurableEquiv).trans
    (e ⟨s,hs.trans b.2⟩).symm.toMeasurableEquiv

theorem markedPastCoordinates_apply (s : Ioc a (b : ℝ)) (hs : (s : ℝ) < b)
    (y : (Q).flow.Slice s) :
    markedPastCoordinates hdom e b x hW hT s hs y = (e ⟨s,hs.trans b.2⟩).symm y.val := rfl

/-- The law of the marked earlier slice is exactly the physical backward law of the
given stationary pole, including a pole with nontrivial isotropy. -/
theorem map_markedPastCoordinates (s : Ioc a (b : ℝ)) (hs : (s : ℝ) < b) :
    ((Q).conjugate.probability s : Measure ((Q).flow.Slice s)).map
      (markedPastCoordinates hdom e b x hW hT s hs) =
      (backwardProbabilityIn e b x ⟨s,hs⟩ : Measure X) := by
  let M := ((Q).conjugate.probability s).toMeasure
  let J := (e ⟨s,hs.trans b.2⟩).symm
  let i : (Q).flow.Slice s → (P.flow.restrict hdom).Slice ⟨s,hs.trans b.2⟩ := fun y => y.val
  have hi : Isometry i := fun _ _ => rfl
  change M.map (J ∘ i) = _
  rw [← Measure.map_map J.continuous.measurable hi.continuous.measurable]
  have h := ofConjugateHeatFlowSupport_map_probability
    (P.closedPointedPastMeasure pb (e b x) hW hT) s
  rw [show M.map i = _ from h,
    (P.flow.restrict hW).conjugateHeatKernelOfGreatest_probability hT (e b x) s]
  rfl

end BryantBlueprint.SphericalEnd
