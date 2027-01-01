/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineSliceComparison
import RicciFlow.VolumeDichotomy.WorldlineDistanceInduction
import RicciFlow.VolumeDichotomy.WorldlineCompleteImage

/-! # Continuity of actual worldline distance from compact-ball first exit -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Completeness of the actual slice metric, with its sigma compact topology
derived from the actual regular spacetime. -/
def CompleteWorldlineSlice (t : ℝ) (n : ℕ) : Prop :=
  let := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  RiemannianMetricComplete (SliceManifold.metric F t n)

/-- On a complete slice, the distance of the two actual transported points is
continuous in time. Finiteness of their initial distance is explicit, permitting
a disconnected manifold as long as the two points lie in one component. -/
theorem worldline_distance_continuousAt_of_complete_slice {t : ℝ} (ht : t ∈ interior I)
    (n : ℕ) [NeZero n] (p q : SliceManifold F t n)
    (hcomplete : CompleteWorldlineSlice F hI hIn t n)
    (hfinite : riemannianEDistOf (SliceManifold.metric F t n) p q ≠ ⊤) :
    let S := F.regularPartSpacetime hI hIn hcompat
    ContinuousAt (fun r => (S.sliceEDist r (S.survivalPoint (p : F.regularPart) r)
      (S.survivalPoint (q : F.regularPart) r)).toReal) t := by
  intro S
  let := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (NeZero.ne n)⟩
  change RiemannianMetricComplete (SliceManifold.metric F t n) at hcomplete
  let d₀ := riemannianEDistOf (SliceManifold.metric F t n) p q
  let D := fun r => S.sliceEDist r (S.survivalPoint (p : F.regularPart) r)
    (S.survivalPoint (q : F.regularPart) r)
  have hvalue : D t = d₀ := by
    have hp := S.survivalPoint_time (p : F.regularPart)
    have hq := S.survivalPoint_time (q : F.regularPart)
    rw [show S.time (p : F.regularPart) = t from p.time_val] at hp
    rw [show S.time (q : F.regularPart) = t from q.time_val] at hq
    dsimp [D,d₀]
    rw [hp,hq]
    exact SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat p q
  change Tendsto (fun r => (D r).toReal) (𝓝 t) (𝓝 (D t).toReal)
  rw [hvalue]
  apply worldline_distance_tendsto_of_multiplicative_comparison ENNReal.toReal_nonneg
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  intro C hC
  let R := C ^ 2 * d₀.toReal + 1
  have hCsq : 1 < C ^ 2 := by nlinarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hqball : q ∈ riemannianBallOf (SliceManifold.metric F t n) p R := by
    change d₀ < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal (show d₀ ≠ ⊤ from hfinite)]
    apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
    dsimp [R]
    nlinarith [ENNReal.toReal_nonneg (a := d₀)]
  have hcmp := worldline_eventually_sliceEDist_comparison F hI hIn hcompat ht n p q hC
    (hcomplete.closedEBall_isCompact p R) hqball (by dsimp [R]; linarith)
  filter_upwards [hcmp] with r hr
  have hf : D r ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hr.1
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hr.1
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hr.2
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_lt_one.trans hC).le]
    using And.intro hu hl

end RicciFlow.VolumeDichotomy
