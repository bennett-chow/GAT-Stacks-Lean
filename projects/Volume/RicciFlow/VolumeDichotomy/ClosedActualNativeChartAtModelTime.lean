/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential

/-! # A selected native chart at the prescribed physical model time -/
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry Bamler Bamler.MetricFlow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy

/-- The actual covered point supplies a native chart from the same selected atlas,
at its prescribed real clock, without changing the original spacetime point. -/
theorem actual_native_chart_at_physical_model_time {I : Set ℝ} (F : MetricFlow.{u} I)
    (A : Set F.RegularChart) (n : ℕ) (x : CoveredRegularSpacetime F A n)
    (t : ℝ) (clock : CoveredSpacetime.clock x = t) :
    ∃ (φ : F.RegularChart) (_ : φ ∈ A) (_ : φ.dim = n)
      (ht : t ∈ interior φ.times) (y : φ.Carrier),
        φ.toSpaceTime (y,⟨t,interior_subset ht⟩) = (CoveredRegularSpacetime.nativePoint x).val := by
  obtain ⟨φ,hφ,hn,p,hit⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime x
  have time : (p.1 : ℝ) = t := by
    rw [← φ.clock_toCoveredRegularSpacetime hφ hn p,hit,clock]
  have prior : (p.1 : ℝ) ∈ interior φ.times := interior_mono (fun _ h => h.1) p.1.property
  have ht : t ∈ interior φ.times := time ▸ prior
  have raw := congrArg (fun z : CoveredRegularSpacetime F A n =>
    (CoveredRegularSpacetime.nativePoint z).val) hit
  change φ.toSpaceTime (p.2,⟨p.1,interior_subset prior⟩) =
    (CoveredRegularSpacetime.nativePoint x).val at raw
  have same : (⟨p.1,interior_subset prior⟩ : φ.times) = ⟨t,interior_subset ht⟩ := Subtype.ext time
  exact ⟨φ,hφ,hn,ht,p.2,(congrArg (fun r : φ.times => φ.toSpaceTime (p.2,r)) same).symm.trans raw⟩

end RicciFlow.VolumeDichotomy
