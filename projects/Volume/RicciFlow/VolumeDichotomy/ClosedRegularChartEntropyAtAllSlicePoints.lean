/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineCompletedProductMarginals

/-! # Recognizing a regular entropy reference at every pole of a native slice -/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- An earlier age with the required potential mean at each occupied regular chart
point suffices for every four-dimensional slice-manifold pole. All kernels are the
ambient transition measures of the given flow. -/
theorem regular_reference_entropy_of_chart_ages (ε : ℝ)
    (ages : ∀ (φ : F.RegularChart) (q : φ.Carrier) (t : φ.times),
      t.val ∈ φ.openTimes → φ.dim = 4 →
      let z := φ.toSpaceTime (q, t)
      ∃ s : I, ∃ hst : s < z.time,
        -ε / 2 ≤ (∫ y, -Real.log (F.regularPartHeatKernel z ⟨s, y⟩) -
          2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s)) ∂F.kernel s z.time hst.le z.point) - 2) :
    ∀ (t : I) (x : SliceManifold F t 4), let p := SliceManifold.toSlice (F := F) t.2 x
      ∃ s : I, ∃ hst : s < t,
        -ε / 2 ≤ (∫ y, -Real.log (F.regularPartHeatKernel ⟨t, p⟩ ⟨s, y⟩) -
          2 * Real.log (4 * Real.pi * ((t : ℝ) - s)) ∂F.kernel s t hst.le p) - 2 := by
  intro t x
  obtain ⟨φ, hφ, q, rfl⟩ := x.exists_eq_toSliceManifold
  exact ages φ q ⟨t, hφ.1.1⟩ hφ.1 hφ.2

end RicciFlow.VolumeDichotomy
