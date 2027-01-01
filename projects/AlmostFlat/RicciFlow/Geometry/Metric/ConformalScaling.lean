/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Conformal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! # Actual conformal metric identities under positive tensor scaling -/

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Subtracting half the logarithm compensates exactly for positive metric tensor scaling. -/
theorem conformalMetric_scaleMetric_sub (g : SmoothRiemannianMetric I M)
    (a : ℝ) (ha : 0 < a) (u : C^∞⟮I, M; ℝ⟯) :
    conformalMetric (scaleMetric a ha g) (u - ContMDiffMap.const (Real.log a / 2)) =
      conformalMetric g u := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change Real.exp (2 * (u x - Real.log a / 2)) * (a * g.inner x v w) =
    Real.exp (2 * u x) * g.inner x v w
  rw [show 2 * (u x - Real.log a / 2) = 2 * u x - Real.log a by ring,
    Real.exp_sub, Real.exp_log ha]
  field_simp [ha.ne']

/-- The inverse exponent translation expresses every conformal metric of the scaled input. -/
theorem conformalMetric_scaleMetric (g : SmoothRiemannianMetric I M)
    (a : ℝ) (ha : 0 < a) (u : C^∞⟮I, M; ℝ⟯) :
    conformalMetric (scaleMetric a ha g) u =
      conformalMetric g (u + ContMDiffMap.const (Real.log a / 2)) := by
  have h := conformalMetric_scaleMetric_sub g a ha
    (u + ContMDiffMap.const (Real.log a / 2))
  have he : (u + ContMDiffMap.const (Real.log a / 2) -
      ContMDiffMap.const (Real.log a / 2) : C^∞⟮I, M; ℝ⟯) = u := by
    ext x
    change u x + Real.log a / 2 - Real.log a / 2 = u x
    ring
  rw [he] at h
  exact h

end DifferentialGeometry.SmoothRiemannianMetric
