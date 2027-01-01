/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialReferenceVolumeRicci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The affine change of gauge on the regular locus -/

open Filter Manifold FCapacityReferenceVolumeRicciProof
open scoped Manifold Topology

namespace MMPCheck.Projective

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V]

/-- The two reference potentials are changed by their original chart germs.
The time-dependent correction is subtracted exactly once. This is the full
two-slot equality, valid for each time and each tangent pair. -/
theorem ambient_gauge_ddc {x : V} {H K P R : V → ℝ}
    (hH : H =ᶠ[𝓝 x] P) (hK : K =ᶠ[𝓝 x] R) {T : ℝ} (hT : T ≠ 0)
    (t : ℝ) (A B φ : V → ℝ) (u w : TangentSpace 𝓘(ℝ, E) x) :
    localDdc (fun y => (1 - t / T) * (H y - A y) +
      t / T * (K y - (A y + T * B y)) + φ y) x u w =
    localDdc (fun y => (1 - t / T) * P y + t / T * R y - A y - t * B y + φ y) x u w := by
  apply localDdc_congr
  filter_upwards [hH, hK] with y hy hz
  rw [hy, hz]
  field_simp
  ring

end MMPCheck.Projective
