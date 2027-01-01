/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSmoothLocalPhysicalTrajectory

/-! # The actual maximal soliton trajectories on a surviving closed slab -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- Survival to the final time supplies the entire smooth trajectory on the
closed slab with its prescribed physical velocity. -/
theorem closedPhysicalTrajectory_on_surviving_slab
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1) (s t : ℝ) (x : M)
    (survives : t - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    let γ (r : ℝ) := (maximalIntegralCurve Z (s, x) (r-s)).2
    γ s = x ∧ ∀ q ∈ Icc s t, ContMDiffAt 𝓘(ℝ) I ∞ γ q ∧
      HasMFDerivAt 𝓘(ℝ) I γ q ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (q,γ q)).2) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro γ
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (h1 (s,x))
  refine ⟨by simp only [γ,sub_self,maximalIntegralCurve_zero zero],?_⟩
  intro q hq
  have hq' : q-s ∈ maximalIntegralCurveInterval Z (s,x) :=
    ordConnected_maximalIntegralCurveInterval.out zero survives
      ⟨sub_nonneg.mpr hq.1,sub_le_sub_right hq.2 s⟩
  exact closedPhysicalTrajectory_maximal_velocity Z smooth clock s q x hq'

end RicciFlow.VolumeDichotomy
