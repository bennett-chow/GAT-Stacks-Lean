/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffLoss

/-! # The physical clock along every surviving maximal characteristic -/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A unit-speed physical time function advances by the elapsed time on the entire
maximal interval, including for trajectories that pass through different product charts. -/
theorem maximal_characteristic_physical_clock
    (Z : (p : M) → TangentSpace I p)
    (smooth : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (τ : M → ℝ) (sm : ContMDiff I 𝓘(ℝ) ∞ τ) (unit : ∀ p, mvfderiv I τ p (Z p) = 1)
    (p : M) {r : ℝ} (hr : r ∈ maximalIntegralCurveInterval Z p) :
    τ (maximalIntegralCurve Z p r) = τ p + r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have one := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (one p)
  have derivative (u : ℝ) (hu : u ∈ maximalIntegralCurveInterval Z p) :
      HasDerivAt (fun q => τ (maximalIntegralCurve Z p q) - q) 0 u := by
    have d := maximal_characteristic_cutoff_hasDerivAt Z smooth τ sm p hu
    rw [unit] at d
    simpa only [sub_self,id_eq] using d.fun_sub (hasDerivAt_id u)
  have constant := isOpen_maximalIntegralCurveInterval.is_const_of_deriv_eq_zero
    isPreconnected_maximalIntegralCurveInterval
    (fun u hu => (derivative u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (derivative u hu).deriv) hr zero
  simpa only [maximalIntegralCurve_zero zero, sub_zero, sub_eq_iff_eq_add] using constant

end RicciFlow.VolumeDichotomy
