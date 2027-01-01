/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TensorRicci

/-! # The squared norm of a constant diagonal tensor on a disk -/

open Filter
open scoped ContDiff Topology

namespace Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {G H : E → Matrix (Fin n) (Fin n) ℂ} {s : Fin n → ℝ} {U : E → ℝ}

/-- In the tensor product metric each pair of coefficients couples
two entries. No off-diagonal identity is needed away from zero. -/
def HasDiagonalTensorNorm (G H : E → Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℝ)
    (U : E → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : E), U z = ∑ i, ∑ j, s i * s j * (G z i j * H z i j).re

/-- Only the diagonal terms survive in the central norm. -/
theorem HasDiagonalTensorNorm.center (eq : HasDiagonalTensorNorm G H s U)
    (g : IsStationaryMetric G) (h : IsStationaryMetric H) :
    ∑ i, s i ^ 2 = U 0 := by
  rw [eq.self_of_nhds, g.center, h.center]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hij
    simp [Ne.symm hij]
  exact fun hi => False.elim (hi (Finset.mem_univ _))

/-- Smoothness follows from the metric components, even if a pointwise
isometric identification used to record the norm is discontinuous. -/
theorem HasDiagonalTensorNorm.smooth (eq : HasDiagonalTensorNorm G H s U)
    (g : IsStationaryMetric G) (h : IsStationaryMetric H) (u v : E) :
    ContDiffAt ℝ 2 (U ∘ Real.axisMap u v) 0 := by
  have cd : ContDiff ℝ ∞ (fun z => ∑ i, ∑ j, s i * s j * (G z i j * H z i j).re) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul
      (Complex.reCLM.contDiff.comp ((g.smooth i j).mul (h.smooth i j)))
  have lim : Tendsto (Real.axisMap u v) (𝓝 0) (𝓝 0) := by
    simpa [Real.axisMap] using (Real.axisMap_contDiff u v).continuous.tendsto 0
  exact ((cd.comp (Real.axisMap_contDiff u v)).contDiffAt.of_le (by simp)).congr_of_eventuallyEq
    (lim.eventually eq)

/-- Read off the two real restrictions of the same squared norm. -/
theorem HasDiagonalTensorNorm.axes (eq : HasDiagonalTensorNorm G H s U)
    (g : IsStationaryMetric G) (h : IsStationaryMetric H) (u v : E) :
    Real.HasTensorAxis (fun t : ℝ => U (Real.axisMap u v (t • (1 : ℂ))))
      s (tensorSecond G H u) ∧
    Real.HasTensorAxis (fun t : ℝ => U (Real.axisMap u v (t • Complex.I)))
      s (tensorSecond G H v) := by
  have lim (w : E) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • w)).tendsto 0
  refine ⟨g.tensor h u ?_, g.tensor h v ?_⟩
  · filter_upwards [(lim u).eventually eq] with t ht
    simpa [Real.axisMap, Complex.real_smul] using ht
  filter_upwards [(lim v).eventually eq] with t ht
  simpa [Real.axisMap, Complex.real_smul] using ht

end Matrix
