/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ExplicitPathLength
import Mathlib.Topology.Order.IntermediateValue

/-!
# Enlarged balls covered by neighborhoods of the original closed ball
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Calculus
open scoped Topology ENNReal ContDiff Manifold
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Every enlarged open metric ball is covered by fixed-radius neighborhoods of the
original closed ball. Near-minimizing paths suffice; no completeness is required. -/
theorem exists_near_closed_ball_of_mem_enlarged_ball
    (g : SmoothRiemannianMetric I M) (x z : M) {A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d)
    (hz : riemannianEDistOf g x z < ENNReal.ofReal (A + d)) :
    ∃ q, riemannianEDistOf g x q ≤ ENNReal.ofReal A ∧
      riemannianEDistOf g q z < ENNReal.ofReal d := by
  by_cases hzx : riemannianEDistOf g x z ≤ ENNReal.ofReal A
  · exact ⟨z, hzx, by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr hd⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_riemannianPathELength_lt g x z _ hz
  have hf : ContinuousOn (fun s : ℝ => riemannianEDistOf g x (γ s)) (Icc 0 1) :=
    (continuous_riemannianEDistOf g x).comp_continuousOn hγ.continuous.continuousOn
  have hin : ENNReal.ofReal A ∈ Icc (riemannianEDistOf g x (γ 0))
      (riemannianEDistOf g x (γ 1)) := by
    rw [h0, h1, riemannianEDistOf_self]
    exact ⟨zero_le, (lt_of_not_ge hzx).le⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one hf hin
  dsimp only at he
  have hpiece : PiecewiseContMDiffOn I 1 γ 0 1 := .of_contMDiffOn hγ.contMDiffOn
  have hprefix := riemannianEDistOf_le_riemannianPathELength g γ
    (hpiece.mono_Icc le_rfl hu.1 hu.2) hu.1
  have hsuffix := riemannianEDistOf_le_riemannianPathELength g γ
    (hpiece.mono_Icc hu.1 hu.2 le_rfl) hu.2
  rw [h0, he] at hprefix
  rw [h1] at hsuffix
  refine ⟨γ u, he.le, ?_⟩
  have hsum := (add_le_add hprefix hsuffix).trans_lt
    ((riemannianPathELength_add g γ hu.1 hu.2).trans_lt hlen)
  rw [ENNReal.ofReal_add hA hd.le] at hsum
  exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum

end DifferentialGeometry
