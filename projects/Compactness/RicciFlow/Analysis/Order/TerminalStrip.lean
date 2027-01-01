/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Order.UniformPointwiseConvergence
/-! # Uniform increment control on a terminal strip -/
open Set Filter TopologicalSpace
open scoped Topology
/-- Uniform convergence to a continuous function on a compact set gives one
terminal strip and one common tail controlling every increment to its greatest time. -/
theorem IsCompact.exists_eventual_terminal_strip {I : Set ℝ} {K : Set I}
    (hK : IsCompact K) (f : ℕ → I → ℝ) (D : I → ℝ) (hD : ContinuousOn D K)
    (hconv : TendstoUniformlyOn f D atTop K) (T : I) (hT : T ∈ K)
    (hmax : ∀ t ∈ K, t ≤ T) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ ∧
      ∀ᶠ n in atTop, ∀ t ∈ K, (T : ℝ) - a < t → f n T - f n t < η := by
  obtain ⟨d,hd,hDc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hD) (η / 3) (by positivity)
  refine ⟨min δ d,lt_min hδ hd,min_le_left _ _,?_⟩
  have hu := Metric.tendstoUniformlyOn_iff.mp hconv (η / 3) (by positivity)
  filter_upwards [hu] with n hn
  intro t ht hnear
  have hdist : dist T t < d := by
    rw [Subtype.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ T from hmax t ht))]
    have hb := min_le_right δ d
    linarith
  have hdd := hDc T hT t ht hdist
  have hleft := hn T hT
  have hright := hn t ht
  rw [Real.dist_eq,abs_lt] at hdd hleft hright
  linarith [hdd.2,hleft.1,hright.2]
