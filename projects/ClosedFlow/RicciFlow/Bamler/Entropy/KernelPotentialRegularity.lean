/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Joint earlier-time regularity of the actual kernel potential -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual normalized kernel potential is jointly smooth in the earlier
time and position, up to the earliest slab face and strictly before the pole. -/
theorem kernelPotential_contMDiffOn_earlier
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (x : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ kernelPotential g K q.1 T x q.2) (Ico a T ×ˢ univ) := by
  have hk := hK.smooth.contMDiff_earlier hTb x
  intro q hq
  have hl := (Real.contDiffAt_log.mpr
    (hK.positive q.1 T hq.1.1 hq.1.2 hTb x q.2).ne').comp_contMDiffWithinAt
      (f := fun p : ℝ × M ↦ K x T p.2 p.1) (x := q) (hk q hq)
  have hbase : 0 < 4 * Real.pi * (T - q.1) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq.1.2)
  have hb : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ 4 * Real.pi * (T - p.1)) (Ico a T ×ˢ univ) q :=
    contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
  have ht := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffWithinAt
    (f := fun p : ℝ × M ↦ 4 * Real.pi * (T - p.1)) (x := q) hb
  exact hl.neg.sub (contMDiffWithinAt_const.mul ht)

end RicciFlow.Bamler.Entropy
