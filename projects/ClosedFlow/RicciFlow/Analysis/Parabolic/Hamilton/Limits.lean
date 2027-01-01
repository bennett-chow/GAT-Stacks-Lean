/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.EntropyEvolution

/-! # Removing positive regularization and an initial time gap -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Parabolic

/-- Positive regularization can be removed at every positive value, retaining
the same amplitude-independent constant. -/
theorem hamilton_estimate_of_regularizations {s H A z C : ℝ}
    (hz : 0 < z) (hAz : z ≤ A)
    (h : ∀ ε : ℝ, 0 < ε →
      s * (H / (z + ε)) ≤ C * (hamiltonEntropy (A + ε) (z + ε) + (z + ε))) :
    s * (H / z) ≤ C * (hamiltonEntropy A z + z) := by
  have hA : 0 < A := hz.trans_le hAz
  have hzfun : ContinuousAt (fun ε : ℝ => z + ε) 0 := continuousAt_const.add continuousAt_id
  have hAfun : ContinuousAt (fun ε : ℝ => A + ε) 0 := continuousAt_const.add continuousAt_id
  have hl : ContinuousAt (fun ε : ℝ => s * (H / (z + ε))) 0 :=
    continuousAt_const.mul (continuousAt_const.div hzfun (by simpa only [add_zero] using hz.ne'))
  have hr : ContinuousAt
      (fun ε : ℝ => C * (hamiltonEntropy (A + ε) (z + ε) + (z + ε))) 0 := by
    exact continuousAt_const.mul
      ((hzfun.mul ((hAfun.log (by simpa only [add_zero] using hA.ne')).sub
        (hzfun.log (by simpa only [add_zero] using hz.ne')))).add hzfun)
  have hl' : Tendsto (fun ε : ℝ => s * (H / (z + ε))) (𝓝[>] 0) (𝓝 (s * (H / z))) := by
    simpa only [add_zero] using hl.tendsto.mono_left nhdsWithin_le_nhds
  have hr' : Tendsto (fun ε : ℝ => C * (hamiltonEntropy (A + ε) (z + ε) + (z + ε)))
      (𝓝[>] 0) (𝓝 (C * (hamiltonEntropy A z + z))) := by
    simpa only [add_zero] using hr.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto hl' hr' (he.mono fun ε hε => h ε hε)

/-- A bound on every later starting slab gives the same elapsed-time bound
from the original initial time. The right side is independent of the gap. -/
theorem elapsed_time_bound_of_shorter_slabs {s E R : ℝ} (hs : 0 < s)
    (h : ∀ δ ∈ Ioo (0 : ℝ) s, (s - δ) * E ≤ R) : s * E ≤ R := by
  have hc : Continuous (fun δ : ℝ => (s - δ) * E) := by fun_prop
  have hl : Tendsto (fun δ : ℝ => (s - δ) * E) (𝓝[>] 0) (𝓝 (s * E)) := by
    simpa only [sub_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) s := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds] with δ hδ hδs
    exact ⟨hδ, hδs⟩
  exact le_of_tendsto hl (hnear.mono fun δ hδ => h δ hδ)

end RicciFlow.Analysis.Parabolic
