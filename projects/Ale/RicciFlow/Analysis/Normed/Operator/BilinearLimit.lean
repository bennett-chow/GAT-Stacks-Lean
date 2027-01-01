/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Exact equivariance of a norm limit of continuous bilinear maps -/

open Filter
open scoped Topology
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} [NeBot l]

/-- An exact fixed linear symmetry passes to the norm limit of the same
continuous bilinear maps, in both input slots and the output. -/
theorem bilinear_equivariance_of_tendsto
    (B : ι → E →L[ℝ] E →L[ℝ] E) (Blim : E →L[ℝ] E →L[ℝ] E)
    (hlim : Tendsto B l (𝓝 Blim)) (A : E →L[ℝ] E)
    (hact : ∀ n u v, A (B n u v) = B n (A u) (A v)) (u v : E) :
    A (Blim u v) = Blim (A u) (A v) := by
  have hc : Continuous (fun T : E →L[ℝ] E →L[ℝ] E => A (T u v)) := by fun_prop
  have hd : Continuous (fun T : E →L[ℝ] E →L[ℝ] E => T (A u) (A v)) := by fun_prop
  have hleft := hc.continuousAt.tendsto.comp hlim
  have hright := hd.continuousAt.tendsto.comp hlim
  change Tendsto (fun n => A (B n u v)) l _ at hleft
  change Tendsto (fun n => B n (A u) (A v)) l _ at hright
  simp only [hact] at hleft
  exact tendsto_nhds_unique hleft hright

end ContinuousLinearMap
