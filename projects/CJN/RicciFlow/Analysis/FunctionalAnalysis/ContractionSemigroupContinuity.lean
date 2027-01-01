/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Continuity of a contraction semigroup from its initial-value limit

The semigroup law and contraction bound control the difference at two times by
the increment from zero. Thus the strong initial-value limit implies strong
continuity on the whole nonnegative half-line.
-/

open Set Filter
open scoped Topology
namespace ContinuousLinearMap
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A contraction semigroup with the strong initial-value limit is strongly continuous at every
nonnegative time. -/
theorem continuousOn_of_contraction_semigroup
    (S : ℝ → X →L[𝕜] X)
    (hadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s))
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ 1)
    (hzero : ∀ v : X, Tendsto (fun t => S t v) (𝓝[Ici 0] 0) (𝓝 v)) (v : X) :
    ContinuousOn (fun t => S t v) (Ici 0) := by
  have hdiff (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      ‖S s v - S t v‖ ≤ ‖S |s - t| v - v‖ := by
    by_cases hts : t ≤ s
    · have hop : S s = (S t).comp (S (s - t)) := by
        calc S s = S (t + (s - t)) := by congr 1; ring
             _ = _ := hadd t (s - t) ht (sub_nonneg.mpr hts)
      rw [abs_of_nonneg (sub_nonneg.mpr hts), hop, comp_apply, ← map_sub]
      simpa only [one_mul] using (S t).le_of_opNorm_le (hbound t ht) (S (s - t) v - v)
    · have hst : s ≤ t := (le_of_not_ge hts)
      have hop : S t = (S s).comp (S (t - s)) := by
        calc S t = S (s + (t - s)) := by congr 1; ring
             _ = _ := hadd s (t - s) hs (sub_nonneg.mpr hst)
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, norm_sub_rev, hop,
        comp_apply, ← map_sub]
      simpa only [one_mul] using (S s).le_of_opNorm_le (hbound s hs) (S (t - s) v - v)
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hparam : Tendsto (fun s : ℝ => |s - t|) (𝓝[Ici 0] t) (𝓝[Ici 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := ((continuous_id.sub continuous_const).abs.continuousAt :
        ContinuousAt (fun s : ℝ => |s - t|) t).tendsto.mono_left
          (show 𝓝[Ici 0] t ≤ 𝓝 t from inf_le_left)
      simpa only [Pi.sub_apply, id_eq, sub_self, abs_zero] using h
    · exact Eventually.of_forall fun s => abs_nonneg (s - t)
  have hlim := ((hzero v).comp hparam).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[Ici 0] t) (𝓝 v))
  have hnorm : Tendsto (fun s : ℝ => ‖S |s - t| v - v‖) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using hlim.norm
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.mem_of_superset self_mem_nhdsWithin fun s hs => hdiff s t hs ht) hnorm
end ContinuousLinearMap
