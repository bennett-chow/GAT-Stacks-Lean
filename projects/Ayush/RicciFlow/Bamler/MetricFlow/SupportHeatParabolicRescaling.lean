/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlowParabolicRescaling
import RicciFlow.Bamler.MetricFlow.SupportHeatInitialUniqueness
import RicciFlow.Bamler.MetricFlow.SupportParabolicRescaling

/-!
# Support forward heat flows under parabolic rescaling

The canonical support isometry intertwines actual forward heat restriction and
the bounded ambient extension. The time order isomorphism preserves least
times, and the slice maps preserve support, so the zero initial convention
commutes with every nonzero parabolic scale and every time shift.
-/

open Set
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Forward heat restriction and parabolic rescaling commute through the
canonical comparison, using the actual original time and point maps. -/
theorem HeatFlow.toIntrinsicSupport_parabolicRescale (v : F.HeatFlow)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) :
    (F.supportFlowParabolicRescaleIsometry c t₀).comapHeatFlow
      (v.parabolicRescale c t₀).toIntrinsicSupport =
        v.toIntrinsicSupport.parabolicRescale c t₀ := by
  apply HeatFlow.ext
  intro t
  funext x
  rfl

/-- The bounded ambient extension commutes with the actual parabolic rescaling,
including the initial-time zero values, with its scalar bound unchanged. -/
theorem HeatFlow.boundedAmbientExtension_parabolicRescale
    (v : F.supportFlow.HeatFlow) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) :
    let φ := F.supportFlowParabolicRescaleIsometry c t₀
    let w := φ.symm.comapHeatFlow (v.parabolicRescale c t₀)
    w.boundedAmbientExtension C
      (fun t x => hb (parabolicPreTime t) (φ.symm.slice t x).val) =
        (v.boundedAmbientExtension C hb).parabolicRescale c t₀ := by
  dsimp only
  let φ := F.supportFlowParabolicRescaleIsometry c t₀
  let w := φ.symm.comapHeatFlow (v.parabolicRescale c t₀)
  let hw : ∀ t x, ‖w.value t x‖ ≤ C :=
    fun t x => hb (parabolicPreTime t) (φ.symm.slice t x).val
  apply (HeatFlow.eq_iff_toIntrinsicSupport_and_initial _ _).mpr
  constructor
  · refine (w.toIntrinsicSupport_boundedAmbientExtension C hw).trans ?_
    apply HeatFlow.ext
    intro t
    funext x
    exact (v.boundedAmbientExtension_value_onSupport C hb
      (parabolicPreTime t) (φ.symm.slice t x).val).symm
  · intro t ht x hx
    have ht' : ∀ s : I, parabolicPreTime t ≤ s := by
      intro s
      have h := parabolicPreTime_le_iff.mpr (ht (parabolicPostTime s))
      simpa only [parabolicPreTime_postTime] using h
    have hx' : x.val ∉ F.sliceSupport (parabolicPreTime t) := by
      intro h
      exact hx ((F.mem_sliceSupport_parabolicRescale_iff c t₀ t x.val).mpr h)
    exact (w.boundedAmbientExtension_initial_value C hw t ht x hx).trans
      (v.boundedAmbientExtension_initial_value C hb (parabolicPreTime t) ht' x.val hx').symm

end Bamler.MetricFlow
