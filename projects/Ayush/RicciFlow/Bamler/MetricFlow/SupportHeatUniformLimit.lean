/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlowUniformLimit
import RicciFlow.Bamler.MetricFlow.SupportHeatStability
import RicciFlow.Bamler.MetricFlow.SupportSpaceTimeTopology

/-!
# Uniform-limit construction and intrinsic support

Restriction of the actual uniform-limit heat flow is the uniform-limit heat
flow of the restrictions, along the existing space-time inclusion. A bounded
uniform limit on support therefore yields an actual bounded ambient heat flow,
without assuming that the prescribed limit values already obey the heat law.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I} {A : Type*}
    {l : Filter A} [l.NeBot]

/-- Uniform-limit construction commutes with restriction along the actual
intrinsic-support inclusion, as an equality of bundled heat flows. -/
theorem HeatFlow.toIntrinsicSupport_ofUniformLimit (v : A → F.HeatFlow)
    (f : F.SpaceTime → ℝ)
    (h : TendstoUniformly (fun a (x : F.SpaceTime) => (v a).value x.time x.point) f l) :
    (HeatFlow.ofUniformLimit v f h).toIntrinsicSupport =
      HeatFlow.ofUniformLimit (fun a => (v a).toIntrinsicSupport)
        (f ∘ F.supportSpaceTimeInclusion) (by
          simpa only [Function.comp_def, supportSpaceTimeInclusion,
            HeatFlow.toIntrinsicSupport_value] using h.comp F.supportSpaceTimeInclusion) := by
  apply HeatFlow.ext
  intro t
  rfl

/-- A bounded uniform limit of supported heat-flow values is realized by an
actual ambient heat flow with the same bound. The limit is not supplied as a
heat flow; its integrability and reproduction are derived internally. -/
theorem HeatFlow.exists_ambientExtension_of_bounded_uniformLimit
    (v : A → F.supportFlow.HeatFlow) (f : F.supportFlow.SpaceTime → ℝ)
    (h : TendstoUniformly (fun a (x : F.supportFlow.SpaceTime) => (v a).value x.time x.point) f l)
    (C : ℝ≥0) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ w : F.HeatFlow, (∀ (t : I) (x : F.supportFlow.Slice t), w.value t x.val = f ⟨t, x⟩) ∧
      ∀ t x, ‖w.value t x‖ ≤ C := by
  let u := HeatFlow.ofUniformLimit v f h
  exact ⟨u.boundedAmbientExtension C (fun t x => hb ⟨t, x⟩),
    u.boundedAmbientExtension_value_onSupport C (fun t x => hb ⟨t, x⟩),
    u.boundedAmbientExtension_bound C (fun t x => hb ⟨t, x⟩)⟩

/-- Extending a bounded uniform-limit construction gives the actual uniform
limit of the bounded extensions. Bounds of the approximating flows may vary. -/
theorem HeatFlow.tendstoUniformly_extensions_of_uniformLimit
    (v : A → F.supportFlow.HeatFlow) (f : F.supportFlow.SpaceTime → ℝ)
    (h : TendstoUniformly (fun a (x : F.supportFlow.SpaceTime) => (v a).value x.time x.point) f l)
    (C : A → ℝ≥0) (D : ℝ≥0) (hv : ∀ a t x, ‖(v a).value t x‖ ≤ C a)
    (hf : ∀ x, ‖f x‖ ≤ D) :
    TendstoUniformly
      (fun a (x : F.SpaceTime) => ((v a).boundedAmbientExtension (C a) (hv a)).value x.time x.point)
      (fun x : F.SpaceTime => ((HeatFlow.ofUniformLimit v f h).boundedAmbientExtension D
        (fun t y => hf ⟨t, y⟩)).value x.time x.point) l :=
  HeatFlow.tendstoUniformly_boundedAmbientExtension v (HeatFlow.ofUniformLimit v f h)
    l C D hv (fun t y => hf ⟨t, y⟩) h

end Bamler.MetricFlow
