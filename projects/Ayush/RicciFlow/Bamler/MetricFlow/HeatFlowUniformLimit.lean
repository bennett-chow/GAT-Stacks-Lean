/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.MeasureTheory.Integral.UniformConvergence

/-!
# Uniform limits of actual forward heat flows

The limit values of a uniformly convergent family of heat flows form an actual
heat flow. Its rowwise integrability and reproduction follow from uniform
convergence under the probability kernels. No boundedness, global measurability
of the initial values, interval or nonempty-slice assumption is introduced.
The convergence filter is arbitrary and nontrivial; no countable-generation
assumption is needed.
-/

open MeasureTheory Filter Set
open scoped Topology
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I} {A : Type*}
    {l : Filter A} [l.NeBot]

/-- The uniform limit of actual heat flows is an actual heat flow on the same
metric flow, with the prescribed limit values. -/
def HeatFlow.ofUniformLimit (v : A → F.HeatFlow) (f : F.SpaceTime → ℝ)
    (h : TendstoUniformly (fun a (x : F.SpaceTime) => (v a).value x.time x.point) f l) :
    F.HeatFlow where
  value t x := f ⟨t, x⟩
  integrable s t hst x := integrable_of_tendstoUniformly
    (fun a => (v a).integrable s t hst x) (h.comp (fun y => ⟨s, y⟩))
  reproduction s t hst x := by
    have hi := tendsto_integral_of_tendstoUniformly
      (fun a => (v a).integrable s t hst x) (h.comp (fun y => ⟨s, y⟩))
    have he : (fun a => ∫ y, (v a).value s y ∂F.kernel s t hst x) =
        (fun a => (v a).value t x) :=
      funext (fun a => ((v a).reproduction s t hst x).symm)
    rw [he] at hi
    exact tendsto_nhds_unique (h.tendsto_at ⟨t, x⟩) hi

/-- The constructed heat flow realizes the original uniform limit function. -/
theorem HeatFlow.ofUniformLimit_value (v : A → F.HeatFlow) (f : F.SpaceTime → ℝ)
    (h : TendstoUniformly (fun a (x : F.SpaceTime) => (v a).value x.time x.point) f l)
    (t : I) (x : F.Slice t) : (HeatFlow.ofUniformLimit v f h).value t x = f ⟨t, x⟩ := rfl

/-- Every uniform limit of heat-flow values is realized by a unique actual heat
flow, with integrability and reproduction supplied internally. -/
theorem HeatFlow.existsUnique_of_uniformLimit (v : A → F.HeatFlow) (f : F.SpaceTime → ℝ)
    (h : TendstoUniformly (fun a (x : F.SpaceTime) => (v a).value x.time x.point) f l) :
    ∃! w : F.HeatFlow, ∀ t x, w.value t x = f ⟨t, x⟩ := by
  refine ⟨HeatFlow.ofUniformLimit v f h, (fun _ _ => rfl), ?_⟩
  intro w hw
  apply HeatFlow.ext
  intro t
  exact funext (hw t)

end Bamler.MetricFlow
