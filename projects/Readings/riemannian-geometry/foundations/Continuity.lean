import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Continuous maps and homeomorphisms

Foundations of Riemannian Geometry.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e, Lean 4.35.0-rc3.
Read the two directions of the metric proof alongside the two choices of a ball.
-/

open Set

namespace ContinuityLesson

variable {X Y : Type*}

section
variable [TopologicalSpace X] [TopologicalSpace Y]

#check Set.preimage
#check Continuous
#check IsOpen.preimage

theorem continuous_iff_open_preimages (f : X → Y) :
    Continuous f ↔ ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V) :=
  continuous_def

#check Homeomorph
#check Homeomorph.isOpen_preimage

theorem inverse_continuous_iff_open (e : X ≃ Y) :
    Continuous e.symm ↔ IsOpenMap e :=
  e.continuous_symm_iff

end

section
variable [MetricSpace X] [MetricSpace Y]

#check Metric.continuousAt_iff
#check Metric.continuous_iff

-- We give the two-ball argument directly, using the open-set criterion twice.
theorem continuous_iff_epsilon_delta (f : X → Y) :
    Continuous f ↔ ∀ a : X, ∀ ε > 0, ∃ δ > 0, ∀ x : X,
      dist x a < δ → dist (f x) (f a) < ε := by
  constructor
  · intro hf a ε hε
    have hV : IsOpen (f ⁻¹' Metric.ball (f a) ε) :=
      Metric.isOpen_ball.preimage hf
    have ha : a ∈ f ⁻¹' Metric.ball (f a) ε :=
      Metric.mem_ball_self hε
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hV a ha
    exact ⟨δ, hδ, fun x hx => hsub hx⟩
  · intro h
    apply continuous_def.mpr
    intro V hV
    apply Metric.isOpen_iff.mpr
    intro a ha
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV (f a) ha
    obtain ⟨δ, hδ, hdist⟩ := h a ε hε
    exact ⟨δ, hδ, fun x hx => hsub (hdist x hx)⟩

end

-- The usual topology on the positive half-line is the subtype topology.
theorem log_homeomorphism :
    ∃ h : Ioi (0 : ℝ) ≃ₜ ℝ,
      (∀ x, h x = Real.log x) ∧
      (∀ t, (h.symm t : ℝ) = Real.exp t) := by
  refine ⟨Real.expOrderIso.toHomeomorph.symm, ?_, ?_⟩
  · intro x
    exact (Real.log_of_pos x.property).symm
  · exact Real.coe_expOrderIso_apply

end ContinuityLesson
