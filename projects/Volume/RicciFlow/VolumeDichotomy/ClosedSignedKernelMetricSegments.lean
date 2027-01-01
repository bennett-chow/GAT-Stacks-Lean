/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSignedMetricSegment
import RicciFlow.VolumeDichotomy.ClosedRegularKernelTranslationsAtInteriorPoints

/-! # Simultaneous isometric intervals for the two-point kernel

The same signed parameter gives metric segments in both prescribed slices.
Their heights translate at unit speed and their actual two-point kernel is
constant, including at the starting pair.
-/

noncomputable section
open Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Realize a local simultaneous kernel translation by isometries from the
same open interval into the two metric-flow slices with their actual distances. -/
theorem closedRegularChart_kernel_preserving_metric_segments
    (A B : F.RegularChart) (s : A.times) (d : B.times)
    (f : A.Carrier → ℝ) (g : B.Carrier → ℝ)
    (hf : ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 B.dim) 𝓘(ℝ) ∞ g)
    (earlier : ∀ z : (⊤ : Opens A.Carrier),
      normGradSqFun ((A.metric s).restrictOpen ⊤) (f ∘ Subtype.val) z = 1 ∧
      hessTensorAt ((A.metric s).restrictOpen ⊤) (f ∘ Subtype.val) z = 0)
    (later : ∀ z : (⊤ : Opens B.Carrier),
      normGradSqFun ((B.metric d).restrictOpen ⊤) (g ∘ Subtype.val) z = 1 ∧
      hessTensorAt ((B.metric d).restrictOpen ⊤) (g ∘ Subtype.val) z = 0)
    (x : A.Carrier) (y : B.Carrier) (pair : RegularChartLocalKernelTranslations A B s d f g x y) :
    ∃ l r : ℝ, ∃ zero : 0 ∈ Ioo l r, ∃ P : Ioo l r → A.Carrier, ∃ Q : Ioo l r → B.Carrier,
      P ⟨0, zero⟩ = x ∧ Q ⟨0, zero⟩ = y ∧ Isometry (fun t => A.slice s (P t)) ∧
      Isometry (fun t => B.slice d (Q t)) ∧ ∀ t, f (P t) = f x + t.val ∧ g (Q t) = g y + t.val ∧
        F.regularPartHeatKernel (B.toSpaceTime (Q t, d)) (A.toSpaceTime (P t, s)) =
          F.regularPartHeatKernel (B.toSpaceTime (y, d)) (A.toSpaceTime (x, s)) := by
  obtain ⟨U, V, η, γ, a, b, h0, hx, hy, hη, hγ, law⟩ := pair
  obtain ⟨l, r, h₁, sub₁, iso₁⟩ := closedRegularChart_signed_translation_isometric_interval
    A s U (f ∘ Subtype.val) (hf.comp contMDiff_subtype_val)
    (fun z => (closedLine_rigidity_on_chart_open _ _ hf earlier U z).1) h0 hη
    (fun q hq => (law q hq).1)
  obtain ⟨l', r', h₂, _, iso₂⟩ := closedRegularChart_signed_translation_isometric_interval
    B d V (g ∘ Subtype.val) (hg.comp contMDiff_subtype_val)
    (fun z => (closedLine_rigidity_on_chart_open _ _ hg later V z).1) h0 hγ
    (fun q hq => (law q hq).2.1)
  let J := Ioo (max l l') (min r r')
  have left (t : J) : t.val ∈ Ioo l r :=
    ⟨(le_max_left _ _).trans_lt t.property.1, t.property.2.trans_le (min_le_left _ _)⟩
  have right (t : J) : t.val ∈ Ioo l' r' :=
    ⟨(le_max_right _ _).trans_lt t.property.1, t.property.2.trans_le (min_le_right _ _)⟩
  refine ⟨_, _, ⟨max_lt h₁.1 h₂.1, lt_min h₁.2 h₂.2⟩, fun t : J => (η t.val).val,
    fun t : J => (γ t.val).val, hx, hy, ?_, ?_, fun t => law t.val (sub₁ (left t))⟩
  · exact fun i j => iso₁ (⟨i.val, left i⟩ : Ioo l r) ⟨j.val, left j⟩
  · exact fun i j => iso₂ (⟨i.val, right i⟩ : Ioo l' r') ⟨j.val, right j⟩

end RicciFlow.VolumeDichotomy
