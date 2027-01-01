/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted change of variables on the regular target.
-/
import LabelTransport
import RegularOpenFull

/-! # Pushing the top power to the regular target

A holomorphic map preserving a positive metric has injective differential.
In equal dimensions it is a local diffeomorphism. It suffices to know
that its image contains almost every point of the regular target.
-/

noncomputable section

open Set Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {E S V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace E S] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ S]
    [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space S] [T2Space V] [SigmaCompactSpace S]
    [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace S := borel S
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : BorelSpace V := ⟨rfl⟩

/-- Both measures are extended to the target by their actual labels.
The complement of the image only needs to be null on the target side. -/
theorem full_label_volume {N : Type*} [MeasurableSpace N]
    (g : SmoothRiemannianMetric II S) (h : SmoothRiemannianMetric II V)
    (a : S → N) (b : V → N) (hb : Measurable b)
    (j : S → V) (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j)
    (inj : Function.Injective j) (eq : ∀ x, b (j x) = a x)
    (iso : nativeDiscPointIsometry g h j)
    (full : ∀ᵐ y ∂riemannianVolumeMeasure II V h, y ∈ range j) :
    let F := ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ)
    (F • riemannianVolumeMeasure II S g).map a =
      (F • riemannianVolumeMeasure II V h).map b := by
  intro F
  have hr := SchwarzPotential.contMDiff_real_of_complex hj
  have hl : IsLocalDiffeomorph II II ∞ j := by
    refine isLocalDiffeomorph_of_injective_mfderiv j hr ?_ rfl
    intro x v w hvw
    by_contra hne
    have hpos := g.pos x (v - w) (sub_ne_zero.mpr hne)
    rw [iso, map_sub, hvw, sub_self, _root_.map_zero] at hpos
    exact lt_irrefl _ hpos
  have he : b ∘ j = a := funext eq
  rw [← he, Measure.map_smul F (hb.comp hj.continuous.measurable).aemeasurable,
    Measure.map_smul F hb.aemeasurable, ← Measure.map_map hb hj.continuous.measurable,
    Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry g h j hl inj iso,
    Measure.restrict_eq_self_of_ae_mem full]

end MMPCheck
end
