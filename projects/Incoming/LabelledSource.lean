/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the proper completions on a labelled curve.
-/
import CurveHeat

/-! # The prescribed source labels on the proper curve slices

Composing the source homeomorphism with the given labelling keeps the
completion, the target marking and the isometry representing the slice.
-/

noncomputable section

open Set UniformSpace Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MMPCheck.Projective

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V Y N : Type} [TopologicalSpace V] [TopologicalSpace Y] [TopologicalSpace N]
    [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V] [T2Space V] [ConnectedSpace V]
    (a : V ≃ₜ Y) (p : V → Y) (ha : ∀ v, a v = p v) (q : Y → N)

local notation "II" => 𝓘(ℝ, F)

include ha

/-- Proper completions map to the original point space, with the given
values at every source point. -/
theorem labelled_source {g : ℝ → SmoothRiemannianMetric II V} {T : ℝ}
    (hs : nativeDiscPointSource g T id (q ∘ p)) :
    nativeDiscPointSource g T p q := by
  obtain rfl : ⇑a = p := funext ha
  intro s h
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
  obtain ⟨b, hb, hu, hc, hm⟩ := hs s h
  refine ⟨b.trans a, fun x => congrArg a (hb x), ?_, hc, hm⟩
  intro u hcont he
  have e : a.symm ∘ u = b := hu _ (a.symm.continuous.comp hcont)
    (fun x => by rw [Function.comp_apply, he, a.symm_apply_apply]; rfl)
  funext x
  change u x = a (b x)
  rw [← e, Function.comp_apply, a.apply_symm_apply]

/-- The existing slice realizes the same graph with the original
algebraic marking after identifying the source by p. -/
theorem labelled_represents {X : Type} [MetricSpace X] (g : SmoothRiemannianMetric II V)
    (e : X ≃ₜ N) {B : Slice.{0} X} (h : Represents g id (q ∘ p) e B) :
    Represents g p q e B := by
  obtain rfl : ⇑a = p := funext ha
  obtain ⟨i, b, hb, he⟩ := h
  exact ⟨i, b.trans a, fun x => congrArg a (hb x), he⟩

end MMPCheck.Projective
end
