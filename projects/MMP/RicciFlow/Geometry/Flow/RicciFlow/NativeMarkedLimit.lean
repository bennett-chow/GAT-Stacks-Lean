/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalBalls
import RicciFlow.Topology.MetricSpace.ScalarMarkingSampling

/-! # Transport by the original completion marking -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- Use the prescribed regular trace and scalar sampling for its
extension. Transport each dual test and identify the resulting limit. -/
def nativeMarkedLimitContract : Prop :=
  ∀ {W R Y : Type*} [PseudoMetricSpace W] [MeasurableSpace W]
      [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]
      [MetricSpace Y] [CompleteSpace Y] [CompactSpace (Completion W)]
      (j : W → R) (f : R → Y) (μ : Measure W) [IsFiniteMeasure μ]
      (L : ℝ≥0) (c : ℝ) (Q : ℕ) (T : ℝ) (V : ℝ → Set (Completion W → ℝ)),
    LipschitzWith L (f ∘ j) → DenseRange (f ∘ j) →
    (∀ x : W, ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ Q ≤ μ.real (Metric.ball x r)) →
    (∀ mark : Completion W → Y, LipschitzWith L mark →
      (∀ x : W, mark (x : Completion W) = f (j x)) →
        Metric.ScalarMarking.Sampling j f μ mark L c Q) →
    TendstoUniformly (fun t (w : Completion W × Completion W) => nativeHeatGap (V t) w.1 w.2)
      (fun w => dist w.1 w.2) (𝓝[<] T) →
    ∃ e : Completion W ≃ₜ Y, LipschitzWith L e ∧ (∀ x : W, e (x : Completion W) = f (j x)) ∧
      (∀ mark : Completion W → Y, Continuous mark →
        (∀ x : W, mark (x : Completion W) = f (j x)) → mark = e) ∧
      let U := fun t => (fun g : Completion W → ℝ => g ∘ e.symm) '' V t
      let D := fun y z => dist (e.symm y) (e.symm z)
      (∀ t y z, nativeHeatGap (U t) y z = nativeHeatGap (V t) (e.symm y) (e.symm z)) ∧
      TendstoUniformly (fun t (w : Y × Y) => nativeHeatGap (U t) w.1 w.2)
        (fun w => D w.1 w.2) (𝓝[<] T) ∧
      ∀ δ : Y → Y → ℝ,
        (∀ y z, Tendsto (fun t => nativeHeatGap (U t) y z) (𝓝[<] T) (𝓝 (δ y z))) →
        D = δ

/-- First extend the given map and prove injectivity. The equality of
the sets of test distances holds at each clock before taking a limit. -/
theorem native_marked_limit : nativeMarkedLimitContract := by
  intro W R Y _ _ _ _ _ _ _ _ j f μ _ L c Q T V hl hd hm hs hlim
  obtain ⟨g, hg, ht, hr, hu⟩ := hl.exists_unique_completion_extension_of_compact
  have hi := Metric.ScalarMarking.marking_injective_of_sampling j f μ g L c Q hg ht hm
    (hs g hg ht)
  have ho : Function.Surjective g := range_eq_univ.mp (hr.trans hd.closure_range)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hi, ho⟩) hg.continuous
  refine ⟨e, hg, ht, hu, ?_⟩
  intro U D
  have heq (t y z) : nativeHeatGap (U t) y z =
      nativeHeatGap (V t) (e.symm y) (e.symm z) := by
    unfold nativeHeatGap
    apply congrArg sSup
    apply congrArg (insert (0 : ℝ))
    ext b
    constructor
    · rintro ⟨_, ⟨u, hm', rfl⟩, hd'⟩
      exact ⟨u, hm', hd'⟩
    · rintro ⟨u, hm', hd'⟩
      exact ⟨u ∘ e.symm, ⟨u, hm', rfl⟩, hd'⟩
  have h : TendstoUniformly (fun t (w : Y × Y) => nativeHeatGap (U t) w.1 w.2)
      (fun w => D w.1 w.2) (𝓝[<] T) := by
    simp only [heq]
    exact hlim.comp (fun w : Y × Y => (e.symm w.1, e.symm w.2))
  refine ⟨heq, h, ?_⟩
  intro δ hδ
  funext y z
  exact tendsto_nhds_unique (h.tendsto_at (y, z)) (hδ y z)

end DifferentialGeometry.PDE.RicciFlow
end
