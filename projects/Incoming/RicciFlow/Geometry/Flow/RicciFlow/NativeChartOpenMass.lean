/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntervalRange

/-! # Uniform mass on a compact chart region -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A fixed open chart and a full support measure give a
positive mass lower bound for images of neighborhoods of any
fixed radius on a compact interior region. -/
def nativeChartOpenMassContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] (M : Type*) [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (K V : Set E) (p : E → M),
    IsCompact K → IsOpen V → K ⊆ V →
    (∀ W : Set E, IsOpen W → W ⊆ V → IsOpen (p '' W)) →
    ∀ δ : ℝ, 0 < δ → ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K,
      ∃ W : Set E, W ⊆ V ∩ Metric.ball z δ ∧ MeasurableSet (p '' W) ∧ m ≤ μ.real (p '' W)

/-- Take a finite cover at half the radius, intersect each
member with V and take one positive lower bound for the masses. -/
theorem native_chart_open_mass : nativeChartOpenMassContract := by
  intro E _ M _ _ _ μ _ _ K V p hk ho hs hp δ hd
  let W := fun y : K => V ∩ Metric.ball (y : E) (δ / 2)
  have hw (y : K) : IsOpen (W y) := ho.inter Metric.isOpen_ball
  have hy (y : K) : (y : E) ∈ W y :=
    ⟨hs y.property, Metric.mem_ball_self (half_pos hd)⟩
  have hcov : K ⊆ ⋃ y, W y := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hy ⟨z, hz⟩⟩
  obtain ⟨s, h⟩ := hk.elim_finite_subcover W hw hcov
  have hop (y) := hp (W y) (hw y) inter_subset_left
  have hpos (y) : 0 < μ.real (p '' W y) :=
    ENNReal.toReal_pos ((hop y).measure_pos μ (Set.Nonempty.image p ⟨_, hy y⟩)).ne'
      (measure_ne_top _ _)
  have hev : ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ y ∈ s, m ≤ μ.real (p '' W y) :=
    (eventually_all_finset s).mpr fun y _ =>
      (eventually_le_nhds (hpos y)).filter_mono nhdsWithin_le_nhds
  have hzero : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  obtain ⟨m, hm, hmass⟩ := (hzero.and hev).exists
  refine ⟨m, hm, ?_⟩
  intro z hz
  obtain ⟨y, hys, hyz⟩ := mem_iUnion₂.mp (h hz)
  refine ⟨W y, ?_, (hop y).measurableSet, hmass y hys⟩
  intro x hx
  refine ⟨hx.1, Metric.mem_ball.mpr ?_⟩
  exact lt_of_le_of_lt (dist_triangle x (y : E) z)
    (by linarith [Metric.mem_ball.mp hx.2, Metric.mem_ball.mp hyz.2, dist_comm (y : E) z])

end DifferentialGeometry.PDE.RicciFlow
end
