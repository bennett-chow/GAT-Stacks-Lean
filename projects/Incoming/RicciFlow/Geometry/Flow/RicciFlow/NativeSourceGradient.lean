/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-! # Good initial clocks and the sharp source-time estimate -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- Limit from finite-energy initial slices. The good clock works for all endpoints in space. -/
def nativeSourceClockContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ s t : ℝ, s < t → ∀ (Q : ℝ → M → ℝ) (F : M → ℝ) (B : ℝ),
    (∀ a ∈ Ioo s t, slabAction S a (t - a) Q) →
    (∀ a ∈ Ioo s t, Integrable (Q a) (riemannianVolumeMeasure I M (S.family.metric a)) →
      ∀ x, 2 * (t - a) * Q t x + F x ≤ B) →
    (∀ b ∈ Ioo s t, ∃ a ∈ Ioo s b,
      Integrable (Q a) (riemannianVolumeMeasure I M (S.family.metric a)) ∧
        ∀ x, 2 * (t - a) * Q t x + F x ≤ B) ∧
    ∀ x, 2 * (t - s) * Q t x + F x ≤ B

omit [I.Boundaryless] in
/-- Find the clock on an open lag interval, then take the endpoint by right continuity. -/
theorem native_source_clock {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSourceClockContract S := by
  intro s t hst Q F B hq he
  have good (b : ℝ) (hb : b ∈ Ioo s t) :
      ∃ a ∈ Ioo s b,
        Integrable (Q a) (riemannianVolumeMeasure I M (S.family.metric a)) ∧
          ∀ x, 2 * (t - a) * Q t x + F x ≤ B := by
    obtain ⟨c, hc, hcb⟩ := exists_between hb.1
    have hi := (hq c ⟨hc, hcb.trans hb.2⟩).1
    have hp : volume (Ioo 0 (b - c)) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)).ne'
    have hsub : Ioo 0 (b - c) ⊆ Icc 0 (t - c) :=
      fun r h => ⟨h.1.le, h.2.le.trans (by linarith only [hb.2])⟩
    obtain ⟨r, hr, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
      (ae_mono (Measure.restrict_mono hsub le_rfl) hi)
    have hcr : c + r ∈ Ioo s b :=
      ⟨hc.trans (lt_add_of_pos_right c hr.1), by linarith only [hr.2]⟩
    exact ⟨c + r, hcr, h, he _ ⟨hcr.1, hcr.2.trans hb.2⟩ h⟩
  refine ⟨good, fun x => ?_⟩
  by_contra! h
  have hc : Continuous (fun a : ℝ => 2 * (t - a) * Q t x + F x) := by fun_prop
  have hn : {a : ℝ | B < 2 * (t - a) * Q t x + F x} ∈ 𝓝[>] s :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hc).mem_nhds h)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hst).mp hn
  obtain ⟨b, hb, hbu⟩ := exists_between (lt_min (show s < u from hu) hst)
  obtain ⟨a, ha, _, hh⟩ := good b ⟨hb, (lt_min_iff.mp hbu).2⟩
  exact (hh x).not_gt (hsub ⟨ha.1, ha.2.trans (lt_min_iff.mp hbu).1⟩)

end DifferentialGeometry.PDE.RicciFlow
end
