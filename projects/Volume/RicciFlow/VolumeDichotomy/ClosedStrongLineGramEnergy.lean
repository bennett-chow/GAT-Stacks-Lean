/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAdmissibleDefect

/-! # Vanishing gradient Gram error for the same closed splitting maps

The strong coordinates and the true conjugate kernel are fixed on each
row before the test band is chosen. The original row tolerance continues
to bound the integral on every smaller band.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Bamler.Structure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [CompactSpace N]

/-- The weighted orthonormality error tends to zero on any fixed interior
band, for each pair of the prescribed coordinates and their original rows. -/
theorem strongSplitting_gramError_tendsto_on_fixed_band
    (g : ℕ → ℝ → SmoothRiemannianMetric I N) (K : ℕ → KernelFunction N)
    (p : ℕ → N) {T r : ℝ} {δ : ℕ → ℝ} (hpos : ∀ᶠ i in atTop, 0 < δ i)
    (hδ : Tendsto δ atTop (𝓝 0)) {k : ℕ} (y : ℕ → Fin k → ℝ → N → ℝ)
    (hs : ∀ᶠ i in atTop, IsStrongSplittingMap (g i) (K i) T (δ i) r (p i) (y i))
    {ε : ℝ} (hε : 0 < ε) (a b : Fin k) :
    Tendsto (fun i => splittingGramError (g i) (K i) T ε r (p i) (y i) a b) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds (by simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hδ)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hs, hpos, hδ.eventually (Iio_mem_nhds hε)] with i hi hp hd
  have sub : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T (δ i) r) (splittingEnd T (δ i) r) :=
    Icc_subset_Icc
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hp hd.le) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hd.le (sq_nonneg r)) T)
  exact (mul_le_mul_right (lintegral_mono_set sub) _).trans (hi.gram a b)

end RicciFlow.VolumeDichotomy
