/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashLocalRow
import RicciFlow.Analysis.Heat.Evolving.CompactFixedPolePairing
import RicciFlow.Analysis.Heat.BlowUpChart

/-! # First-order weak heat expansion at a regular chart endpoint

For a compact test with a spatial Laplacian bound C, the genuine local heat
expectation at time s differs from its terminal value by at most C(T−s).
The bound permits the choice of a different spatial test for each s.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology Manifold ContDiff
namespace BryantBlueprint
variable {E W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace W] {I : ModelWithCorners ℝ E W} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace W M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- First-order expectation bound for a compactly supported smooth spatial
test under the actual local adjoint row. -/
theorem LocalAdjointRow.abs_integral_mul_sub_le
    {g : ℝ → SmoothRiemannianMetric I M} {a T : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a T) {p : M} {v : ℝ → M → ℝ}
    (hv : LocalAdjointRow g a T p v) {s : ℝ} (hs : s ∈ Ioo a T) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ r ∈ Ico s T, ∀ y, |sliceLaplacian g r φ y| ≤ C) :
    |(∫ y, v s y * φ y ∂riemannianVolumeMeasure I M (g s)) - φ p| ≤ C * (T - s) := by
  let μ (r : ℝ) := riemannianVolumeMeasure I M (g r)
  let f (r : ℝ) := ∫ y, v r y * φ y ∂μ r
  let D (r : ℝ) := ∫ y, v r y * fixedPoleResidual g (fun _ => φ) a T y r ∂μ r
  have hder (r) (hr : r ∈ Ico s T) : HasDerivAt f (D r) r := by
    apply compact_fixedPole_pairing_hasDerivAt p hg hv.smooth
      (fun t ht y => (hv.adjoint t ht y).hasDerivWithinAt)
      ((hφ.comp contMDiff_snd).contMDiffOn) le_rfl le_rfl ⟨hs.1.trans_le hr.1,hr.2⟩ hc
    exact fun _ _ _ hy => image_eq_zero_of_notMem_tsupport hy
  have hbd (r) (hr : r ∈ Ico s T) : ‖D r‖ ≤ C := by
    obtain ⟨hi,hn,hm⟩ := hv.mass r ⟨hs.1.le.trans hr.1,hr.2⟩
    have hh := norm_integral_le_of_norm_le (f := fun y =>
      v r y * fixedPoleResidual g (fun _ => φ) a T y r) (hi.mul_const C)
      (Eventually.of_forall fun y => by
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn y)]
        change _ * |derivWithin (fun _ => φ y) (Icc a T) r - sliceLaplacian g r φ y| ≤ _
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hs.1.trans_le hr.1) hr.2),
          deriv_const',zero_sub,abs_neg]
        exact mul_le_mul_of_nonneg_left (hL r hr y) (hn y))
    rw [integral_mul_const] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right hm hC).trans_eq (one_mul _))
  let L := 𝓝[<] T
  have hlim : Tendsto f L (𝓝 (φ p)) := by
    have hh := hv.terminal φ hφ hc
    rw [nhdsWithin_Ico_eq_nhdsLT (hs.1.trans hs.2)] at hh
    exact hh
  have hlim' : Tendsto (fun r : ℝ => C * (r-s)) L (𝓝 (C * (T-s))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto T).mono_left
      nhdsWithin_le_nhds
  rw [abs_sub_comm]
  apply le_of_tendsto_of_tendsto ((hlim.sub_const (f s)).abs) hlim'
  filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
  have h := (convex_Ico s T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hder t ht).hasDerivWithinAt) hbd ⟨le_rfl,hs.2⟩ (Ioo_subset_Ico_self hr)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.1.le)] using h

end BryantBlueprint
