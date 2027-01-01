/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularBoundaryOuterStrip
import RicciFlow.Analysis.Integration.Measure.LinearHalfSpaceTube
import Mathlib.Topology.Algebra.Order.Field

/-! # Local one-sided tube bounds in a common boundary chart -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open scoped ENNReal NNReal Topology
namespace RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Integration.Measure

/-- A compact frontier piece in an actual common boundary chart has an
exterior tube bound with explicit distortion. The same chart supplies the side
identity, the frontier identity, and both metric comparisons. -/
theorem eventually_outer_tube_volume_div_le_of_chart {n : ℕ}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))))
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (hL : L ≠ 0)
    {V S A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hV : IsOpen V) (hVe : V ⊆ e.source) (hA : IsCompact A)
    (hAS : A ⊆ frontier S) (hAV : A ⊆ V)
    {K : ℝ≥0} (hK : 0 < K)
    (hLip : LipschitzOnWith K e V) (hLipi : LipschitzOnWith K e.symm (e '' V))
    (hside : ∀ y ∈ V, y ∈ S ↔ L (e y) < 0)
    (hfront : ∀ z ∈ frontier S ∩ V, L (e z) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      volume (Metric.thickening ε A \ S) / ENNReal.ofReal ε ≤
        (K : ℝ≥0∞) ^ (2 * n + 2) * Measure.euclideanHausdorffMeasure n A +
          (K : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal η := by
  have hEA : IsCompact (e '' A) := hA.image_of_continuousOn
    (e.continuousOn.mono (hAV.trans hVe))
  have hplane : ∀ x ∈ e '' A, L x = 0 := by
    rintro x ⟨y, hy, rfl⟩
    exact hfront y ⟨hAS hy, hAV hy⟩
  have hbase := eventually_linear_positive_tube_volume_div_le L hL hEA hplane hη
  have hscaled := eventually_nhdsGT_zero_mul_left (show 0 < (K : ℝ) from hK) hbase
  obtain ⟨r, hr, hrV⟩ := hA.exists_thickening_subset_open hV hAV
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < r :=
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hscaled, hsmall, self_mem_nhdsWithin] with ε hs he hε
  have hεpos : 0 < ε := hε
  have hεV : Metric.thickening ε A ⊆ V :=
    (Metric.thickening_mono he.le A).trans hrV
  have himage : e '' (Metric.thickening ε A \ S) ⊆
      {x | 0 ≤ L x} ∩ Metric.thickening ((K : ℝ) * ε) (e '' A) := by
    rintro x ⟨y, hy, rfl⟩
    have hyV := hεV hy.1
    refine ⟨not_lt.mp (fun h => hy.2 ((hside y hyV).mpr h)), ?_⟩
    obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.mp hy.1
    exact Metric.mem_thickening_iff.mpr ⟨e z, ⟨z, hz, rfl⟩,
      (hLip.dist_le_mul y hyV z (hAV hz)).trans_lt (mul_lt_mul_of_pos_left hd hK)⟩
  have hv := euclidean_volume_le_image_of_inverse_lipschitzOn e (A := Metric.thickening ε A \ S)
    (sdiff_subset.trans (hεV.trans hVe))
    (hLipi.mono (image_mono (sdiff_subset.trans hεV)))
  have hs' := (ENNReal.div_le_iff
    (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (show 0 < (K : ℝ) from hK) hεpos))
    ENNReal.ofReal_ne_top).mp hs
  have ha := euclideanHausdorffMeasure_image_le_of_lipschitzOn (hLip.mono hAV) n
  have hfull : volume (Metric.thickening ε A \ S) ≤
      ((K : ℝ≥0∞) ^ (2 * n + 2) * Measure.euclideanHausdorffMeasure n A +
        (K : ℝ≥0∞) ^ (n + 2) * ENNReal.ofReal η) * ENNReal.ofReal ε := by
    calc
      _ ≤ (K : ℝ≥0∞) ^ (n + 1) *
          volume ({x | 0 ≤ L x} ∩ Metric.thickening ((K : ℝ) * ε) (e '' A)) :=
        hv.trans (by gcongr)
      _ ≤ (K : ℝ≥0∞) ^ (n + 1) *
          ((Measure.euclideanHausdorffMeasure n (e '' A) + ENNReal.ofReal η) *
            ENNReal.ofReal ((K : ℝ) * ε)) := by gcongr
      _ ≤ (K : ℝ≥0∞) ^ (n + 1) *
          (((K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n A + ENNReal.ofReal η) *
            ENNReal.ofReal ((K : ℝ) * ε)) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
        rw [show 2 * n + 2 = (n + 1) + n + 1 by omega,
          show n + 2 = (n + 1) + 1 by omega]
        simp only [pow_add, pow_one]
        ring
  exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hεpos)
    ENNReal.ofReal_ne_top).mpr hfull

end RicciFlow.Geometry.Manifold
