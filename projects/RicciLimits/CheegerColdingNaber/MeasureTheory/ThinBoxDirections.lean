/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2Product
import CheegerColdingNaber.MeasureTheory.ThinBox

/-!
# Averaged direction errors in measured Euclidean product boxes

These estimates combine the actual `L²` product distance with longitudinal strip
bounds. The transverse measure can be singular or collapsed. No compatibility
between its measurable structure and metric is needed for these lower-integral
inequalities. Positivity and finiteness of the transverse set measure are explicit.
-/

open Set MeasureTheory WithLp
open scoped ENNReal
namespace MeasureTheory
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν]

/-- Averaged square-root longitudinal direction defect, with any positive strip width.
The transverse diameter bound is measured from the fixed first endpoint. -/
theorem thin_box_direction_defect_average_le (S : Set Y) (hS : MeasurableSet S)
    (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤) (a L δ D : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (x : WithLp 2 (ℝ × Y)) (hD : ∀ y ∈ S, dist x.snd y ≤ D) :
    (∫⁻ z in Ioo (a - L) (a + L) ×ˢ S,
      ENNReal.ofReal (Real.sqrt (1 - dist x.fst z.1 / dist x (toLp 2 z)))
        ∂volume.prod ν) / (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) ≤
      ENNReal.ofReal (δ / L) + ENNReal.ofReal (D / δ) := by
  simpa only [one_mul] using thin_box_average_le ν S hS hS0 hSfin a x.fst L δ hL hδ.le
    (fun z => ENNReal.ofReal (Real.sqrt (1 - dist x.fst z.1 / dist x (toLp 2 z))))
    1 (ENNReal.ofReal (D / δ)) (fun z _ => by
      apply (ENNReal.ofReal_le_one).mpr
      apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mpr
      have hnonneg : 0 ≤ dist x.fst z.1 / dist x (toLp 2 z) :=
        div_nonneg dist_nonneg dist_nonneg
      nlinarith) (fun z hz hsep => by
      have hsep' : δ < dist x.fst z.1 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hsep
      have hproj := WithLp.dist_fst_le x (toLp 2 z)
      change dist x.fst z.1 ≤ dist x (toLp 2 z) at hproj
      have hdist : 0 < dist x (toLp 2 z) := lt_of_lt_of_le (hδ.trans hsep') hproj
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ dist x.snd z.2 / dist x (toLp 2 z) :=
          WithLp.prod_sqrt_fst_defect_le x (toLp 2 z) hdist
        _ ≤ dist x.snd z.2 / δ :=
          div_le_div_of_nonneg_left dist_nonneg hδ (hsep'.le.trans hproj)
        _ ≤ D / δ := div_le_div_of_nonneg_right (hD z.2 hz.2) hδ.le)
/-- Averaged transverse distance quotient, with any positive strip width. The same
bound controls Lipschitz transverse-coordinate quotients after multiplication by
their Lipschitz constant. -/
theorem thin_box_transverse_quotient_average_le (S : Set Y) (hS : MeasurableSet S)
    (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤) (a L δ D : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (x : WithLp 2 (ℝ × Y)) (hD : ∀ y ∈ S, dist x.snd y ≤ D) :
    (∫⁻ z in Ioo (a - L) (a + L) ×ˢ S,
      ENNReal.ofReal (dist x.snd z.2 / dist x (toLp 2 z))
        ∂volume.prod ν) / (volume.prod ν) (Ioo (a - L) (a + L) ×ˢ S) ≤
      ENNReal.ofReal (δ / L) + ENNReal.ofReal (D / δ) := by
  simpa only [one_mul] using thin_box_average_le ν S hS hS0 hSfin a x.fst L δ hL hδ.le
    (fun z => ENNReal.ofReal (dist x.snd z.2 / dist x (toLp 2 z)))
    1 (ENNReal.ofReal (D / δ)) (fun z _ => by
      apply (ENNReal.ofReal_le_one).mpr
      exact div_le_one_of_le₀ (WithLp.dist_snd_le x (toLp 2 z)) dist_nonneg) (fun z hz hsep => by
      have hsep' : δ < dist x.fst z.1 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hsep
      have hproj := WithLp.dist_fst_le x (toLp 2 z)
      change dist x.fst z.1 ≤ dist x (toLp 2 z) at hproj
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ dist x.snd z.2 / δ :=
          div_le_div_of_nonneg_left dist_nonneg hδ (hsep'.le.trans hproj)
        _ ≤ D / δ := div_le_div_of_nonneg_right (hD z.2 hz.2) hδ.le)
end MeasureTheory
