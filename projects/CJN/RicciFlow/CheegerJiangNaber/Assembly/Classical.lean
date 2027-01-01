/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Headlines
import RicciFlow.CheegerJiangNaber.Recenter
import RicciFlow.CheegerJiangNaber.TangentGeometry
import RicciFlow.MeasureTheory.Rectifiable.IntrinsicSubsets

/-! Full globalization of the classical-stratum conclusion from the quantitative
stratification theorem at all positive parameters. Recentered volume lower bounds
are derived from the original smooth sequence. Countable spatial and tolerance
covers preserve the almost-everywhere assertion about every tangent.

This is a conditional reduction: the quantitative stratification theorem remains
open. Intrinsic rectifiability is exactly the paper's Definition 1.8 and does not
require an unprinted ambient-measurability theorem for the classical stratum.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
universe u

namespace CheegerJiangNaber

/-- Theorem 1.9 for all positive volume/tolerance parameters implies Theorem
1.12, including global coverage and the assertion about every proper tangent.
The proof does not assume the false global equality with unit-ball strata. -/
theorem classicalStratification_of_quantitativeStratification {n : ℕ} {v : ℝ}
    (hn : 0 < n) (hv : 0 < v)
    (hquant : ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε → QuantitativeStratification.{u} n w ε) :
    ClassicalStratification.{u} n v := by
  intro k hk X mX pX sX bX p hX
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense X
  let : Countable D := hD.to_subtype
  let c : D × ℕ → Set X := fun i => localQuantitativeStratum k (1 / ((i.2 : ℝ) + 1)) 0 1 i.1
  have hprops (i : D × ℕ) : CountablyRectifiable k (c i) ∧
      (∀ᵐ x ∂(μH[(k : ℝ)]).restrict (c i), AllTangentConesKSymmetric k x) := by
    have hw := recenteredVolumeLowerBound_pos hn hv
      (by positivity : 0 ≤ dist (i.1 : X) p + 2)
    obtain ⟨C, _, hC⟩ := hquant _ hw (1 / ((i.2 : ℝ) + 1)) (by positivity)
    exact (hC k hk X mX pX sX bX i.1 (hX.recenter hn i.1)).2.2
  have hcover : singularStratum k X ⊆ ⋃ i, c i := by
    intro x hx
    obtain ⟨q, hq, hdist⟩ := hDense.exists_dist_lt x (by norm_num : (0 : ℝ) < 1)
    have hball : x ∈ ball q 1 := by simpa only [mem_ball, dist_comm] using hdist
    have hmem := (hX.recenter hn q).mem_iUnion_localQuantitativeStratum hn hx hball
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨(⟨q, hq⟩, j), hj⟩
  refine ⟨intrinsic_rectifiable_of_countable_cover (fun i => (hprops i).1) hcover, ?_⟩
  apply ae_restrict_of_ae_restrict_of_subset hcover
  exact (ae_restrict_iUnion_iff c (AllTangentConesKSymmetric k)).mpr fun i => (hprops i).2

end CheegerJiangNaber
