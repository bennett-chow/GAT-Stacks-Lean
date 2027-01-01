/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GeneralStrongStratificationCover

/-! # Strong-stratum covers with reserved past-time margin -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- A uniform cover coefficient from the original Nash anchor and physical extents. -/
def bufferedStrongStratificationCoverConstant
    (n : ℕ) (Y τ₀ : ℝ) (A Tm Tp : ℝ≥0) (ε : ℝ) : ℝ :=
  generalStrongStratificationCoverConstant n Y τ₀ A Tm Tp (ε / 2) +
    transportCoveringConstant n A Tm Tp (ε / 2) / (ε / 16) ^ (n + 2)

/-- The buffered cover coefficient is positive for positive tolerance. -/
theorem bufferedStrongStratificationCoverConstant_pos
    (n : ℕ) (Y τ₀ : ℝ) (A Tm Tp : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < bufferedStrongStratificationCoverConstant n Y τ₀ A Tm Tp ε := by
  have hC : 0 < transportCoveringConstant n A Tm Tp (ε / 2) :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by positivity)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  exact add_pos (generalStrongStratificationCoverConstant_pos _ _ _ _ _ _ (by positivity))
    (div_pos hC (pow_pos (by positivity) _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Cover the same strong stratum in a general neighborhood at one eighth of
its lower cutoff, with centers in the subset and a quarter-squared past margin. -/
theorem exists_finset_buffered_strong_stratum_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y τ₀ ε : ℝ} (k : ℕ) (o : M × ℝ) (A Tm Tp σ : ℝ≥0)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε) (hτ₀ : 0 < τ₀)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K ε k σ (ENNReal.ofReal ε) ∩
      kernelParabolicNeighborhood hK o A Tm Tp)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - τ₀) o.2 o.1)
    (hanchor : a ≤ o.2 - τ₀) (hpast : a ≤ o.2 - (Tm : ℝ) - ε ^ 2 / 4) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ bufferedStrongStratificationCoverConstant
        (Module.finrank ℝ E) Y τ₀ A Tm Tp ε * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8) := by
  classical
  have hε0 : 0 < ε := hε.1
  have hσ0 : 0 < (σ : ℝ) := hσ.1
  let n := Module.finrank ℝ E
  let Cs := generalStrongStratificationCoverConstant n Y τ₀ A Tm Tp (ε / 2)
  let Cr := transportCoveringConstant n A Tm Tp (ε / 2)
  let B := Cr / (ε / 16) ^ (n + 2)
  have hCs : 0 < Cs := generalStrongStratificationCoverConstant_pos _ _ _ _ _ _ (by positivity)
  have hCr : 0 < Cr := zero_lt_one.trans
    (one_lt_transportCoveringConstant _ _ _ _ (by positivity)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  have hB : 0 < B := div_pos hCr (pow_pos (by positivity) _)
  have hpow : 1 ≤ (σ : ℝ) ^ (-(k : ℝ) - ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ.1 (hσ.2.trans hε.2).le
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
  have hpast' : a ≤ o.2 - (Tm : ℝ) - (ε / 2) ^ 2 := by nlinarith only [hpast]
  change ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
    (u.card : ℝ) ≤ (Cs + B) * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
    Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8)
  by_cases hsmall : (σ : ℝ) < ε / 2
  · have hhalf : ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hε.2]⟩
    have hhalfε : ε / 2 ≤ ε := by linarith only [hε.1]
    have hlocal : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K (ε / 2) k σ
        (ENNReal.ofReal (ε / 2)) ∩ kernelParabolicNeighborhood hK o A Tm Tp := by
      intro z hz
      refine ⟨⟨(hQ hz).1.1, ?_⟩, (hQ hz).2⟩
      intro r hr₁ hr₂
      have hrε := hr₂.trans_le (ENNReal.ofReal_le_ofReal hhalfε)
      refine ⟨?_, ?_⟩
      · rintro ⟨hs, hw⟩
        exact ((hQ hz).1.2 r hr₁ hrε).1
          ⟨hs.mono hhalfε hε.2, hw.mono hhalf.1 hhalfε⟩
      · rintro ⟨hs, hstatic, hw⟩
        exact ((hQ hz).1.2 r hr₁ hrε).2
          ⟨hs.mono hhalfε hε.2, hstatic.mono hhalfε hε.2, hw.mono hhalf.1 hhalfε⟩
    obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_general_strong_stratum_cover
      k o A Tm Tp σ hhalf ⟨hσ.1, hsmall⟩ hτ₀ hS hK hg hflow hcarrier Q hlocal
      hN hanchor hpast'
    refine ⟨u, huQ, ?_, hcover⟩
    calc
      (u.card : ℝ) ≤ Cs * (σ : ℝ) ^ (-(k : ℝ) - ε / 2) := hcard
      _ ≤ Cs * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hσ.1 (hσ.2.trans hε.2).le
            (by linarith only [hε.1])) hCs.le
      _ ≤ (Cs + B) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (zero_le_one.trans hpow)
  · have hlarge : ε / 2 ≤ σ := le_of_not_gt hsmall
    obtain ⟨u, huQ, hcard, hcover⟩ :=
      exists_finset_kernelParabolicNeighborhood_subset_cover o A Tm Tp (σ / 8) (ε / 2)
        (by positivity) ⟨by change 0 < (σ : ℝ) / 8; positivity,
          by change (σ : ℝ) / 8 ≤ ε / 2; linarith only [hσ.2, hε.1]⟩
        hS hK hg hflow hcarrier hpast' Q (fun _ hz => (hQ hz).2)
    refine ⟨u, huQ, ?_, hcover⟩
    calc
      (u.card : ℝ) ≤ Cr / ((σ : ℝ) / 8) ^ (n + 2) := hcard
      _ ≤ B := div_le_div_of_nonneg_left hCr.le (pow_pos (by positivity) _)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hlarge]) _)
      _ ≤ Cs + B := le_add_of_nonneg_left hCs.le
      _ ≤ (Cs + B) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        le_mul_of_one_le_right (add_nonneg hCs.le hB.le) hpow

end RicciFlow.Bamler.Structure
