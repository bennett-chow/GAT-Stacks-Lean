/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousGeneralStrongStratificationCover

/-! # Strong-stratum covers with reserved past-time margin -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal Topology

namespace RicciFlow.Bamler.Structure

/-- Jointly continuous large coefficient with a reserved quarter-squared past margin. -/
def continuousBufferedStrongStratificationCoverConstant (n : ℕ) :
    C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ) :=
  ⟨fun p =>
    let ε : ℝ := p.2.2
    continuousGeneralStrongStratificationCoverConstant n
      (p.1, p.2.1, ⟨ε / 2, half_pos (show (0 : ℝ) < ε from p.2.2.property)⟩) +
      transportCoveringConstant n p.2.1.1 p.2.1.2.1 p.2.1.2.2 (ε / 2) /
        (ε / 16) ^ (n + 2), by
    let X := (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)
    let ε : X → ℝ := fun p => p.2.2
    have hε : Continuous ε :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hεpos (p : X) : 0 < ε p := p.2.2.property
    have hhalf : Continuous (fun p : X =>
        (⟨ε p / 2, half_pos (hεpos p)⟩ : Ioi (0 : ℝ))) :=
      (hε.div_const 2).subtype_mk _
    have hCs : Continuous (fun p : X => continuousGeneralStrongStratificationCoverConstant n
        (p.1, p.2.1, ⟨ε p / 2, half_pos (hεpos p)⟩)) :=
      (continuousGeneralStrongStratificationCoverConstant n).continuous.comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hhalf))
    have hA : Continuous (fun p : X => p.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have hTm : Continuous (fun p : X => p.2.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hTp : Continuous (fun p : X => p.2.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hCr : Continuous (fun p : X =>
        transportCoveringConstant n p.2.1.1 p.2.1.2.1 p.2.1.2.2 (ε p / 2)) :=
      (continuousOn_transportCoveringConstant n).comp_continuous
        (f := fun p : X => ((p.2.1.1 : ℝ), (p.2.1.2.1 : ℝ),
          (p.2.1.2.2 : ℝ), ε p / 2))
        ((NNReal.continuous_coe.comp hA).prodMk
          ((NNReal.continuous_coe.comp hTm).prodMk
            ((NNReal.continuous_coe.comp hTp).prodMk (hε.div_const 2))))
        (fun p => ⟨half_pos (hεpos p),
          add_nonneg p.2.1.2.1.coe_nonneg p.2.1.2.2.coe_nonneg⟩)
    exact hCs.add (hCr.div ((hε.div_const 16).pow (n + 2))
      (fun p => pow_ne_zero _ (div_ne_zero (hεpos p).ne' (by norm_num))))⟩

/-- The buffered coefficient is greater than one on its whole natural domain. -/
theorem one_lt_continuousBufferedStrongStratificationCoverConstant
    (n : ℕ) (Y : ℝ) (τ₀ ε : Ioi (0 : ℝ)) (A Tm Tp : ℝ≥0) :
    1 < continuousBufferedStrongStratificationCoverConstant n ((Y, τ₀), (A, Tm, Tp), ε) := by
  have hε : 0 < (ε : ℝ) := ε.property
  have hCr : 0 < transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (half_pos hε)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  have hB : 0 < transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) /
      ((ε : ℝ) / 16) ^ (n + 2) := div_pos hCr (pow_pos (by positivity) _)
  exact (one_lt_continuousGeneralStrongStratificationCoverConstant n Y τ₀
    ⟨(ε : ℝ) / 2, half_pos hε⟩ A Tm Tp).trans_le (le_add_of_nonneg_right hB.le)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Cover the same original stratum while reserving the quarter-squared past margin. -/
theorem exists_finset_buffered_strong_stratum_cover_with_continuous_bound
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
      (u.card : ℝ) ≤ continuousBufferedStrongStratificationCoverConstant
        (Module.finrank ℝ E) ((Y, ⟨τ₀, hτ₀⟩), (A, Tm, Tp), ⟨ε, hε.1⟩) * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8) := by
  classical
  have hε0 : 0 < ε := hε.1
  have hσ0 : 0 < (σ : ℝ) := hσ.1
  let n := Module.finrank ℝ E
  let Cs := continuousGeneralStrongStratificationCoverConstant n
    ((Y, ⟨τ₀, hτ₀⟩), (A, Tm, Tp), ⟨ε / 2, half_pos hε.1⟩)
  let Cr := transportCoveringConstant n A Tm Tp (ε / 2)
  let B := Cr / (ε / 16) ^ (n + 2)
  have hCs : 0 < Cs := zero_lt_one.trans
    (one_lt_continuousGeneralStrongStratificationCoverConstant n Y ⟨τ₀, hτ₀⟩
      ⟨ε / 2, half_pos hε.1⟩ A Tm Tp)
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
    obtain ⟨u, huQ, hcard, hcover⟩ :=
      exists_finset_general_strong_stratum_cover_with_continuous_bound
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
