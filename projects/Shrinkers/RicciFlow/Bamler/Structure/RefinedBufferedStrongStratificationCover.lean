/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousBufferedStrongStratificationCover
import RicciFlow.Combinatorics.SetFamily.IteratedCover

/-! # Arbitrary radius refinement of buffered strong-stratum covers -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal Topology
namespace RicciFlow.Bamler.Structure

/-- Jointly continuous large coefficient for arbitrary positive refinement ratios. -/
def continuousRefinedBufferedStrongCoverConstant (n : ℕ) :
    C(((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)) × Ioi (0 : ℝ), ℝ) :=
  ⟨fun p => 1 + transportCoveringConstant n 1 1 1 1 / (p.2 : ℝ) ^ (n + 2) *
    continuousBufferedStrongStratificationCoverConstant n p.1, by
    let X := ((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)) × Ioi (0 : ℝ)
    have hρ : Continuous (fun p : X => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.add
      ((continuous_const.div (hρ.pow (n + 2))
        (fun p => pow_ne_zero _ p.2.property.ne')).mul
          ((continuousBufferedStrongStratificationCoverConstant n).continuous.comp
            continuous_fst))⟩

/-- The refinement coefficient is greater than one on its whole natural domain. -/
theorem one_lt_continuousRefinedBufferedStrongCoverConstant
    (n : ℕ) (Y : ℝ) (τ₀ ε ρ : Ioi (0 : ℝ)) (A Tm Tp : ℝ≥0) :
    1 < continuousRefinedBufferedStrongCoverConstant n
      (((Y, τ₀), (A, Tm, Tp), ε), ρ) := by
  have hC : 0 < transportCoveringConstant n 1 1 1 1 :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have hB : 0 < continuousBufferedStrongStratificationCoverConstant n
      ((Y, τ₀), (A, Tm, Tp), ε) :=
    zero_lt_one.trans
      (one_lt_continuousBufferedStrongStratificationCoverConstant n Y τ₀ ε A Tm Tp)
  exact lt_add_of_pos_right _ (mul_pos (div_pos hC (pow_pos ρ.property _)) hB)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Refine the cover radius while retaining the original cutoff, set and exponent. -/
theorem exists_finset_refined_buffered_strong_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y τ₀ ε : ℝ} (k : ℕ) (o : M × ℝ) (A Tm Tp σ ρ : ℝ≥0)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hρ : (ρ : ℝ) ∈ Ioc (0 : ℝ) 1) (hτ₀ : 0 < τ₀)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K ε k σ (ENNReal.ofReal ε) ∩
      kernelParabolicNeighborhood hK o A Tm Tp)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - τ₀) o.2 o.1)
    (hanchor : a ≤ o.2 - τ₀) (hpast : a ≤ o.2 - (Tm : ℝ) - ε ^ 2 / 4) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ continuousRefinedBufferedStrongCoverConstant
        (Module.finrank ℝ E) (((Y, ⟨τ₀, hτ₀⟩), (A, Tm, Tp), ⟨ε, hε.1⟩), ⟨ρ, hρ.1⟩) *
        (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (ρ * (σ / 8)) := by
  classical
  let n := Module.finrank ℝ E
  let B := transportCoveringConstant n 1 1 1 1 / (ρ : ℝ) ^ (n + 2)
  let C := continuousBufferedStrongStratificationCoverConstant n
    ((Y, ⟨τ₀, hτ₀⟩), (A, Tm, Tp), ⟨ε, hε.1⟩)
  have hB : 0 < B := div_pos
    (zero_lt_one.trans
      (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num)))
    (pow_pos hρ.1 _)
  obtain ⟨u, huQ, hcard, hcover⟩ :=
    exists_finset_buffered_strong_stratum_cover_with_continuous_bound
      k o A Tm Tp σ hε hσ hτ₀ hS hK hg hflow hcarrier Q hQ hN hanchor hpast
  have hstep : ∀ x ∈ Q, ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ Q ∧
      (v.card : ℝ) ≤ B ∧ Q ∩ kernelParabolicBall hK x (σ / 8) ⊆
        ⋃ z ∈ v, kernelParabolicBall hK z (ρ * (σ / 8)) := by
    intro x hx
    have hlow := (kernelParabolicNeighborhood_time_bounds hK (hQ hx).2).2.2.1
    have hsq : (σ : ℝ) ^ 2 ≤ ε ^ 2 := by nlinarith only [hσ.1, hσ.2]
    have hmargin : a ≤ x.2 - 2 * ((σ / 8 : ℝ≥0) : ℝ) ^ 2 := by
      change a ≤ x.2 - 2 * ((σ : ℝ) / 8) ^ 2
      nlinarith only [hpast, hlow, hsq, sq_nonneg ε]
    obtain ⟨v, hvQ, hvcard, hvcover⟩ := exists_finset_kernelParabolicBall_subset_cover
      x (σ / 8) (by exact div_pos hσ.1 (by norm_num))
      hS hK hg hflow hcarrier hρ hmargin
      (Q ∩ kernelParabolicBall hK x (σ / 8)) inter_subset_right
    refine ⟨v, hvQ.trans inter_subset_left, hvcard, ?_⟩
    have heq : (⟨(ρ : ℝ), hρ.1.le⟩ : ℝ≥0) = ρ := Subtype.ext rfl
    simpa only [heq] using hvcover
  obtain ⟨v, hvQ, hvcard, hvcover⟩ := Set.exists_finset_cover_refinement Q
    (fun x => kernelParabolicBall hK x (σ / 8))
    (fun x => kernelParabolicBall hK x (ρ * (σ / 8))) u huQ hcover B hstep
  refine ⟨v, hvQ, ?_, hvcover⟩
  change (v.card : ℝ) ≤ (1 + B * C) * (σ : ℝ) ^ (-(k : ℝ) - ε)
  calc
    (v.card : ℝ) ≤ (u.card : ℝ) * B := hvcard
    _ ≤ (C * (σ : ℝ) ^ (-(k : ℝ) - ε)) * B :=
      mul_le_mul_of_nonneg_right hcard hB.le
    _ = (B * C) * (σ : ℝ) ^ (-(k : ℝ) - ε) := by ring
    _ ≤ (1 + B * C) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg σ.coe_nonneg _)

end RicciFlow.Bamler.Structure
