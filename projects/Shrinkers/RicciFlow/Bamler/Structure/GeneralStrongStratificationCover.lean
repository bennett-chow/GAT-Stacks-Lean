/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.RefinedStrongStratificationCover
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhoodRoughCover
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower

/-! # Strong-stratum covers on general parabolic neighborhoods -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- A uniform cover coefficient from the original Nash anchor and physical extents. -/
def generalStrongStratificationCoverConstant
    (n : ℕ) (Y τ₀ : ℝ) (A Tm Tp : ℝ≥0) (ε : ℝ) : ℝ :=
  transportCoveringConstant n A Tm Tp (ε / 2) / (ε / 4) ^ (n + 2) *
    refinedStrongStratificationCoverConstant n
      (parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm Tp ε) ε (1 / 8) +
    transportCoveringConstant n A Tm Tp (ε / 2) / (ε * (ε / 4) / 8) ^ (n + 2)

/-- The general cover coefficient is positive for positive tolerance. -/
theorem generalStrongStratificationCoverConstant_pos
    (n : ℕ) (Y τ₀ : ℝ) (A Tm Tp : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < generalStrongStratificationCoverConstant n Y τ₀ A Tm Tp ε := by
  have hC : 0 < transportCoveringConstant n A Tm Tp (ε / 2) :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by positivity)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  exact add_pos (mul_pos (div_pos hC (pow_pos (by positivity) _))
    (refinedStrongStratificationCoverConstant_pos _ _ hε (by norm_num)))
    (div_pos hC (pow_pos (by positivity) _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Cover the same strong stratum in a general neighborhood at one eighth of
its lower cutoff, with centers in the chosen subset and the original Nash anchor. -/
theorem exists_finset_general_strong_stratum_cover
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
    (hanchor : a ≤ o.2 - τ₀) (hpast : a ≤ o.2 - (Tm : ℝ) - ε ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ generalStrongStratificationCoverConstant
        (Module.finrank ℝ E) Y τ₀ A Tm Tp ε * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8) := by
  classical
  have hε0 : 0 < ε := hε.1
  have hσ0 : 0 < (σ : ℝ) := hσ.1
  let n := Module.finrank ℝ E
  let r : ℝ≥0 := ⟨ε / 4, by positivity⟩
  let Cr := transportCoveringConstant n A Tm Tp (ε / 2)
  let Yloc := parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm Tp ε
  let Cs := refinedStrongStratificationCoverConstant n Yloc ε (1 / 8)
  let N0 := Cr / (r : ℝ) ^ (n + 2)
  let N1 := Cr / (ε * (r : ℝ) / 8) ^ (n + 2)
  have hr : 0 < (r : ℝ) := by change 0 < ε / 4; positivity
  have hr1 : (r : ℝ) ≤ 1 := by change ε / 4 ≤ 1; linarith only [hε.2]
  have hCr : 0 < Cr := zero_lt_one.trans
    (one_lt_transportCoveringConstant _ _ _ _ (by positivity)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  have hCs : 0 < Cs := refinedStrongStratificationCoverConstant_pos n Yloc hε.1
    (by norm_num)
  have hN0 : 0 < N0 := div_pos hCr (pow_pos hr _)
  have hN1 : 0 < N1 := div_pos hCr (pow_pos (by positivity) _)
  have hpow : 1 ≤ (σ : ℝ) ^ (-(k : ℝ) - ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ.1 (hσ.2.trans hε.2).le
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
  have hpast' : a ≤ o.2 - (Tm : ℝ) - (ε / 2) ^ 2 := by
    nlinarith only [hpast, sq_nonneg ε]
  change ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
    (u.card : ℝ) ≤ (N0 * Cs + N1) * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
    Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8)
  by_cases hsmall : (σ : ℝ) < ε * r
  · obtain ⟨u, huQ, hcard, hcover⟩ :=
      exists_finset_kernelParabolicNeighborhood_subset_cover o A Tm Tp r (ε / 2)
        (by positivity) ⟨hr, by change ε / 4 ≤ ε / 2; linarith only [hε.1]⟩
        hS hK hg hflow hcarrier hpast' Q (fun _ hx => (hQ hx).2)
    have hstep : ∀ x ∈ Q, ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ Q ∧
        (v.card : ℝ) ≤ Cs * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
        Q ∩ kernelParabolicBall hK x r ⊆ ⋃ z ∈ v, kernelParabolicBall hK z (σ / 8) := by
      intro x hx
      let τ : ℝ≥0 := σ / r
      have hτeq : (τ : ℝ) * r = σ := by
        change ((σ : ℝ) / r) * r = σ
        exact div_mul_cancel₀ _ hr.ne'
      have hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε :=
        ⟨div_pos hσ.1 hr, (div_lt_iff₀ hr).mpr hsmall⟩
      have hlocal : Q ∩ kernelParabolicBall hK x r ⊆
          scaleNormalizedStrongQuantitativeStratum S K ε k
            ((τ : ℝ) * r) (ENNReal.ofReal (ε * r)) ∩ kernelParabolicBall hK x r := by
        rintro z ⟨hz, hzball⟩
        refine ⟨⟨(hQ hz).1.1, ?_⟩, hzball⟩
        intro s hs₁ hs₂
        rw [hτeq] at hs₁
        exact (hQ hz).1.2 s hs₁ (hs₂.trans_le (ENNReal.ofReal_le_ofReal
          (by nlinarith only [hr1, hε.1])))
      have hNlocal : -Yloc ≤ pointedNashEntropy S.base.metric K
          (x.2 - (r : ℝ) ^ 2) x.2 x.1 :=
        pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood S hS hK hg hflow hcarrier
          o x A Tm Tp hτ₀ hε.1 hanchor hpast (hQ hx).2
          ⟨hr, by change ε / 4 ≤ ε / 2; linarith only [hε.1]⟩ hN
      have hlow := (kernelParabolicNeighborhood_time_bounds hK (hQ hx).2).2.2.1
      have hmargin : a ≤ x.2 - 2 * (r : ℝ) ^ 2 := by
        change a ≤ x.2 - 2 * (ε / 4) ^ 2
        nlinarith only [hpast, hlow, sq_nonneg ε]
      obtain ⟨v, hvQ, hvcard, hvcover⟩ :=
        exists_finset_scaleNormalized_strong_stratum_refined_cover k x r τ (1 / 8) hr hε
          hτ (by norm_num) hS hK hg hflow hcarrier
          (Q ∩ kernelParabolicBall hK x r) hlocal hNlocal hmargin
      have hrpow : 1 ≤ (r : ℝ) ^ (-(k : ℝ) - ε) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1
          (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
      have hτpow : (τ : ℝ) ^ (-(k : ℝ) - ε) ≤ (σ : ℝ) ^ (-(k : ℝ) - ε) := by
        change ((σ : ℝ) / r) ^ (-(k : ℝ) - ε) ≤ _
        rw [Real.div_rpow σ.coe_nonneg r.coe_nonneg]
        exact div_le_self (Real.rpow_nonneg σ.coe_nonneg _) hrpow
      have hrad : (1 / 8 : ℝ≥0) * τ * r = σ / 8 := by
        apply Subtype.ext
        change (1 / 8 : ℝ) * (τ : ℝ) * r = (σ : ℝ) / 8
        rw [mul_assoc, hτeq]
        ring
      refine ⟨v, hvQ.trans inter_subset_left,
        hvcard.trans (mul_le_mul_of_nonneg_left hτpow hCs.le), ?_⟩
      simpa only [hrad] using hvcover
    obtain ⟨v, hvQ, hvcard, hvcover⟩ := Set.exists_finset_cover_refinement Q
      (fun x => kernelParabolicBall hK x r) (fun x => kernelParabolicBall hK x (σ / 8))
      u huQ hcover (Cs * (σ : ℝ) ^ (-(k : ℝ) - ε)) hstep
    refine ⟨v, hvQ, ?_, hvcover⟩
    calc
      (v.card : ℝ) ≤ (u.card : ℝ) * (Cs * (σ : ℝ) ^ (-(k : ℝ) - ε)) := hvcard
      _ ≤ N0 * (Cs * (σ : ℝ) ^ (-(k : ℝ) - ε)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hCs.le (zero_le_one.trans hpow))
      _ = (N0 * Cs) * (σ : ℝ) ^ (-(k : ℝ) - ε) := (mul_assoc _ _ _).symm
      _ ≤ (N0 * Cs + N1) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN1.le) (zero_le_one.trans hpow)
  · have hlarge : ε * (r : ℝ) ≤ σ := le_of_not_gt hsmall
    obtain ⟨v, hvQ, hvcard, hvcover⟩ :=
      exists_finset_kernelParabolicNeighborhood_subset_cover o A Tm Tp (σ / 8) (ε / 2)
        (by positivity) ⟨by change 0 < (σ : ℝ) / 8; positivity,
          by change (σ : ℝ) / 8 ≤ ε / 2; linarith only [hσ.2, hε.1]⟩
        hS hK hg hflow hcarrier hpast' Q (fun _ hx => (hQ hx).2)
    refine ⟨v, hvQ, ?_, hvcover⟩
    calc
      (v.card : ℝ) ≤ Cr / ((σ : ℝ) / 8) ^ (n + 2) := hvcard
      _ ≤ N1 := div_le_div_of_nonneg_left hCr.le (pow_pos (by positivity) _)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hlarge]) _)
      _ ≤ N0 * Cs + N1 := le_add_of_nonneg_left (mul_nonneg hN0.le hCs.le)
      _ ≤ (N0 * Cs + N1) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        le_mul_of_one_le_right (add_nonneg (mul_nonneg hN0.le hCs.le) hN1.le) hpow

end RicciFlow.Bamler.Structure
