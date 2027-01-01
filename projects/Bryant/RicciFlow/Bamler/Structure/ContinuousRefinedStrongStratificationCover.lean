/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousStrongStratificationCover
import RicciFlow.Combinatorics.SetFamily.IteratedCover

/-! # Refining strong-stratum covers without changing the stratum cutoff
A jointly continuous coefficient controls actual refinement without changing
the original strong stratum, its cutoff or the k+epsilon covering exponent.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

/-- Jointly continuous large coefficient for refinement of the target radius. -/
def continuousRefinedStrongStratificationCoverConstant (n : ℕ) :
    C((ℝ × Ioi (0 : ℝ)) × Ioi (0 : ℝ), ℝ) :=
  ⟨fun x => 1 + transportCoveringConstant n 1 1 1 1 / (x.2 : ℝ) ^ (n + 2) *
      (continuousStrongStratificationCoverConstant n x.1 + (2 : ℝ) ^ (n + 2)), by
    apply continuous_const.add
    exact (continuous_const.div ((continuous_subtype_val.comp continuous_snd).pow _)
      (fun x => pow_ne_zero _ (ne_of_gt x.2.property))).mul
        (((continuousStrongStratificationCoverConstant n).continuous.comp
          continuous_fst).add continuous_const)⟩

/-- The refinement coefficient is large on its full positive parameter domain. -/
theorem one_lt_continuousRefinedStrongStratificationCoverConstant
    (n : ℕ) (Y : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    1 < continuousRefinedStrongStratificationCoverConstant n ((Y, ⟨ε, hε⟩), ⟨η, hη⟩) := by
  have hCr : 0 < transportCoveringConstant n 1 1 1 1 :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have hCs := (continuousStrongStratificationCoverConstant_spec n Y hε).1
  change 1 < 1 + transportCoveringConstant n 1 1 1 1 / η ^ (n + 2) *
    (continuousStrongStratificationCoverConstant n (Y, ⟨ε, hε⟩) + (2 : ℝ) ^ (n + 2))
  have hp : 0 < transportCoveringConstant n 1 1 1 1 / η ^ (n + 2) *
      (continuousStrongStratificationCoverConstant n (Y, ⟨ε, hε⟩) + (2 : ℝ) ^ (n + 2)) :=
    mul_pos (div_pos hCr (pow_pos hη _))
      (add_pos (zero_lt_one.trans hCs) (by positivity))
  linarith only [hp]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Refine the actual cover without changing the original strong stratum or cutoff. -/
theorem exists_finset_strong_stratum_refined_cover_with_continuous_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y ε : ℝ} (k : ℕ) (o : M × ℝ) (R τ η : ℝ≥0) (hR : 0 < (R : ℝ))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hη : (η : ℝ) ∈ Ioc (0 : ℝ) 1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K ε k
      ((τ : ℝ) * R) (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ continuousRefinedStrongStratificationCoverConstant
        (Module.finrank ℝ E) ((Y, ⟨ε, hε.1⟩), ⟨(η : ℝ), hη.1⟩) *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (η * τ * R) := by
  classical
  let n := Module.finrank ℝ E
  let Cr := transportCoveringConstant n 1 1 1 1
  let Cs := continuousStrongStratificationCoverConstant n (Y, ⟨ε, hε.1⟩)
  let B := Cr / (η : ℝ) ^ (n + 2)
  have hCr : 0 < Cr :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have hCs : 0 < Cs := zero_lt_one.trans
    (continuousStrongStratificationCoverConstant_spec n Y hε.1).1
  have hB : 0 < B := div_pos hCr (pow_pos hη.1 _)
  have hτ1 : (τ : ℝ) ≤ 1 := (hτ.2.trans hε.2).le
  have hpow : 1 ≤ (τ : ℝ) ^ (-(k : ℝ) - ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ.1 hτ1
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
  suffices hx : ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ B * (Cs + (2 : ℝ) ^ (n + 2)) *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (η * τ * R) by
    obtain ⟨u, huQ, hcard, hcover⟩ := hx
    refine ⟨u, huQ, hcard.trans ?_, hcover⟩
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg τ.coe_nonneg _)
    change B * (Cs + (2 : ℝ) ^ (n + 2)) ≤ 1 + B * (Cs + (2 : ℝ) ^ (n + 2))
    exact le_add_of_nonneg_left zero_le_one
  by_cases hsmall : (τ : ℝ) ≤ 1 / 2
  · obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_strong_stratum_cover_with_continuous_bound
      k o R τ hR hε hτ hS hK hg hflow hcarrier Q hQ hN hao
    have hstep : ∀ x ∈ Q, ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ Q ∧
        (v.card : ℝ) ≤ B ∧
        Q ∩ kernelParabolicBall hK x (τ * R) ⊆
          ⋃ z ∈ v, kernelParabolicBall hK z (η * τ * R) := by
      intro x hx
      have hlow := (kernelParabolicNeighborhood_time_bounds hK (hQ hx).2).2.2.1
      have htau : 2 * (τ : ℝ) ^ 2 ≤ 1 := by
        nlinarith only [hsmall, hτ.1, sq_nonneg ((τ : ℝ) - 1 / 2)]
      have hscale : 2 * ((τ * R : ℝ≥0) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
        calc
          _ = (2 * (τ : ℝ) ^ 2) * (R : ℝ) ^ 2 := by push_cast; ring
          _ ≤ 1 * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_right htau (sq_nonneg _)
          _ = _ := one_mul _
      have hpast : a ≤ x.2 - 2 * ((τ * R : ℝ≥0) : ℝ) ^ 2 := by
        change o.2 - (R : ℝ) ^ 2 ≤ x.2 at hlow
        linarith only [hao, hlow, hscale]
      obtain ⟨v, hvQ, hvcard, hvcover⟩ := exists_finset_kernelParabolicBall_subset_cover
        x (τ * R) (mul_pos hτ.1 hR) hS hK hg hflow hcarrier hη hpast
        (Q ∩ kernelParabolicBall hK x (τ * R)) inter_subset_right
      refine ⟨v, hvQ.trans inter_subset_left, hvcard, ?_⟩
      have hηeq : (⟨(η : ℝ), hη.1.le⟩ : ℝ≥0) = η := Subtype.ext rfl
      simpa only [hηeq, mul_assoc] using hvcover
    obtain ⟨v, hvQ, hvcard, hvcover⟩ := Set.exists_finset_cover_refinement Q
      (fun x => kernelParabolicBall hK x (τ * R))
      (fun x => kernelParabolicBall hK x (η * τ * R)) u huQ hcover B hstep
    refine ⟨v, hvQ, ?_, hvcover⟩
    calc
      (v.card : ℝ) ≤ (u.card : ℝ) * B := hvcard
      _ ≤ (Cs * (τ : ℝ) ^ (-(k : ℝ) - ε)) * B :=
        mul_le_mul_of_nonneg_right hcard hB.le
      _ = (B * Cs) * (τ : ℝ) ^ (-(k : ℝ) - ε) := by ring
      _ ≤ (B * (Cs + (2 : ℝ) ^ (n + 2))) * (τ : ℝ) ^ (-(k : ℝ) - ε) := by
        gcongr
        exact le_add_of_nonneg_right (pow_nonneg (by norm_num) _)
  · have hhalf : (1 / 2 : ℝ) ≤ τ := (lt_of_not_ge hsmall).le
    have hητ : (η : ℝ) * τ ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨mul_pos hη.1 hτ.1, ?_⟩
      calc
        (η : ℝ) * τ ≤ 1 * 1 := mul_le_mul hη.2 hτ1 τ.coe_nonneg (by norm_num)
        _ = 1 := one_mul _
    obtain ⟨v, hvQ, hvcard, hvcover⟩ := exists_finset_kernelParabolicBall_subset_cover
      o R hR hS hK hg hflow hcarrier hητ hao Q (fun _ hx => (hQ hx).2)
    refine ⟨v, hvQ, ?_, ?_⟩
    · have hraw : (v.card : ℝ) ≤ B / (τ : ℝ) ^ (n + 2) := by
        simpa only [B, Cr, n, mul_pow, div_div] using hvcard
      calc
        (v.card : ℝ) ≤ B / (τ : ℝ) ^ (n + 2) := hraw
        _ ≤ B / (1 / 2 : ℝ) ^ (n + 2) :=
          div_le_div_of_nonneg_left hB.le (pow_pos (by norm_num) _)
            (pow_le_pow_left₀ (by norm_num) hhalf _)
        _ = B * (2 : ℝ) ^ (n + 2) := by simp
        _ ≤ B * (Cs + (2 : ℝ) ^ (n + 2)) := by gcongr; linarith only [hCs]
        _ ≤ (B * (Cs + (2 : ℝ) ^ (n + 2))) * (τ : ℝ) ^ (-(k : ℝ) - ε) :=
          le_mul_of_one_le_right (mul_nonneg hB.le (by positivity)) hpow
    · exact hvcover

end RicciFlow.Bamler.Structure
