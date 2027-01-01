/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongStratificationCover
import RicciFlow.Combinatorics.SetFamily.IteratedCover

/-! # Refining strong-stratum covers without changing the stratum cutoff
Actual rough P-star covers refine the target radius, retaining the original
strong stratum and its k+epsilon covering exponent.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- The target-radius refinement changes only the dimensional coefficient. -/
def refinedStrongStratificationCoverConstant (n : ℕ) (Y ε η : ℝ) : ℝ :=
  transportCoveringConstant n 1 1 1 1 / η ^ (n + 2) *
    (strongStratificationCoverConstant n Y ε + (2 : ℝ) ^ (n + 2))

/-- The refinement coefficient is positive on its natural parameter domain. -/
theorem refinedStrongStratificationCoverConstant_pos (n : ℕ) (Y : ℝ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    0 < refinedStrongStratificationCoverConstant n Y ε η := by
  have hC : 0 < transportCoveringConstant n 1 1 1 1 :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  exact mul_pos (div_pos hC (pow_pos hη _))
    (add_pos (strongStratificationCoverConstant_pos n Y hε) (by positivity))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Refine the cover radius while retaining the SAME strong stratum, past-domain
guard and covering exponent. The centers remain in the prescribed subset. -/
theorem exists_finset_scaleNormalized_strong_stratum_refined_cover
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
      (u.card : ℝ) ≤ refinedStrongStratificationCoverConstant (Module.finrank ℝ E) Y ε η *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (η * τ * R) := by
  classical
  let n := Module.finrank ℝ E
  let Cr := transportCoveringConstant n 1 1 1 1
  let Cs := strongStratificationCoverConstant n Y ε
  let B := Cr / (η : ℝ) ^ (n + 2)
  have hCr : 0 < Cr :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have hCs : 0 < Cs := strongStratificationCoverConstant_pos n Y hε.1
  have hB : 0 < B := div_pos hCr (pow_pos hη.1 _)
  have hτ1 : (τ : ℝ) ≤ 1 := (hτ.2.trans hε.2).le
  have hpow : 1 ≤ (τ : ℝ) ^ (-(k : ℝ) - ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ.1 hτ1
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
  change ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
    (u.card : ℝ) ≤ B * (Cs + (2 : ℝ) ^ (n + 2)) *
      (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
    Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (η * τ * R)
  by_cases hsmall : (τ : ℝ) ≤ 1 / 2
  · obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_scaleNormalized_strong_stratum_cover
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
