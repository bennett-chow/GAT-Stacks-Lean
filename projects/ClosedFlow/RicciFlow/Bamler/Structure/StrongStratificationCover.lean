/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedStratificationCover
import RicciFlow.Bamler.Structure.ScaleNormalizedStrongStratum

/-! # Preliminary quantitative stratification with strong coordinates

The improvement stated at the opening of Bamler III Section 12 follows
from strong-coordinate existence. All staticity predicates in this module
are explicitly scale-normalized; no prescribed-coordinate approximation
is used or assumed.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- The strong-coordinate covering constant is independent of the stratum
index, flow, subset and both physical and target radii. -/
def strongStratificationCoverConstant (n : ℕ) (Y ε : ℝ) : ℝ :=
  let δ := strongStratumWeakTolerance ε
  scaleNormalizedStratificationCoverConstant n Y δ +
    transportCoveringConstant n 1 1 1 1 / δ ^ (n + 2)

theorem strongStratificationCoverConstant_pos (n : ℕ) (Y : ℝ)
    {ε : ℝ} (hε : 0 < ε) : 0 < strongStratificationCoverConstant n Y ε := by
  have hδ := (strongStratumWeakTolerance_spec hε).1.1
  have hC : 0 < transportCoveringConstant n 1 1 1 1 :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  exact add_pos (scaleNormalizedStratificationCoverConstant_pos n Y hδ)
    (div_pos hC (pow_pos hδ _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The normalized strong-coordinate stratum admits the same k+epsilon
covering exponent from one central entropy bound. Covers have centers in
the chosen subset and exist at every target radius in (0,epsilon). -/
theorem exists_finset_scaleNormalized_strong_stratum_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y ε : ℝ} (k : ℕ) (o : M × ℝ) (R τ : ℝ≥0) (hR : 0 < (R : ℝ))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K ε k
      ((τ : ℝ) * R) (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ strongStratificationCoverConstant (Module.finrank ℝ E) Y ε *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (τ * R) := by
  let n := Module.finrank ℝ E
  let δ := strongStratumWeakTolerance ε
  let Cw := scaleNormalizedStratificationCoverConstant n Y δ
  let Cr := transportCoveringConstant n 1 1 1 1
  have hδspec := strongStratumWeakTolerance_spec hε.1
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδspec.1.1, hδspec.2.1⟩
  have hCw : 0 < Cw := scaleNormalizedStratificationCoverConstant_pos n Y hδ.1
  have hCr : 0 < Cr :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have htotal : 0 ≤ Cw + Cr / δ ^ (n + 2) := (add_pos hCw (div_pos hCr (pow_pos hδ.1 _))).le
  have hτ1 : (τ : ℝ) ≤ 1 := (hτ.2.trans hε.2).le
  by_cases hτδ : (τ : ℝ) < δ
  · have hQw : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K δ k
        ((τ : ℝ) * R) (ENNReal.ofReal (δ * R)) ∩ kernelParabolicBall hK o R :=
      hQ.trans (scaleNormalizedStrongQuantitativeStratum_inter_ball_subset_weak
        k o R hR hS hK hg hflow hδspec.1 hε.2 hδspec.2.2 hao)
    obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_scaleNormalized_stratum_cover
      k o R τ hR hδ ⟨hτ.1, hτδ⟩ hS hK hg hflow hcarrier Q hQw hN hao
    refine ⟨u, huQ, hcard.trans ?_, hcover⟩
    change Cw * (τ : ℝ) ^ (-(k : ℝ) - δ) ≤
      (Cw + Cr / δ ^ (n + 2)) * (τ : ℝ) ^ (-(k : ℝ) - ε)
    exact mul_le_mul
      (le_add_of_nonneg_right (div_nonneg hCr.le (pow_pos hδ.1 _).le))
      (Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ1 (by linarith only [hδspec.1.2]))
      (Real.rpow_pos_of_pos hτ.1 _).le htotal
  · have hδτ : δ ≤ τ := le_of_not_gt hτδ
    obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_kernelParabolicBall_subset_cover
      o R hR hS hK hg hflow hcarrier ⟨hτ.1, hτ1⟩ hao Q (fun _ hz => (hQ hz).2)
    refine ⟨u, huQ, hcard.trans ?_, hcover⟩
    change Cr / (τ : ℝ) ^ (n + 2) ≤
      (Cw + Cr / δ ^ (n + 2)) * (τ : ℝ) ^ (-(k : ℝ) - ε)
    have hp : 1 ≤ (τ : ℝ) ^ (-(k : ℝ) - ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ.1 hτ1
        (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
    calc
      Cr / (τ : ℝ) ^ (n + 2) ≤ Cr / δ ^ (n + 2) :=
        div_le_div_of_nonneg_left hCr.le (pow_pos hδ.1 _) (pow_le_pow_left₀ hδ.1.le hδτ _)
      _ ≤ Cw + Cr / δ ^ (n + 2) := le_add_of_nonneg_left hCw.le
      _ ≤ _ := le_mul_of_one_le_right htotal hp

end RicciFlow.Bamler.Structure
