/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedWeakStratum
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall

/-! # Strong-coordinate quantitative strata with normalized staticity

Bamler III, opening of Section 12: weak-to-strong existence allows the
covering theorem to use strong splitting. No approximation to prescribed
weak coordinates is used. Physical kernel bands are checked explicitly.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- A universal weak tolerance for the strong-coordinate stratum. -/
def strongStratumWeakTolerance (ε : ℝ) : ℝ :=
  min (ε / 2) (min (1 / 2) (weakToStrongSplittingThreshold ε))

theorem strongStratumWeakTolerance_spec {ε : ℝ} (hε : 0 < ε) :
    strongStratumWeakTolerance ε ∈ Ioo (0 : ℝ) ε ∧
      strongStratumWeakTolerance ε < 1 ∧
      strongStratumWeakTolerance ε ≤ weakToStrongSplittingThreshold ε := by
  refine ⟨⟨lt_min (half_pos hε)
    (lt_min (by norm_num) (weakToStrongSplittingThreshold_pos ε)),
    (min_le_left _ _).trans_lt (half_lt_self hε)⟩, ?_, ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  · exact (min_le_right _ _).trans (min_le_right _ _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The strong-coordinate variant of the normalized stratum. Both
splitting indices are signed, and the scale interval is open. -/
def scaleNormalizedStrongQuantitativeStratum {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (ε : ℝ) (k : ℕ) (r₁ : ℝ) (r₂ : ℝ≥0∞) : Set (M × ℝ) :=
  {z | z.2 ∈ J.carrier ∧ ∀ r : ℝ, r₁ < r → ENNReal.ofReal r < r₂ →
    ¬ (IsAlmostSelfsimilar S K z.2 ε r z.1 ∧
      IsStronglySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) + 1)) ∧
    ¬ (IsAlmostSelfsimilar S K z.2 ε r z.1 ∧
      IsScaleNormalizedAlmostStatic S K z.2 ε r z.1 ∧
      IsStronglySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) - 1))}

/-- Strong-coordinate strata have the same nesting in dimension. -/
theorem scaleNormalizedStrongQuantitativeStratum_mono_dimension
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (ε : ℝ) (r₁ : ℝ) (r₂ : ℝ≥0∞) {k l : ℕ} (hkl : k ≤ l) :
    scaleNormalizedStrongQuantitativeStratum S K ε k r₁ r₂ ⊆
      scaleNormalizedStrongQuantitativeStratum S K ε l r₁ r₂ := by
  rintro z ⟨ht, hz⟩
  refine ⟨ht, fun r hr₁ hr₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨hs, hw⟩
    exact (hz r hr₁ hr₂).1 ⟨hs, hw.mono_dimension (by omega)⟩
  · rintro ⟨hs, hstatic, hw⟩
    exact (hz r hr₁ hr₂).2 ⟨hs, hstatic, hw.mono_dimension (by omega)⟩

/-- Since strong coordinates are weak coordinates, the strong-coordinate
stratum contains the weak-coordinate stratum at the same tolerance. -/
theorem scaleNormalizedWeakQuantitativeStratum_subset_strong
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (ε : ℝ) (k : ℕ) (r₁ : ℝ) (r₂ : ℝ≥0∞) :
    scaleNormalizedWeakQuantitativeStratum S K ε k r₁ r₂ ⊆
      scaleNormalizedStrongQuantitativeStratum S K ε k r₁ r₂ := by
  rintro z ⟨ht, hz⟩
  refine ⟨ht, fun r hr₁ hr₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨hs, hw⟩
    exact (hz r hr₁ hr₂).1
      ⟨hs, hw.isWeaklySplit hs.epsilon_pos hs.epsilon_lt_one hs.radius_pos⟩
  · rintro ⟨hs, hstatic, hw⟩
    exact (hz r hr₁ hr₂).2
      ⟨hs, hstatic, hw.isWeaklySplit hs.epsilon_pos hs.epsilon_lt_one hs.radius_pos⟩

variable [I.Boundaryless] [ConnectedSpace M]

/-- On the original two-radius past buffer, the strong-coordinate stratum
is contained in a weak-coordinate stratum with smaller universal tolerance
and upper scale. The needed long bands are derived, not supplied. -/
theorem scaleNormalizedStrongQuantitativeStratum_inter_ball_subset_weak
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b ε δ r₁ : ℝ} (k : ℕ) (o : M × ℝ) (R : ℝ≥0) (hR : 0 < (R : ℝ))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hδ : δ ∈ Ioo (0 : ℝ) ε) (hε : ε < 1)
    (hsmall : δ ≤ weakToStrongSplittingThreshold ε)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    scaleNormalizedStrongQuantitativeStratum S K ε k r₁ (ENNReal.ofReal (ε * R)) ∩
        kernelParabolicBall hK o R ⊆
      scaleNormalizedWeakQuantitativeStratum S K δ k r₁ (ENNReal.ofReal (δ * R)) ∩
        kernelParabolicBall hK o R := by
  rintro z ⟨hz, hzball⟩
  have htimes := kernelParabolicNeighborhood_time_bounds hK hzball
  have htlo : o.2 - (R : ℝ) ^ 2 ≤ z.2 := htimes.2.2.1
  refine ⟨⟨hz.1, ?_⟩, hzball⟩
  intro r hr₁ hr₂
  have hrδ : r < δ * R := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ.1 hR)).mp hr₂
  have hrε : ENNReal.ofReal r < ENNReal.ofReal (ε * R) :=
    hr₂.trans ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (hδ.1.trans hδ.2) hR)).mpr
      (mul_lt_mul_of_pos_right hδ.2 hR))
  have hband (hr : 0 < r) : a ≤ splittingStart z.2 δ r := by
    have hr2 := pow_le_pow_left₀ hr.le hrδ.le 2
    have hδ1 : δ ≤ 1 := (hδ.2.trans hε).le
    have hd2 : δ ^ 2 ≤ δ := by nlinarith only [hδ.1, hδ1]
    have hh : r ^ 2 ≤ δ * (R : ℝ) ^ 2 :=
      hr2.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _))
    have hinv : δ⁻¹ * r ^ 2 ≤ (R : ℝ) ^ 2 :=
      (inv_mul_le_iff₀' hδ.1).mpr (by simpa only [mul_comm] using hh)
    change a ≤ z.2 - δ⁻¹ * r ^ 2
    linarith only [hao, htlo, hinv]
  refine ⟨?_, ?_⟩
  · rintro ⟨hs, hw⟩
    exact (hz.2 r hr₁ hrε).1 ⟨hs.mono hδ.2.le hε,
      hw.isStronglySplit_ricciFlow hS hK hg hflow (hband hs.radius_pos) htimes.2.2.2.1
        (hδ.1.trans hδ.2) hδ.1 hs.radius_pos hsmall⟩
  · rintro ⟨hs, hstatic, hw⟩
    exact (hz.2 r hr₁ hrε).2 ⟨hs.mono hδ.2.le hε, hstatic.mono hδ.2.le hε,
      hw.isStronglySplit_ricciFlow hS hK hg hflow (hband hs.radius_pos) htimes.2.2.2.1
        (hδ.1.trans hδ.2) hδ.1 hs.radius_pos hsmall⟩

end RicciFlow.Bamler.Structure
