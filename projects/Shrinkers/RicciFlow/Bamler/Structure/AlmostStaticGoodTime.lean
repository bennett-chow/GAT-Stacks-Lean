/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticScalarCriterion
import RicciFlow.Bamler.Structure.AlmostScalarMonotonicity

/-! # Closing unit-scale almost-staticity from a good scalar-curvature slice -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The good-time cutoff accounts for the final division by ε. -/
def almostStaticGoodTimeCutoff (C ε : ℝ) : ℝ :=
  min (ε / 2) (min (1 / 2) (ε ^ 2 / (2 * (|C| + 1))))

theorem almostStaticGoodTimeCutoff_spec (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostStaticGoodTimeCutoff C ε ∧ almostStaticGoodTimeCutoff C ε ≤ ε / 2 ∧
      almostStaticGoodTimeCutoff C ε ≤ 1 / 2 ∧
      (C + 1) * almostStaticGoodTimeCutoff C ε ≤ ε ^ 2 := by
  have hd : 0 < 2 * (|C| + 1) := by positivity
  have hθ : 0 < almostStaticGoodTimeCutoff C ε := by
    unfold almostStaticGoodTimeCutoff
    positivity
  have hh := min_le_right (ε / 2) (min (1 / 2) (ε ^ 2 / (2 * (|C| + 1))))
  have hp := (le_div_iff₀ hd).mp (hh.trans (min_le_right _ _))
  change almostStaticGoodTimeCutoff C ε * (2 * (|C| + 1)) ≤ ε ^ 2 at hp
  refine ⟨hθ, min_le_left _ _, hh.trans (min_le_left _ _), ?_⟩
  have hcoef : C + 1 ≤ 2 * (|C| + 1) := by linarith only [le_abs_self C, abs_nonneg C]
  have hm := mul_le_mul_of_nonneg_right hcoef hθ.le
  change (C + 1) * almostStaticGoodTimeCutoff C ε ≤ ε ^ 2
  nlinarith only [hm, hp]

/-- A positive selfsimilarity threshold for the last scalar-monotonicity step. -/
def almostStaticGoodTimeThreshold (n : ℕ) (Y C ε : ℝ) : ℝ :=
  min ε (scalarAlmostMonotonicityThreshold n Y (almostStaticGoodTimeCutoff C ε))

theorem almostStaticGoodTimeThreshold_pos_le (n : ℕ) (Y C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostStaticGoodTimeThreshold n Y C ε ∧ almostStaticGoodTimeThreshold n Y C ε ≤ ε :=
  ⟨lt_min hε (scalarAlmostMonotonicityThreshold_pos n Y
    (almostStaticGoodTimeCutoff_spec C hε).1), min_le_left _ _⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A good first-pole scalar slice closes all three literal unit-scale
almost-static conditions. The cutoff and threshold are chosen before the
flow. The final scalar bound retains the division by ε required by the
source's normalized scalar expectation. -/
theorem IsAlmostSelfsimilar.isAlmostStatic_unit_of_good_time
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε Y C : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostStaticGoodTimeThreshold (Module.finrank ℝ E) Y C ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hgood : let θ := almostStaticGoodTimeCutoff C ε
      ∃ t ∈ Icc (T - 2 * θ) (T - θ),
        (∫ x, (T - t) * metricScalarAt (S.base.metric t) x
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤ C * θ) :
    IsAlmostStatic S K T ε 1 p := by
  let θ := almostStaticGoodTimeCutoff C ε
  have hθ := almostStaticGoodTimeCutoff_spec C hε.1
  have hδ := hsmall.trans (almostStaticGoodTimeThreshold_pos_le (Module.finrank ℝ E) Y C hε.1).2
  apply h.isAlmostStatic_unit_of_scalar_mean_le hS hK hg hflow ha hTb hδ hε.2
  obtain ⟨t, ht, hGt⟩ := hgood
  have hθone : θ ≤ 1 := by linarith only [hθ.2.2.1]
  have hinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ.1).mpr hθone
  have hεθ : θ ≤ ε := by linarith only [hθ.2.1, hε.1]
  have ht₁ : T - ε ∈ Icc (splittingStart T θ 1) (splittingEnd T θ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    exact ⟨sub_le_sub_left (hε.2.le.trans hinv) T, sub_le_sub_left hεθ T⟩
  have ht₂ : t ∈ Icc (splittingStart T θ 1) (splittingEnd T θ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    exact ⟨by linarith only [ht.1, hθ.2.2.1, hinv], ht.2⟩
  have horder : T - ε ≤ t := by linarith only [ht.1, hθ.2.1]
  have hm := h.integral_tau_scalar_le_add_epsilon hS hK hg ha hTb hflow hcarrier hθ.1
    (hsmall.trans (min_le_right _ _))
    (by simpa only [one_pow, SolutionOn.family_metric] using hanchor) ht₁ ht₂ horder
  simp only [SolutionOn.family_metric] at hm
  have hb := hm.trans (add_le_add hGt le_rfl)
  simp only [integral_const_mul, show T - (T - ε) = ε by ring] at hb
  have hf : (∫ x, metricScalarAt (S.base.metric (T - ε)) x
      ∂conjugateKernelMeasure S.base.metric K T p (T - ε)) ≤ ε := by
    nlinarith only [hb, hθ.2.2.2, hε.1]
  simpa only [splittingEnd, one_pow, mul_one] using hf

end RicciFlow.Bamler.Structure
