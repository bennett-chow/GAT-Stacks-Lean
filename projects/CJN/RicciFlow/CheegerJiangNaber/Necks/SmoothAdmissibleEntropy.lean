/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.SmoothEntropyAverages
import RicciFlow.CheegerJiangNaber.Necks.EnergyGoodSet

/-! The original source admissible-scale average with its dimensional coefficient. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The complete measure-theoretic estimate for the original admissible-scale
sum, with all geometric entropy hypotheses still explicit. The same actual
packing measure is used for both inner and outer averages. -/
theorem smooth_average_admissibleDyadicEnergy_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0} (hδ : δ ≤ 1 / 4)
    {η : ℝ} {p : M} {B ε : ℝ} (hB : 1 ≤ B) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      HasAdmissibleNeckPackingBounds N B →
      (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
      ∀ W : ℝ → M → ℝ, Measurable (Function.uncurry W) →
      (∀ x : N.centers, (x : M) ∈ ball p (31 / 16) →
        AntitoneOn (fun t => W t (x : M)) (Ioc 0 2)) →
      (∀ x : N.centers, (x : M) ∈ ball p (31 / 16) → ∃ L : ℝ,
        (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : M) ≤ L) ∧
        L - W 2 (x : M) ≤ ε) →
      (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
        (∫⁻ x in N.centers ∩ ball p (15 / 8),
          N.admissibleDyadicEnergy W x
            ∂neckPackingMeasure k N.centers N.radius) ≤
        ENNReal.ofReal (neckEntropyAverageConstant (Module.finrank ℝ E) * B ^ 4) *
          ENNReal.ofReal ε := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic h hsmall W hW hmono hbudget
  have hδ1 : δ ≤ 1 := hδ.trans (by exact_mod_cast (show (1 / 4 : ℝ) ≤ 1 by norm_num))
  exact (N.average_admissibleDyadicEnergy_le_truncated_sum W hδ).trans
    (smooth_average_dyadic_averages_le g hg hkn hδ1 hB N hRic h hsmall W hW hmono hbudget)

/-- A quantified entropy budget produces a measurable source-energy good set
with the prescribed retained packing fraction. No bi-Lipschitz or harmonic
splitting conclusion is included in this measure-theoretic reduction. -/
theorem smooth_energyGoodSet_mass
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0} (hδ : δ ≤ 1 / 4)
    {η : ℝ} {p : M} {B ε a b : ℝ} (hB : 1 ≤ B) (ha : 0 < a) (hb : 0 ≤ b)
    (hε : neckEntropyAverageConstant (Module.finrank ℝ E) * B ^ 4 * ε ≤ a * b) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      HasAdmissibleNeckPackingBounds N B →
      (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
      ∀ W : ℝ → M → ℝ, Measurable (Function.uncurry W) →
      (∀ x : N.centers, (x : M) ∈ ball p (31 / 16) →
        AntitoneOn (fun t => W t (x : M)) (Ioc 0 2)) →
      (∀ x : N.centers, (x : M) ∈ ball p (31 / 16) → ∃ L : ℝ,
        (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : M) ≤ L) ∧
        L - W 2 (x : M) ≤ ε) →
      MeasurableSet (N.energyGoodSet W a) ∧
      neckPackingMeasure k N.centers N.radius
        ((N.centers ∩ ball p (15 / 8)) \ N.energyGoodSet W a) ≤
          ENNReal.ofReal b * neckPackingMeasure k N.centers N.radius
            (N.centers ∩ ball p (15 / 8)) ∧
      ENNReal.ofReal (1 - b) * neckPackingMeasure k N.centers N.radius
        (N.centers ∩ ball p (15 / 8)) ≤
          neckPackingMeasure k N.centers N.radius (N.energyGoodSet W a) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic h hsmall W hW hmono hbudget
  have hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1 := by
    exact_mod_cast (show (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1 by
      linarith [hsmall ⟨p, N.base_mem⟩])
  apply h.energyGoodSet_mass_of_average hbase hW ha hb
  apply (smooth_average_admissibleDyadicEnergy_le g hg hkn hδ hB
    N hRic h hsmall W hW hmono hbudget).trans
  rw [← ENNReal.ofReal_mul (mul_nonneg (neckEntropyAverageConstant_pos _).le
    (by positivity : 0 ≤ B ^ 4))]
  exact ENNReal.ofReal_le_ofReal hε

end CheegerJiangNaber
