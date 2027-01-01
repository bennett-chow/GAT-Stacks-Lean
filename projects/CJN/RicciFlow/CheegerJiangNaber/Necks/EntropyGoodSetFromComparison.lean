/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.EntropyFubiniFromComparison
import RicciFlow.CheegerJiangNaber.Necks.PackingConstantLower

/-! Mass of the actual entropy-energy good set from one buffered comparison. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The actual entropy sublevel set is measurable and retains the prescribed
fraction of packing mass. Its geometric splitting and distance estimates remain
separate obligations. The supplied comparison error is quantitative and explicit. -/
theorem smooth_energyGoodSet_mass_of_buffered_comparison
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) {η : ℝ} {p : M}
    {v B Ccut Cerror ε : ℝ} (hv : 0 < v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (herror : neckEntropyAverageConstant (Module.finrank ℝ E) * B ^ 4 *
      neckEntropyComparisonError (Module.finrank ℝ E) v δ ε ≤ a * b)
    (hvol : v * ((δ : ℝ)⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p (δ : ℝ)⁻¹)) :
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
      ∀ A : LocalEntropySetup g p (δ : ℝ) Ccut,
        A.RegularOnBuffer (Module.finrank ℝ E) Cerror ((δ : ℝ)⁻¹ / 2)
          (((δ : ℝ)⁻¹) ^ 2) →
        A.DissipatesOnBuffer (Module.finrank ℝ E) Cerror ((δ : ℝ)⁻¹ / 2)
          (((δ : ℝ)⁻¹) ^ 2) →
        A.ComparesVolumeAtTolerance (Module.finrank ℝ E) Cerror ε N.comparisonCurvature
          (4 * (δ : ℝ)) ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) →
        MeasurableSet (N.energyGoodSet (A.entropy (Module.finrank ℝ E) Cerror) a) ∧
        neckPackingMeasure k N.centers N.radius
          ((N.centers ∩ ball p (15 / 8)) \
            N.energyGoodSet (A.entropy (Module.finrank ℝ E) Cerror) a) ≤
          ENNReal.ofReal b * neckPackingMeasure k N.centers N.radius
            (N.centers ∩ ball p (15 / 8)) ∧
        ENNReal.ofReal (1 - b) * neckPackingMeasure k N.centers N.radius
          (N.centers ∩ ball p (15 / 8)) ≤
          neckPackingMeasure k N.centers N.radius
            (N.energyGoodSet (A.entropy (Module.finrank ℝ E) Cerror) a) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic hpack hsmall A hregular hdiss hcompare
  let n := Module.finrank ℝ E
  let W := A.bufferedEntropy n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2)
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδsmallR : (δ : ℝ) ≤ 1 / 4 := by exact_mod_cast hδsmall
  have heq : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ y ∈ ball p 2,
      W t y = A.entropy n Cerror t y :=
    A.bufferedEntropy_eq_on_neck_buffer n Cerror hδR hδsmallR
  have hW : Measurable (Function.uncurry W) := hregular.measurable_bufferedEntropy
  have hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1 := by
    have hh := (hsmall ⟨p, N.base_mem⟩).trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
    exact_mod_cast hh
  have hB : 1 ≤ B := hpack.one_le_of_base_radius_le hbase
  have havg := smooth_average_entropyEnergy_of_buffered_comparison g hg hkn hδ hδsmall
    hv hB hvol N hRic hpack hsmall A hregular hdiss hcompare
  have hC : 0 ≤ neckEntropyAverageConstant n * B ^ 4 := by
    exact mul_nonneg (neckEntropyAverageConstant_pos n).le (by positivity)
  have hbound := havg.trans (show
      ENNReal.ofReal (neckEntropyAverageConstant n * B ^ 4) *
        ENNReal.ofReal (neckEntropyComparisonError n v δ ε) ≤ ENNReal.ofReal (a * b) by
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal herror)
  have henergy : (∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy W x
      ∂neckPackingMeasure k N.centers N.radius) =
      ∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy (A.entropy n Cerror) x
        ∂neckPackingMeasure k N.centers N.radius := by
    apply setLIntegral_congr_fun (N.measurable_centers.inter isOpen_ball.measurableSet)
    intro x hx
    exact N.admissibleDyadicEnergy_congr_on_buffer heq hx.2
  rw [← henergy] at hbound
  have hmass := hpack.energyGoodSet_mass_of_average hbase hW ha hb hbound
  rw [N.energyGoodSet_congr_on_buffer heq a] at hmass
  exact hmass

end CheegerJiangNaber
