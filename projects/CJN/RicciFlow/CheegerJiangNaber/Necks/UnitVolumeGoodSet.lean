/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.EntropyGoodSetFromComparison
import RicciFlow.CheegerJiangNaber.Necks.UniformUnitEntropy

/-! Uniform actual entropy-energy good sets from unit-ball noncollapse. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers
universe u

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Transfer an average of the actual entropy to its actual good set. Only
positive-time buffered measurability is used; entropy is not assigned at zero. -/
theorem smooth_energyGoodSet_mass_of_entropy_average
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {n k : ℕ} {δ : ℝ≥0} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    {η : ℝ} {p : M} {B Ccut Cerror a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry n k δ η p, HasAdmissibleNeckPackingBounds N B →
      N.radius ⟨p, N.base_mem⟩ ≤ 1 →
      ∀ A : LocalEntropySetup g p (δ : ℝ) Ccut,
        A.RegularOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) →
        (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
          (∫⁻ x in N.centers ∩ ball p (15 / 8),
            N.admissibleDyadicEnergy (A.entropy n Cerror) x
              ∂neckPackingMeasure k N.centers N.radius) ≤ ENNReal.ofReal (a * b) →
        MeasurableSet (N.energyGoodSet (A.entropy n Cerror) a) ∧
        neckPackingMeasure k N.centers N.radius
          ((N.centers ∩ ball p (15 / 8)) \
            N.energyGoodSet (A.entropy n Cerror) a) ≤
          ENNReal.ofReal b * neckPackingMeasure k N.centers N.radius
            (N.centers ∩ ball p (15 / 8)) ∧
        ENNReal.ofReal (1 - b) * neckPackingMeasure k N.centers N.radius
          (N.centers ∩ ball p (15 / 8)) ≤
          neckPackingMeasure k N.centers N.radius
            (N.energyGoodSet (A.entropy n Cerror) a) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hpack hbase A hregular havg
  let W := A.bufferedEntropy n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2)
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδsmallR : (δ : ℝ) ≤ 1 / 4 := by exact_mod_cast hδsmall
  have heq : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ y ∈ ball p 2,
      W t y = A.entropy n Cerror t y :=
    A.bufferedEntropy_eq_on_neck_buffer n Cerror hδR hδsmallR
  have hW : Measurable (Function.uncurry W) := hregular.measurable_bufferedEntropy
  have henergy : (∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy W x
      ∂neckPackingMeasure k N.centers N.radius) =
      ∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy (A.entropy n Cerror) x
        ∂neckPackingMeasure k N.centers N.radius := by
    apply setLIntegral_congr_fun (N.measurable_centers.inter isOpen_ball.measurableSet)
    intro x hx
    exact N.admissibleDyadicEnergy_congr_on_buffer heq hx.2
  rw [← henergy] at havg
  have hmass := hpack.energyGoodSet_mass_of_average hbase hW ha hb havg
  rw [N.energyGoodSet_congr_on_buffer heq a] at hmass
  exact hmass
end FixedSetup

/-- Unit-ball noncollapse and the open buffered analytic theorem yield the
actual measurable small-energy set retaining mass fraction 1-epsilon. The
setup is chosen after the neck. Splitting and distance bounds are not asserted. -/
theorem BufferedLocalEntropyVolumeComparisonTheorem.uniform_energyGoodSet_of_unit_volume
    {n : ℕ} {v : ℝ}
    (h : BufferedLocalEntropyVolumeComparisonTheorem.{u} n
      (v / (2 * Real.exp ((n - 1 : ℕ) : ℝ)))) (hn : 0 < n) (hv : 0 < v) :
    ∃ Cerror : ℝ, 0 < Cerror ∧
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
    ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) ≤ δ₀ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ k : ℕ, k ≤ n → ∀ η : ℝ, ∀ N : NeckGeometry n k δ η p,
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
        HasAdmissibleNeckPackingBounds N B →
        (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
        ∃ A : LocalEntropySetup g p (δ : ℝ) (entropyCutoffConstant n),
          A.RegularOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
          A.DissipatesOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
          MeasurableSet (N.energyGoodSet (A.entropy n Cerror) ε) ∧
          ENNReal.ofReal (1 - ε) * neckPackingMeasure k N.centers N.radius
            (N.centers ∩ ball p (15 / 8)) ≤
            neckPackingMeasure k N.centers N.radius
              (N.energyGoodSet (A.entropy n Cerror) ε) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨Cerror, hCerror, hmain⟩ := h.uniform_neck_average_of_unit_volume hn hv
  refine ⟨Cerror, hCerror, ?_⟩
  intro B hB ε hε
  obtain ⟨δ₀, hδ₀, hδ₀max, hbound⟩ := hmain B hB (ε * ε) (mul_pos hε hε)
  refine ⟨δ₀, hδ₀, hδ₀max, ?_⟩
  intro δ hδ hδmax M _ _ _ _ _ _ _ g hg p
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol k hkn η N hRic hpack hsmall
  obtain ⟨A, hreg, hdiss, havg⟩ :=
    hbound δ hδ hδmax M g hg p hvol k hkn η N hRic hpack hsmall
  have hδsmall : δ ≤ 1 / 4 := by exact_mod_cast hδmax.trans hδ₀max
  have hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1 := by
    exact_mod_cast (hsmall ⟨p, N.base_mem⟩).trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
  have hmass := smooth_energyGoodSet_mass_of_entropy_average g hg hδ hδsmall
    hε hε.le N hpack hbase A hreg havg
  exact ⟨A, hreg, hdiss, hmass.1, hmass.2.2⟩

end CheegerJiangNaber
