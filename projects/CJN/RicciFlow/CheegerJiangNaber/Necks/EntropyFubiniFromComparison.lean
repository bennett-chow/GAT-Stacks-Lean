/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.SmoothEntropyBudget
import RicciFlow.CheegerJiangNaber.Necks.SmoothAdmissibleEntropy
import RicciFlow.CheegerJiangNaber.Necks.EntropyEnergyLocality
import RicciFlow.CheegerJiangNaber.Entropy.BufferIntrinsic

/-! The source dyadic energy estimate from one actual buffered entropy setup.
Its small positive-time budget is derived, not an additional input. -/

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

/-- In the small-radius branch, the actual original admissible-scale energy
has normalized average at most `C(n) B^4` times the derived comparison error.
The only analytic hypotheses are regularity, dissipation and the buffered
comparison for the same actual setup. No entropy budget or time-zero value is
assumed. The input `v` is the explicit curvature-scale noncollapse constant. -/
theorem smooth_average_entropyEnergy_of_buffered_comparison
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k ≤ Module.finrank ℝ E) {δ : ℝ≥0}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) {η : ℝ} {p : M}
    {v B Ccut Cerror ε : ℝ} (hv : 0 < v) (hB : 1 ≤ B)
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
        (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
          (∫⁻ x in N.centers ∩ ball p (15 / 8),
            N.admissibleDyadicEnergy (A.entropy (Module.finrank ℝ E) Cerror) x
              ∂neckPackingMeasure k N.centers N.radius) ≤
          ENNReal.ofReal (neckEntropyAverageConstant (Module.finrank ℝ E) * B ^ 4) *
            ENNReal.ofReal (neckEntropyComparisonError (Module.finrank ℝ E) v δ ε) := by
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
  have hinv : 4 ≤ (δ : ℝ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hδR).mpr
    linarith only [hδsmallR]
  have hT : (2 : ℝ) ≤ ((δ : ℝ)⁻¹) ^ 2 := by nlinarith only [hinv]
  have hbuffer {x : M} (hx : x ∈ ball p (31 / 16)) : x ∈ ball p 2 :=
    (show dist x p < 31 / 16 from hx).trans_le (by norm_num)
  have hmono (x : N.centers) (hx : (x : M) ∈ ball p (31 / 16)) :
      AntitoneOn (fun t => W t (x : M)) (Ioc 0 2) := by
    have hxp : (x : M) ∈ riemannianBallOf g p ((δ : ℝ)⁻¹ / 2) := by
      have he (y z : M) : edist y z = riemannianEDistOf g y z := rfl
      change riemannianEDistOf g p (x : M) < ENNReal.ofReal ((δ : ℝ)⁻¹ / 2)
      rw [← he, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hx.trans_le (by linarith only [hinv])
    intro a ha b hb hab
    dsimp only
    rw [heq a ha.1 ha.2 (x : M) (hbuffer hx), heq b hb.1 hb.2 (x : M) (hbuffer hx)]
    exact (hdiss (x : M) hxp).2.1 ⟨ha.1, ha.2.trans hT⟩ ⟨hb.1, hb.2.trans hT⟩ hab
  have hbudget (x : N.centers) (hx : (x : M) ∈ ball p (31 / 16)) : ∃ L : ℝ,
      (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : M) ≤ L) ∧
      L - W 2 (x : M) ≤ neckEntropyComparisonError n v δ ε := by
    have hs2 := (sq_le_sq₀ (N.radius x).coe_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 128)).mpr (hsmall x)
    obtain ⟨L, hL, hdrop⟩ := smooth_neck_entropy_budget g hg hδ hδsmall hv hvol N hRic A
      hcompare x hx (by nlinarith only [hs2])
    refine ⟨L, ?_, ?_⟩
    · intro t ht htfloor ht2
      rw [heq t ht ht2 (x : M) (hbuffer hx)]
      exact hL t ht htfloor ht2
    · rw [heq 2 (by norm_num) le_rfl (x : M) (hbuffer hx)]
      exact hdrop
  have hbound := smooth_average_admissibleDyadicEnergy_le g hg hkn hδsmall hB
    N hRic hpack hsmall W hW hmono hbudget
  have henergy : (∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy W x
      ∂neckPackingMeasure k N.centers N.radius) =
      ∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy (A.entropy n Cerror) x
        ∂neckPackingMeasure k N.centers N.radius := by
    apply setLIntegral_congr_fun (N.measurable_centers.inter isOpen_ball.measurableSet)
    intro x hx
    exact N.admissibleDyadicEnergy_congr_on_buffer heq hx.2
  rw [henergy] at hbound
  exact hbound

end CheegerJiangNaber
