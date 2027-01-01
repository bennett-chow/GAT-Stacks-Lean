/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ComparisonSignedErrorIntegral

/-! # Compact mass of the actual pulled-back finite kernel density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The compact pulled-back density has mass at most one because the actual
closed-source kernel has mass one. No density normalization is assumed after
pullback. -/
theorem comparison_compact_kernel_density_mass_le_one
    (Φ : PartialDiffeomorph I I M N ∞)
    (q G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))] :
    (∫ x in C, (ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x
      ∂riemannianVolumeMeasure I M q) ≤ 1 := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let w : M → ℝ := fun x => (ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x
  have hΦ := Φ.contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs)
  have hw : IntegrableOn w C (riemannianVolumeMeasure I M q) :=
    (((NNReal.continuous_coe.comp hρ).comp_continuousOn hΦ).mul
      (riemannianVolumeDensity_contMDiff q G).continuous.continuousOn).integrableOn_compact hC
  let e : N → ℝ≥0∞ := (Φ '' C).indicator (fun _ => 1)
  have ht := compact_kernel_error_lintegral_eq Φ q G g U hUs hmetric hC.measurableSet hCU
    ρ hρ.measurable e (fun y hy => indicator_of_notMem hy _)
  have hr : (∫⁻ x in C, e (Φ x) * (ρ (Φ x) : ℝ≥0∞) *
      ENNReal.ofReal (riemannianVolumeDensity q G x) ∂riemannianVolumeMeasure I M q) =
      ENNReal.ofReal (∫ x in C, w x ∂riemannianVolumeMeasure I M q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hw (Eventually.of_forall fun x =>
      mul_nonneg (ρ (Φ x)).coe_nonneg (riemannianVolumeDensity_pos q G x).le)]
    apply setLIntegral_congr_fun hC.measurableSet
    intro x hx
    simp only [e, indicator_of_mem (mem_image_of_mem Φ hx), one_mul]
    dsimp only [w]
    rw [ENNReal.ofReal_mul (ρ (Φ x)).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hr] at ht
  have hm : ENNReal.ofReal (∫ x in C, w x ∂riemannianVolumeMeasure I M q) ≤ 1 := by
    rw [← ht]
    calc
      _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂(riemannianVolumeMeasure I N g).withDensity
          (fun y => (ρ y : ℝ≥0∞))  := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Φ '' C <;> simp [e, hy]
      _ = 1 := by simp
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hm)

end RicciFlow.VolumeDichotomy
