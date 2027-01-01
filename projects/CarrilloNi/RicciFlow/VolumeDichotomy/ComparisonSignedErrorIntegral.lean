/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ComparisonErrorIntegral
import RicciFlow.VolumeDichotomy.ClosedDiagonalTransfer
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # The signed compact correction of the actual Gram defect

The source measure has mass one. A defect equal to one off the compact image
therefore has integral one plus its signed compact correction, transported by
the actual comparison metric and kernel density.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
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

/-- Exact real integral transfer, for signed compact errors as well as heat
errors. Compactness and continuity supply all integrability facts. -/
theorem compact_kernel_error_integral_eq
    (Φ : PartialDiffeomorph I I M N ∞)
    (q G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))]
    (e : N → ℝ) (he : Continuous e) (hout : ∀ y, y ∉ Φ '' C → e y = 0) :
    ∫ y, e y ∂(riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞)) =
      ∫ x in C, e (Φ x) * (ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x
        ∂riemannianVolumeMeasure I M q := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let J := riemannianVolumeDensity q G
  let w : M → ℝ := fun x => e (Φ x) * (ρ (Φ x) : ℝ) * J x
  have hΦ : ContinuousOn (Φ : M → N) C :=
    Φ.contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs)
  have hcont : ContinuousOn w C :=
    ((he.comp_continuousOn hΦ).mul
      ((NNReal.continuous_coe.comp hρ).comp_continuousOn hΦ)).mul
      (riemannianVolumeDensity_contMDiff q G).continuous.continuousOn
  have hw : IntegrableOn w C (riemannianVolumeMeasure I M q) :=
    hcont.integrableOn_compact hC
  have him : IsCompact (Φ '' C) := hC.image_of_continuousOn hΦ
  have hsupp : Function.support e ⊆ Φ '' C := by
    intro y hy
    by_contra h
    exact hy (hout y h)
  have hei : Integrable e ((riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞))) :=
    he.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact him hsupp)
  have hpos := compact_kernel_error_lintegral_eq Φ q G g U hUs hmetric hC.measurableSet hCU
    ρ hρ.measurable (fun y => ENNReal.ofReal (e y))
    (fun y hy => by rw [hout y hy]; exact ENNReal.ofReal_zero)
  have hneg := compact_kernel_error_lintegral_eq Φ q G g U hUs hmetric hC.measurableSet hCU
    ρ hρ.measurable (fun y => ENNReal.ofReal (-e y)) (fun y hy => by rw [hout y hy]; simp)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hei,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw]
  rw [hpos, hneg]
  congr 1 <;> congr 1 <;> apply lintegral_congr <;> intro x
  · change ENNReal.ofReal (e (Φ x)) * ↑(ρ (Φ x)) * ENNReal.ofReal (J x) = ENNReal.ofReal (w x)
    rw [show w x = J x * ((ρ (Φ x) : ℝ) * e (Φ x)) by dsimp [w]; ring,
      ENNReal.ofReal_mul (riemannianVolumeDensity_pos q G x).le,
      ENNReal.ofReal_mul (ρ (Φ x)).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    ring
  · change ENNReal.ofReal (-e (Φ x)) * ↑(ρ (Φ x)) * ENNReal.ofReal (J x) =
      ENNReal.ofReal (-w x)
    rw [show -w x = J x * ((ρ (Φ x) : ℝ) * -e (Φ x)) by dsimp [w]; ring,
      ENNReal.ofReal_mul (riemannianVolumeDensity_pos q G x).le,
      ENNReal.ofReal_mul (ρ (Φ x)).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    ring

/-- Exact mass-one baseline for the actual whole-space Gram defect. Only its
signed compact correction is compared in local density convergence. -/
theorem kernel_defect_integral_eq_one_add_actual_correction
    (Φ : PartialDiffeomorph I I M N ∞)
    (q G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))]
    (e : N → ℝ) (he : Continuous e) (hout : ∀ y, y ∉ Φ '' C → e y = 1) :
    ∫ y, e y ∂(riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞)) =
      1 + ∫ x in C, (e (Φ x) - 1) * (ρ (Φ x) : ℝ) * riemannianVolumeDensity q G x
        ∂riemannianVolumeMeasure I M q := by
  let μ := (riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞))
  have hc : Continuous (fun y => e y - 1) := he.sub continuous_const
  have him : IsCompact (Φ '' C) := hC.image_of_continuousOn
    (Φ.contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs))
  have hs : Function.support (fun y => e y - 1) ⊆ Φ '' C := by
    intro y hy
    by_contra h
    exact hy (by change e y - 1 = 0; rw [hout y h, sub_self])
  have hi : Integrable (fun y => e y - 1) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact him hs)
  have hei : Integrable e μ := by
    convert hi.add (integrable_const 1) using 1
    funext y
    change e y = (e y - 1) + 1
    ring
  have hbase : (∫ y, e y ∂μ) = 1 + ∫ y, e y - 1 ∂μ := by
    rw [integral_sub hei (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [hbase, compact_kernel_error_integral_eq Φ q G g U hUs hmetric hC hCU ρ hρ
    (fun y => e y - 1) hc (fun y hy => by
      rw [hout y hy, sub_self])]

end RicciFlow.VolumeDichotomy
