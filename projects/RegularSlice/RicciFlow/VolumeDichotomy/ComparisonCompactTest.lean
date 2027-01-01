/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ComparisonErrorIntegral
import RicciFlow.VolumeDichotomy.ClosedDiagonalTransfer
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Testing the actual closed kernel on arbitrary compact comparison images -/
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

/-- Change of variables for a nonnegative continuous weight restricted to
the compact image. This applies to the constant and the squared potential,
including on compacts whose boundary has positive measure. -/
theorem comparison_compact_test_integral
    (Φ : PartialDiffeomorph I I M N ∞)
    (R G : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (U : TopologicalSpace.Opens M) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      G.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w))
    {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : N → ℝ≥0) (hρ : Continuous ρ) (w : M → ℝ) (hw : ContinuousOn w C)
    (hw₀ : ∀ x, 0 ≤ w x) :
    (∫ y in Φ '' C, w (Φ.symm y) ∂(riemannianVolumeMeasure I N g).withDensity
      (fun y => (ρ y : ℝ≥0∞))) =
      ∫ x in C, w x * ((ρ (Φ x) : ℝ) * riemannianVolumeDensity R G x)
        ∂riemannianVolumeMeasure I M R := by
  classical
  have hinv (x : M) (hx : x ∈ C) : Φ.symm (Φ x) = x := Φ.left_inv (hUs (hCU hx))
  have hΦ := Φ.contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs)
  have him := hC.image_of_continuousOn hΦ
  have hc : ContinuousOn (fun y => w (Φ.symm y)) (Φ '' C) := by
    apply hw.comp (Φ.symm.contMDiffOn_toFun.continuousOn.mono
      (image_subset_iff.mpr (fun _ hx => Φ.map_source (hUs (hCU hx)))))
    rintro _ ⟨x,hx,rfl⟩
    exact (hinv x hx).symm ▸ hx
  let J := riemannianVolumeDensity R G
  have hc' : ContinuousOn (fun x => w x * ((ρ (Φ x) : ℝ) * J x)) C :=
    hw.mul (((NNReal.continuous_coe.comp hρ).comp_continuousOn hΦ).mul
      (riemannianVolumeDensity_contMDiff R G).continuous.continuousOn)
  have hpos (x : M) : 0 ≤ w x * ((ρ (Φ x) : ℝ) * J x) :=
    mul_nonneg (hw₀ x) (mul_nonneg (ρ (Φ x)).coe_nonneg (riemannianVolumeDensity_pos R G x).le)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun y => hw₀ (Φ.symm y)))
    (hc.aestronglyMeasurable him.measurableSet),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos)
      (hc'.aestronglyMeasurable hC.measurableSet)]
  congr 1
  let e := (Φ '' C).indicator (fun y => ENNReal.ofReal (w (Φ.symm y)))
  have he := compact_kernel_error_lintegral_eq Φ R G g U hUs hmetric hC.measurableSet hCU
    ρ hρ.measurable e (fun _ hy => indicator_of_notMem hy _)
  rw [show (∫⁻ y in Φ '' C, ENNReal.ofReal (w (Φ.symm y))
    ∂(riemannianVolumeMeasure I N g).withDensity (fun y => (ρ y : ℝ≥0∞))) = _ from
    (lintegral_indicator him.measurableSet _).symm, he]
  apply setLIntegral_congr_fun hC.measurableSet
  intro x hx
  simp only [e, indicator_of_mem (mem_image_of_mem Φ hx), hinv x hx]
  rw [ENNReal.ofReal_mul (hw₀ x), ENNReal.ofReal_mul (ρ (Φ x)).coe_nonneg,
    ENNReal.ofReal_coe_nnreal, mul_assoc]

end RicciFlow.VolumeDichotomy
