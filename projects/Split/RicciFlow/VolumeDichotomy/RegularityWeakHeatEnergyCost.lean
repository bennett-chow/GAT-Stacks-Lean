/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityLocalEnergyActual
import Mathlib.MeasureTheory.Integral.Prod

/-! # The ordinary integrable time cost of the actual normalized coordinate -/
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
/-- Finite iterated positive mass controls the ordinary integral of a nonnegative
measurable field. Keeping the product function explicit avoids unfolding the metric. -/
private theorem integrable_integral_of_nonnegative_lintegral
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (τ : Measure T) [SFinite τ] (σ : Measure X) [SFinite σ] (F : T × X → ℝ)
    (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hfin : (∫⁻ t, ∫⁻ x, ENNReal.ofReal (F (t, x)) ∂σ ∂τ) < ⊤) :
    Integrable (fun t => ∫ x, F (t, x) ∂σ) τ := by
  have hf : Integrable F (τ.prod σ) := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (μ := τ.prod σ) (f := F) (ae_of_all _ hn)).mpr ?_⟩
    exact (lintegral_prod (fun z => ENNReal.ofReal (F z))
      (ENNReal.measurable_ofReal.comp hm).aemeasurable).trans_lt hfin
  exact hf.integral_prod_left

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The fixed-volume integral of the squared gradient is an ordinary
integrable function of time on the entire compact subband. In particular
its restriction to any collection of disjoint open gaps uses one cost. -/
theorem SingleHeatCoordinateTest.integrableOn_compact_gradient_cost
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r c d : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε)) {K : Set M} (hK : IsCompact K) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹*Y (t/q) x
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
    IntegrableOn (fun t => ∫ x in K, normGradSqFun (G t) (u t) x ∂μ) (Icc c d) := by
  intro q G u μ
  let F := fun z : Icc c d × M => normGradSqFun (G z.1.val) (u z.1.val) z.2
  have hm : Measurable F := hY.measurable_unit_gradient_energy hcd.le hband
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr
  apply integrable_integral_of_nonnegative_lintegral (volume : Measure (Icc c d))
    (μ.restrict K) F hm
  · exact fun z => normGradSqFun_nonneg (G z.1.val) (u z.1.val) z.2
  · exact SingleHeatCoordinateTest.compact_gradient_energy_lt_top κ hmin p hY hcd hband hK

end RicciFlow.VolumeDichotomy
