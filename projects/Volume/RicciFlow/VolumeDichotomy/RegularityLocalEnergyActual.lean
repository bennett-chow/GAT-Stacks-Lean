/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityLocalEnergyZero
import RicciFlow.VolumeDichotomy.RegularityLocalEnergyTonelli
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationUnit

/-! # Ordinary local gradient energy of the literal single heat coordinate -/
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private instance finiteLocalEnergyBand (a b : ℝ) :
    IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized test has finite iterated energy in its assigned kernel. -/
theorem SingleHeatCoordinateTest.unit_kernel_gradient_energy_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : Kernel ℝ M)
    {ε r a b : ℝ} {Y : ℝ → M → ℝ}
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t / q) x
    (∫⁻ t : Icc a b, ∫⁻ y, ENNReal.ofReal (normGradSqFun (G t.val) (v t.val) y)
      ∂κ (t.val / q) ∂volume) < ⊤ := by
  intro q G v
  let k := κ.comap (fun t : Icc a b => t.val / q)
    (measurable_subtype_coe.div_const q)
  have htime (t : Icc a b) : t.val / q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
    rw [show t.val / q = t.val*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
    exact ⟨by nlinarith [(hband t.property).1, sq_pos_of_pos hY.radius_pos],
      by nlinarith [(hband t.property).2, sq_pos_of_pos hY.radius_pos]⟩
  let : IsMarkovKernel k := ⟨fun t => hY.probability _ (htime t)⟩
  have hi : Integrable (fun z : Icc a b × M =>
      normGradSqFun (G z.1.val) (v z.1.val) z.2)
      ((volume : Measure (Icc a b)) ⊗ₘ k) :=
    SingleHeatCoordinateTest.unit_spacetime_gradient_integrable κ hY hab hband
  have he : Measurable (fun z : Icc a b × M =>
      normGradSqFun (G z.1.val) (v z.1.val) z.2) :=
    hY.measurable_unit_gradient_energy hab.le hband
  exact kernel_nonnegative_energy_lintegral_lt_top volume k _ he hi
    (fun z => normGradSqFun_nonneg (G z.1.val) (v z.1.val) z.2)

/-- The actual test has finite ordinary local gradient energy on every compact
strict-past inner band. The weighted energy is derived from its Gram defect,
not assumed. The same assigned kernels occur in both the test and minimality. -/
theorem SingleHeatCoordinateTest.compact_gradient_energy_lt_top
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r a b : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε))
    {C : Set M} (hC : IsCompact C) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t / q) x
    (∫⁻ t : Icc a b, ∫⁻ y in C, ENNReal.ofReal (normGradSqFun (G t.val) (v t.val) y)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0) ∂volume) < ⊤ := by
  intro q G v
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hb : b < 0 := lt_of_le_of_lt (hband ⟨hab.le, le_rfl⟩).2
    (neg_neg_of_pos hY.epsilon_pos)
  exact canonical_zero_pole_compact_gradient_energy_lt_top hn
    (fun p t => κ p t) hmin hq hb p hC volume v
    (SingleHeatCoordinateTest.unit_kernel_gradient_energy_lt_top (κ p) hY hab hband)

end RicciFlow.VolumeDichotomy
