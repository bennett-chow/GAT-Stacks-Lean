/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationKernel
import RicciFlow.VolumeDichotomy.RegularityGradientMeasurableActual
import RicciFlow.VolumeDichotomy.RegularityGradientMeasurableIntegrability

/-! # Bounded value truncation for the original arbitrary single-coordinate test -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private instance finiteBandVolume (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized first gradient energy is genuinely integrable on the
finite time-band/kernel product measure, using only the original test. -/
theorem SingleHeatCoordinateTest.unit_spacetime_gradient_integrable
    (κ : Kernel ℝ M) (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t/q) x
    let k := κ.comap (fun t : Icc a b => t.val/q) (measurable_subtype_coe.div_const q)
    Integrable (fun z : Icc a b × M => normGradSqFun (G z.1.val) (v z.1.val) z.2)
      ((volume : Measure (Icc a b)) ⊗ₘ k) := by
  intro q G v k
  have htime (t : Icc a b) : t.val/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
    rw [show t.val/q = t.val*r^2 by dsimp [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right (hband t.property).1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hband t.property).2 (sq_nonneg _)⟩
  let : IsMarkovKernel k := ⟨fun t => hY.probability _ (htime t)⟩
  have he := hY.measurable_unit_gradient_energy hab.le hband
  obtain ⟨hdi, hdt⟩ := hY.unit_defect_integrability
  have ht : Integrable (fun t : Icc a b =>
      ∫ x, |normGradSqFun (G t.val) (v t.val) x - 1| ∂k t) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp (hdt.mono_set hband)
  exact (integrable_kernel_energy_of_defect volume k _
    he.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun t => hdi t.val (hband t.property)) ht).1

/-- The actual arbitrary tested coordinate admits a bounded value truncation
with an arbitrarily small additional iterated kernel error on every inner band.
All measurability and gradient-energy integrability follow from the test itself. -/
theorem SingleHeatCoordinateTest.exists_bounded_unit_truncation
    (κ : Kernel ℝ M)
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε))
    {θ : ℝ} (hθ : 0 < θ) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t/q) x
    ∃ m : ℝ, 0 < m ∧ (∀ t x, |regularityValueTruncation m (v t x)| ≤ m*(Real.pi/2)) ∧
      let err := fun t x =>
        |derivWithin (fun s => regularityValueTruncation m (v s x)) (Icc a b) t -
          laplacian (LeviCivita (G t)) (G t) (fun y => regularityValueTruncation m (v t y)) x| +
        |normGradSqFun (G t) (fun y => regularityValueTruncation m (v t y)) x - 1|
      IntegrableOn (fun t => ∫ x, err t x ∂κ (t/q)) (Icc a b) ∧
      (∫⁻ t in Icc a b, ENNReal.ofReal (∫ x, err t x ∂κ (t/q))) ≤ ENNReal.ofReal (ε+θ) := by
  intro q G v
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have htime (t : ℝ) (ht : t ∈ Icc a b) :
      t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
    rw [show t/q = t*r^2 by dsimp [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg _)⟩
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) :=
    contMDiff_const.mul (hY.spatial_smooth _ (htime t ht))
  have hh (t : ℝ) (ht : t ∈ Icc a b) (x : M) := (((hY.unit_tests).1 t (hband ht)).2 x).1
  let τ : Measure (Icc a b) := volume
  let k := κ.comap (fun t : Icc a b => t.val/q) (measurable_subtype_coe.div_const q)
  let : IsMarkovKernel k := ⟨fun t => hY.probability _ (htime t.val t.property)⟩
  have hu := measurable_heat_coordinate_on_band G (Icc a b) v hs hh
  have he := hY.measurable_unit_gradient_energy hab.le hband
  obtain ⟨hdi, hdt⟩ := hY.unit_defect_integrability
  have hdt' : Integrable (fun t : Icc a b =>
      ∫ x, |normGradSqFun (G t.val) (v t.val) x - 1| ∂k t) τ := by
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp (hdt.mono_set hband)
  obtain ⟨m, hm, hb, hi, hbudget⟩ := exists_regularityValueTruncation_kernel_error
    (fun t : Icc a b => t.val) G (Icc a b) (uniqueDiffOn_Icc hab)
    (measurable_subtype_coe measurableSet_Icc) v hs hh τ k (ae_of_all _ Subtype.property)
    hu.stronglyMeasurable.aestronglyMeasurable he.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun t => hdi t.val (hband t.property)) hdt' hθ
  refine ⟨m, hm, hb, ?_⟩
  intro err
  let E := fun t => ∫ x, err t x ∂κ (t/q)
  let D := fun t => ∫ x, |normGradSqFun (G t) (v t) x - 1| ∂κ (t/q)
  have he0 (t x) : 0 ≤ err t x := by dsimp [err]; positivity
  have hE0 (t : ℝ) : 0 ≤ E t := integral_nonneg (he0 t)
  have hnorm := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.2
  change Integrable (fun t : Icc a b => ∫ x, ‖err t.val x‖ ∂κ (t.val/q)) τ at hnorm
  have hEs : Integrable (fun t : Icc a b => E t.val) τ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (he0 _ _)] using hnorm
  have hEi : IntegrableOn E (Icc a b) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr hEs
  have hb' : (∫ t in Icc a b, E t) ≤ (∫ t in Icc a b, D t) + θ := by
    change (∫ t : Icc a b, E t.val ∂τ) ≤ (∫ t : Icc a b, D t.val ∂τ) + θ at hbudget
    simpa only [τ, integral_subtype measurableSet_Icc] using hbudget
  have hDb : (∫ t in Icc a b, D t) ≤ ε :=
    (setIntegral_mono_set hdt (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
      (ae_of_all _ hband)).trans (hY.unit_tests).2
  refine ⟨hEi, ?_⟩
  change (∫⁻ t in Icc a b, ENNReal.ofReal (E t)) ≤ ENNReal.ofReal (ε+θ)
  rw [← ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ hE0)]
  exact ENNReal.ofReal_le_ofReal (hb'.trans (add_le_add hDb (le_refl θ)))

end RicciFlow.VolumeDichotomy
