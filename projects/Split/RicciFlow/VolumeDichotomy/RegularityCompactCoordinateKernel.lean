/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateRadius

/-! # Compact approximation data for the actual comapped model kernel -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Choose the value scale before the spatial radius. All clauses of the compact
coordinate contract except joint smoothness hold for the original arbitrary test.
The error is exactly the peer `unitCoordinateError` against the original kernel. -/
theorem SingleHeatCoordinateTest.exists_compact_unit_error_data
    (hdim : Module.finrank ℝ E = 4) (κ : Kernel ℝ M) [IsMarkovKernel κ]
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ Ioo (-ε⁻¹) (-ε))
    {θ : ℝ} (hθ : 0 < θ) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹*Y (t/q) x
    ∃ m : ℝ, 0 < m ∧ ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∃ (U : Set ℝ) (C : Set M), IsOpen U ∧ Icc a b ⊆ U ∧ IsCompact C ∧
      let w := fun t x => regularityValueTruncation m (v t x)*
        regularitySpatialCutoff hn q χ R t x
      (∀ t ∈ U, ∀ x ∉ C, w t x = 0) ∧
      IntegrableOn (fun t => ∫ x, unitCoordinateError G (Icc a b) w t x ∂κ (t/q))
        (Icc a b) ∧
      (∫⁻ t in Icc a b, ENNReal.ofReal
        (∫ x, unitCoordinateError G (Icc a b) w t x ∂κ (t/q))) ≤ ENNReal.ofReal (ε+2*θ) := by
  intro q G v
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hband' : Icc a b ⊆ Icc (-ε⁻¹) (-ε) := fun t ht => Ioo_subset_Icc_self (hband ht)
  have hb : b < q := by
    have hh := (hband ⟨hab.le,le_rfl⟩).2
    linarith [hY.epsilon_pos]
  have htime (t : ℝ) (ht : t ∈ Icc a b) :
      t/q ∈ Icc (-ε⁻¹*r ^ 2) (-ε*r ^ 2) := by
    rw [show t/q = t*r ^ 2 by dsimp [q]; rw [div_inv_eq_mul]]
    exact ⟨mul_le_mul_of_nonneg_right (hband' ht).1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hband' ht).2 (sq_nonneg _)⟩
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) :=
    contMDiff_const.mul (hY.spatial_smooth _ (htime t ht))
  have hh (t : ℝ) (ht : t ∈ Icc a b) (x : M) := (((hY.unit_tests).1 t (hband' ht)).2 x).1
  let τ : Measure (Icc a b) := volume
  let k := κ.comap (fun t : Icc a b => t.val/q) (measurable_subtype_coe.div_const q)
  let : IsFiniteMeasure τ := ⟨by
    change (volume : Measure (Icc a b)) univ < ⊤
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  let μ := τ ⊗ₘ k
  have henergy := hY.unit_spacetime_gradient_integrable κ hab hband'
  obtain ⟨m,hm,hbounded,hbaseTime,hbaseBound⟩ :=
    hY.exists_bounded_unit_truncation κ hab hband' hθ
  obtain ⟨χ,Cχ,hχ,hCχ,hunit,hone,hzero,hd⟩ := exists_potential_cutoff_profile
  obtain ⟨R,hR,U,C,hU,hJU,hC,hzeroW,hcut,hcutBound⟩ :=
    exists_regularityCompactCoordinate_spatial_radius hn hdim hq hab hb hm hχ hCχ
      hunit hone hzero hd v hs hh μ henergy hθ
  let w := fun t x => regularityValueTruncation m (v t x)*
    regularitySpatialCutoff hn q χ R t x
  let base := fun t x => unitCoordinateError G (Icc a b)
    (fun s y => regularityValueTruncation m (v s y)) t x
  have hbase0 (t : ℝ) (x : M) : 0 ≤ base t x := by dsimp [base,unitCoordinateError]; positivity
  have hw0 (t : ℝ) (x : M) : 0 ≤ unitCoordinateError G (Icc a b) w t x := by
    dsimp [unitCoordinateError]; positivity
  obtain ⟨_,_,hbase⟩ := regularityCompactCoordinate_saturation_data hn hq hab hb hm
    v hs hh μ henergy
  have hcutTimeSubtype : Integrable (fun t : Icc a b =>
      ∫ x, unitCoordinateError G (Icc a b) w t.val x ∂k t) τ := by
    have hi := (Measure.integrable_compProd_iff hcut.aestronglyMeasurable).mp hcut |>.2
    change Integrable (fun t : Icc a b =>
      ∫ x, ‖unitCoordinateError G (Icc a b) w t.val x‖ ∂k t) τ at hi
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hw0 _ _)] using hi
  have hcutTime : IntegrableOn (fun t =>
      ∫ x, unitCoordinateError G (Icc a b) w t x ∂κ (t/q)) (Icc a b) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr hcutTimeSubtype
  have hbaseReal : (∫ t in Icc a b, ∫ x, base t x ∂κ (t/q)) ≤ ε+θ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hbaseTime
      (ae_of_all _ fun t => integral_nonneg (hbase0 t))] at hbaseBound
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hY.epsilon_pos])).mp hbaseBound
  have hcutReal : (∫ t in Icc a b,
      ∫ x, unitCoordinateError G (Icc a b) w t x ∂κ (t/q)) ≤
      (∫ t in Icc a b, ∫ x, base t x ∂κ (t/q))+θ := by
    rw [Measure.integral_compProd hcut,Measure.integral_compProd hbase] at hcutBound
    change (∫ t : Icc a b, ∫ x, unitCoordinateError G (Icc a b) w t.val x
      ∂κ (t.val/q) ∂τ) ≤
      (∫ t : Icc a b, ∫ x, base t.val x ∂κ (t.val/q) ∂τ)+θ at hcutBound
    dsimp only [τ] at hcutBound
    rw [integral_subtype measurableSet_Icc (fun t : ℝ =>
      ∫ x, unitCoordinateError G (Icc a b) w t x ∂κ (t/q)),
      integral_subtype measurableSet_Icc (fun t : ℝ =>
        ∫ x, base t x ∂κ (t/q))] at hcutBound
    exact hcutBound
  refine ⟨m,hm,χ,hχ,R,hR,U,C,hU,hJU,hC,hzeroW,hcutTime,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hcutTime
    (ae_of_all _ fun t => integral_nonneg (hw0 t))]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hcutReal,hbaseReal])

end RicciFlow.VolumeDichotomy
