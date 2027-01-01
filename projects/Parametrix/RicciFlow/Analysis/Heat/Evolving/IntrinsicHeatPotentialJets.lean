/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicHeatPotentialClassical
import RicciFlow.Analysis.Heat.Evolving.IntrinsicOperatorContinuity
import RicciFlow.Geometry.Manifold.FiniteScalarIntegral

/-!
# Actual original spatial derivatives of heat potentials

Every original finite spatial derivative commutes with the actual original
pointwise time integral, with integrability derived from the given Cm continuity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private instance (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- The actual original coordinate derivatives of the actual heat potential
are integrals of the actual original coordinate derivatives, on a constructed
neighborhood of every compact original chart core. No input time derivative
or pointwise diagonal residual regularity is required. -/
theorem intrinsicHeatPotential_spatial_jets
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) {a z t : ℝ} (hKO : Icc a z ⊆ O) (ht : t ∈ Icc a z)
    (f : ℝ → IntrinsicScalarSpace q₀ m) (hf : ContinuousOn f (Icc a z))
    (A : CompactPreferredChartCore I M) :
    let V := intrinsicHeatPotential g d.coefficients d.domain d.radius N a t (fun r => f r)
    ∃ U : Set E, IsOpen U ∧ A.carrier ⊆ U ∧ U ⊆ (extChartAt I A.center).target ∧
      ContDiffOn ℝ m (fun y => V ((extChartAt I A.center).symm y)) U ∧
      ∀ q ≤ m, ∀ x ∈ U,
        IntervalIntegrable (fun r => iteratedFDeriv ℝ q
          (fun y => intrinsicNormalOperator g d.coefficients d.domain d.radius N r t
            (f r) ((extChartAt I A.center).symm y)) x) volume a t ∧
        iteratedFDeriv ℝ q (fun y => V ((extChartAt I A.center).symm y)) x =
          ∫ r in a..t, iteratedFDeriv ℝ q
            (fun y => intrinsicNormalOperator g d.coefficients d.domain d.radius N r t
              (f r) ((extChartAt I A.center).symm y)) x := by
  let H (r : ℝ) := intrinsicExtendedOperator q₀ e b g Q hO d N m (f r) (r, t)
  have hcont := continuousOn_intrinsicExtendedOperator_family q₀ e b g hO₀ hO hOO₀ hg Q
    d N m isCompact_Icc hKO (Icc a z) f hf
  have hcH : Continuous (fun r : Icc a t => H r.val) :=
    hcont.comp_continuous
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_subtype_val)
      (fun r => ⟨⟨⟨r.property.1, r.property.2.trans ht.2⟩, ht, r.property.2⟩,
        ⟨r.property.1, r.property.2.trans ht.2⟩⟩)
  have he (r : ℝ) (hrt : r < t) : (H r : M → ℝ) =
      intrinsicNormalOperator g d.coefficients d.domain d.radius N r t (f r) :=
    funext (intrinsicExtendedOperator_pos q₀ e b g Q hO d N m (f r) (hKO ht) hrt)
  have hval : (fun x => ∫ r : Icc a t, H r.val x) =
      intrinsicHeatPotential g d.coefficients d.domain d.radius N a t (fun r => f r) := by
    funext x
    rw [integral_subtype measurableSet_Icc (fun r => H r x), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with r hr hrt
    have hr' : r ∈ Ioc a t := by simpa only [uIoc_of_le ht.1] using hrt
    exact congrFun (he r (lt_of_le_of_ne hr'.2 hr)) x
  obtain ⟨U, hU, hAU, hUt, hreg, hj⟩ :=
    intrinsicScalarIntegral_chart_jets q₀ A m volume (fun r : Icc a t => H r.val) hcH
  have hchart : (fun y => ∫ r : Icc a t, H r.val ((extChartAt I A.center).symm y)) =
      fun y => intrinsicHeatPotential g d.coefficients d.domain d.radius N a t
        (fun r => f r) ((extChartAt I A.center).symm y) := by
    funext y
    exact congrFun hval _
  refine ⟨U, hU, hAU, hUt, hchart ▸ hreg, ?_⟩
  intro q hq x hx
  obtain ⟨hi, heq⟩ := hj q hq x hx
  let J (r : ℝ) := iteratedFDeriv ℝ q
    (fun y => H r ((extChartAt I A.center).symm y)) x
  have hiJ : IntervalIntegrable J volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr hi
  have heJ (r : ℝ) (hrt : r < t) : J r = iteratedFDeriv ℝ q
      (fun y => intrinsicNormalOperator g d.coefficients d.domain d.radius N r t
        (f r) ((extChartAt I A.center).symm y)) x := by
    dsimp only [J]
    rw [he r hrt]
  have hae : J =ᶠ[ae (volume.restrict (uIoc a t))] fun r => iteratedFDeriv ℝ q
      (fun y => intrinsicNormalOperator g d.coefficients d.domain d.radius N r t
        (f r) ((extChartAt I A.center).symm y)) x := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (volume.ae_ne t)] with r hr hn
    have hr' : r ∈ Ioc a t := by simpa only [uIoc_of_le ht.1] using hr
    exact heJ r (lt_of_le_of_ne hr'.2 hn)
  refine ⟨hiJ.congr_ae hae, ?_⟩
  rw [← hchart, heq, integral_subtype measurableSet_Icc J, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with r hr hrt
  have hr' : r ∈ Ioc a t := by simpa only [uIoc_of_le ht.1] using hrt
  exact heJ r (lt_of_le_of_ne hr'.2 hr)

end HeatParametrix
