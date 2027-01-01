/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalizedVectorMetricNorm
import RicciFlow.Analysis.Sobolev.OpenFamilyForms

/-! # Native vector restriction commutes with metric transport -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Restriction preserves the actual tangent field across independent metric comparison bounds. -/
def nativeVectorMetricRestrictionContract (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] {CU : ℝ}
    (hbU : MetricUniformEquivalentOn (univ : Set U) (g.restrictOpen U) (h.restrictOpen U) CU) :
    Prop :=
  let Rg := (exists_unique_native_vector_open_L2_restriction g U).choose
  let Rh := (exists_unique_native_vector_open_L2_restriction h U).choose
  let F := vectorL2MetricEquiv g h hb
  let FU := vectorL2MetricEquiv (g.restrictOpen U) (h.restrictOpen U) hbU
  ∀ v : TensorL2 1 0 g, Rh (F v) = FU (Rg v)

open private orthogonal_vanishes_on_open from
  RicciFlow.Analysis.Integration.L2.VectorOpenRestriction in
open private ae_open from RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction in
open private scalarBack scalarBack_ae volume_le from
  RicciFlow.Analysis.Sobolev.MovingVectorL2Excess in
open private localized_metric_domination from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalizedVectorMetricNorm in
private lemma transport_restriction_zero (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (u : TensorL2 1 0 g)
    (hu : (exists_unique_native_vector_open_L2_restriction g U).choose u = 0) :
    (exists_unique_native_vector_open_L2_restriction h U).choose
      (vectorL2MetricEquiv g h hb u) = 0 := by
  let Rh := (exists_unique_native_vector_open_L2_restriction h U).choose
  let Rs := (exists_unique_scalar_open_L2_restriction h U).choose
  let Ng := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
  let F := vectorL2MetricEquiv g h hb
  have hbs := metricUniformEquivalentOn_symm hb
  let f := scalarBack h g hbs (Ng u)
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U → Ng u x = 0 := by
    apply orthogonal_vanishes_on_open g U u
    intro z
    have hp := (exists_unique_native_vector_open_L2_restriction g U).choose_spec.1.2.2.1 u z
    rw [hu, inner_zero_left] at hp
    exact hp.symm
  have hzh : ∀ᵐ x ∂riemannianVolumeMeasure I M h, x ∈ U → Ng u x = 0 :=
    (Measure.absolutelyContinuous_of_le_smul (volume_le g h hb)).ae_le hz
  have hf : ∀ᵐ x ∂riemannianVolumeMeasure I M h, x ∈ U → f x = 0 := by
    filter_upwards [scalarBack_ae h g hbs (Ng u), hzh] with x hx hz hxu
    exact hx.trans (hz hxu)
  have hRs : Rs f = 0 := by
    apply Lp.ext
    filter_upwards [(exists_unique_scalar_open_L2_restriction h U).choose_spec.1.1 f,
      ae_open h U _ hf, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I U (h.restrictOpen U))]
      with x hx hz hzero
    exact hx.trans ((hz x.property).trans hzero.symm)
  have hdom : ∀ᵐ x ∂riemannianVolumeMeasure I M h,
      Ng (vectorL2MetricEquiv h g hbs (F u)) x ≤ f x := by
    have he : vectorL2MetricEquiv h g hbs (F u) = u := by
      rw [vectorL2MetricEquiv_symm]
      exact F.symm_apply_apply u
    rw [he]
    filter_upwards [scalarBack_ae h g hbs (Ng u)] with x hx
    exact hx.symm.le
  have hloc : ∀ x ∈ U, ∀ z : TangentSpace I x, h.inner x z z ≤ C * g.inner x z z :=
    fun x _ z => (hb.2 x (mem_univ x) z).2
  have he := localized_metric_domination h g U hbs (zero_le_one.trans hb.1) hloc (F u) f hdom
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  calc
    ‖Rh (F u)‖ ≤ Real.sqrt C * ‖Rs f‖ := he.2
    _ = 0 := by rw [hRs, norm_zero, mul_zero]

open private l2_open_transport from RicciFlow.Analysis.Sobolev.OpenFamilyForms in
/-- Native vector restriction commutes with canonical transport of the original metric. -/
theorem native_vector_metric_restriction (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] {CU : ℝ}
    (hbU : MetricUniformEquivalentOn (univ : Set U) (g.restrictOpen U) (h.restrictOpen U) CU) :
    nativeVectorMetricRestrictionContract g h hb U hbU := by
  unfold nativeVectorMetricRestrictionContract
  intro Rg Rh F FU v
  let Lg := (exists_unique_native_vector_open_extension g U).choose
  let Lh := (exists_unique_native_vector_open_extension h U).choose
  have hRg := (exists_unique_native_vector_open_L2_restriction g U).choose_spec.1
  have hRh := (exists_unique_native_vector_open_L2_restriction h U).choose_spec.1
  have hz : Rg (v - Lg (Rg v)) = 0 := by rw [map_sub, hRg.2.2.2.1, sub_self]
  have ht := transport_restriction_zero g h hb U (v - Lg (Rg v)) hz
  have he : F (Lg (Rg v)) = Lh (FU (Rg v)) := l2_open_transport g h hb U hbU
    Lg (exists_unique_native_vector_open_extension g U).choose_spec.1.1
    Lh (exists_unique_native_vector_open_extension h U).choose_spec.1.1 (Rg v)
  change Rh (F (v - Lg (Rg v))) = 0 at ht
  rw [map_sub, map_sub, he, hRh.2.2.2.1] at ht
  exact sub_eq_zero.mp ht

end DifferentialGeometry.Integral.L2
end
