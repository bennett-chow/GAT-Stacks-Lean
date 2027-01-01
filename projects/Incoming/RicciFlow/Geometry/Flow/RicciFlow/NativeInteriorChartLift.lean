/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConservativeProduct

/-! # Interior lift of a prescribed chart gradient -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A single cutoff lift realizes both the scalar and its derivatives
on the smaller chart. Its bound is fixed before the interval and the data. -/
def nativeInteriorChartLiftContract (q : SmoothRiemannianMetric I M) : Prop :=
  ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
    closure O ⊆ Chart.chartTargetEuclid (I := I) β →
    ∀ (V : Set Eucl) (ho : IsOpen V) (hc : IsCompact (closure V))
      (hs : closure V ⊆ Chart.chartTargetEuclid (I := I) β), closure V ⊆ O →
      let Q := (chartRestrictionLp q β ho.measurableSet hc hs 2).comp (scalarH1ToL2 q)
      let P := fun i => scalarChartPartial q β ho hc hs i
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a < b →
        let τ := (volume : Measure ℝ).restrict (Icc a b)
        let σ := τ.prod (volume.restrict O)
        let σ₀ := τ.prod (volume.restrict V)
        ∀ (U : Lp ℝ 2 σ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
          (∀ i, HasProductWeakDerivative σ (Ioo a b ×ˢ O) (D i) U (some i)) →
          ∃ w : Lp (TensorH1Compl q 0 0) 2 τ,
            ‖w‖ ≤ C * (‖U‖ + ∑ i, ‖D i‖) ∧
            (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
              (Q.compLpL 2 τ w) =ᵐ[σ₀] U) ∧
            ∀ i, Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
              ((P i).compLpL 2 τ w) =ᵐ[σ₀] D i

open private product_spatial_jet_cutoff_lift restriction_of_native_chart_lift from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma lift_product_eq {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {τ : Measure ℝ} {ν ν' : Measure X} [SFinite ν]
    (Q : Y →L[ℝ] Lp ℝ 2 ν) (w : Lp Y 2 τ) (U : Lp ℝ 2 (τ.prod ν'))
    (he : ∀ᵐ r ∂τ, (Q (w r) : X → ℝ) =ᵐ[ν] fun y => U (r, y)) :
    Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (Q.compLpL 2 τ w) =ᵐ[τ.prod ν] U := by
  have htop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let B := Lp.uncurry ℝ htop (Q.compLpL 2 τ w)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable B).measurable (Lp.stronglyMeasurable U).measurable)).mpr
  filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) htop Q w, he] with r hr hh
  exact hr.trans hh

set_option maxHeartbeats 400000 in
-- The dependent H¹ lift and both product restrictions exceed the default together.
/-- Localize once before lifting. On the inner chart the scalar is unchanged,
so uniqueness identifies every weak derivative of that same lift. -/
theorem native_interior_chart_lift (q : SmoothRiemannianMetric I M) :
    nativeInteriorChartLiftContract q := by
  intro β O hO hOc hOs V ho hc hs hv Q P
  obtain ⟨_, χ, _, _, hχ, hχc, _, hχone, hχs⟩ :=
    Euclidean.exists_smooth_cutoff_with_neighborhood hc hO hv
  have h1 (y : Eucl) (hy : y ∈ V) : χ y = 1 :=
    hχone y (Metric.self_subset_cthickening _ (subset_closure hy))
  obtain ⟨C, hC, hlift⟩ := product_spatial_jet_cutoff_lift q β hO hOc hOs hχ hχc hχs
  refine ⟨C, hC, ?_⟩
  intro a b hab τ σ σ₀ U D hd
  obtain ⟨w, hw, hp, hn⟩ := hlift a b hab U D hd
  have hsub : V ⊆ O := subset_closure.trans hv
  have hm : (volume : Measure Eucl).restrict V ≤ volume.restrict O :=
    Measure.restrict_mono hsub le_rfl
  have hu : ∀ᵐ r ∂τ, (Q (w r) : Eucl → ℝ) =ᵐ[volume.restrict V] fun y => U (r, y) := by
    filter_upwards [hp] with r hr
    have he := restriction_of_native_chart_lift q β ho hc hs (w r) hr
    filter_upwards [he, ae_restrict_mem ho.measurableSet] with y hy hy'
    exact hy.trans (by rw [h1 y hy', one_mul])
  have htop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine ⟨w, hn, lift_product_eq Q w U hu, fun i => lift_product_eq (P i) w (D i) ?_⟩
  filter_upwards [hu, hw i, (Lp.memLp (D i)).prodMk_left htop] with r hh hwr hmr
  have hei := (DeGiorgi.HasWeakPartialDeriv.restrict ho hsub hwr).congr_ae
    hh.symm EventuallyEq.rfl
  exact (scalarChartPartial_hasWeakPartialDeriv q β ho hc hs (w r) i).ae_eq ho hei
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((hmr.mono_measure hm).locallyIntegrable (by norm_num))

end DifferentialGeometry.PDE.RicciFlow
end
