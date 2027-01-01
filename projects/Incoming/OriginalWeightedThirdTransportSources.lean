/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import OriginalNativeScalarThirdSources
import RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport
import RicciFlow.Analysis.Sobolev.NativeScalarThirdDerivative
import RicciFlow.Analysis.Sobolev.FirstOrderSpatialSource
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedSpatialHessian
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalFirstOrderSystem
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalLocalizedJets
import RicciFlow.Analysis.Sobolev.CoordinateH1Localization
import RicciFlow.Analysis.Sobolev.ReferenceChartForcing
import RicciFlow.Analysis.Sobolev.ScalarChartDirectional
import RicciFlow.Analysis.Sobolev.CoordinateH1MetricTransport
import RicciFlow.Analysis.Sobolev.MovingFrameForcingCoefficients
import RicciFlow.Analysis.Sobolev.CompletedFrameForcing
import RicciFlow.Analysis.Sobolev.ScalarH1Directional
import RicciFlow.Analysis.Sobolev.LocalFrameForcing
import RicciFlow.Analysis.Sobolev.CompactFrameForcing
import RicciFlow.Geometry.Manifold.CompactChartFrame
import RicciFlow.Analysis.Sobolev.CompactVectorForcingLeibniz
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateInterior
import RicciFlow.Analysis.Sobolev.NativeCompactCoordinateCoframe
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarInteriorRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarSpacetime
import RicciFlow.Analysis.Sobolev.NativeScalarChartGreen
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace MovingForcingConsumers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open private canonicalContractionApplication from OriginalInverseMassContractionSources
open private canonicalGeneratorForcingApplication from OriginalGeneratorForcingSources

open private canonicalChartGreenApplication from OriginalChartGreenSources

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open private canonicalScalarChartSpacetimeApplication from OriginalScalarChartSources

open private canonicalScalarNormalizedChartApplication from OriginalNormalizedChartSources

open private canonicalScalarInteriorApplication from OriginalScalarInteriorSources

open private originalCarrierCoframes from OriginalCoordinateCoframeSources

open private originalCarrierForcingLeibniz from OriginalForcingLeibnizSources

open private originalCarrierCompactFrames from OriginalCompactCoordinateFrameSources

open private originalCarrierFrameForcing from OriginalFrameForcingSources

open private originalCarrierLocalForcing from OriginalLocalFrameForcingSources

open private originalCarrierScalarDirectional from OriginalScalarDirectionalSources

open private originalCarrierCompletedForcing from OriginalCompletedFrameForcingSources

open private originalCarrierMovingCoefficients from OriginalMovingFrameCoefficientSources

open private canonicalCoordinateTransport from OriginalCoordinateMetricTransportSources

open private originalCarrierChartDirectional from OriginalChartDirectionalSources

open private originalCarrierReferenceForcing from OriginalReferenceChartForcingSources

open private originalCarrierCoordinateLocalization from OriginalCoordinateLocalizationSources

open private canonicalSpatialHessianApplication from OriginalCanonicalSpatialHessianSources

open private canonicalFirstOrderSpatialSourceApplication from OriginalFirstOrderSpatialSourceSources
open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

open private originalCarrierWeightedInterior from OriginalWeightedMetricInteriorSources

open private originalCarrierWeightedSpatialBootstrap from OriginalWeightedSpatialBootstrapSources
open private canonical_slab_nonempty from OriginalCanonicalSpatialHessianSources
open private smallerLp smallerLp_coeFn product_weak_derivative_congr
  productJetNormSq_nonneg from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

open private canonicalNativeScalarThirdApplication from OriginalNativeScalarThirdSources
open private chart_product_slices uncurry_clm_norm from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private scalarLpMultiplier scalarLpMultiplier_coeFn smallerLp_norm
  product_weak_derivative_of_slice product_weak_derivative_restrict product_weak_jet_restrict
  inner_product_measure coefficient_jet_bounded_on_cylinder product_measure_ae_interior from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private density_chart_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet

private lemma same_chart_weighted_jet (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {c T a b : ℝ}
    (h0a : 0 ≤ a) (hbT : b ≤ T) (α : M)
    {Ω : Set Eucl} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α) :
    let ν := timeMeasure T
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω)
    let Q := (chartRestrictionLp q α hΩ.measurableSet hΩc hΩs 2).comp (scalarH1ToL2 q)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let w := fun p : ℝ × Eucl => riemannianVolumeDensity q (g (c - p.1)) (κ p.2)
    ∀ v : timeL2 (TensorH1Compl q 0 0) T,
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      ∀ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
        MemLp w ∞ μ₀ →
        (∀ᵐ r ∂volume.restrict (Icc a b),
          chartRestrictionLp q α hΩ.measurableSet hΩc hΩs 2
            (scalarH1ToL2 q (v r)) =ᵐ[volume.restrict Ω] fun y =>
              riemannianVolumeDensity (g (c - r)) q (κ y) * J [] (r, y)) →
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω) (J []) J →
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω) (fun p => w p * U p) J := by
  intro ν μ₀ Q κ w v U J hb hn hJ
  have ht : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl
  have hle : μ₀ ≤ ν.prod (volume.restrict Ω) := Measure.prod_mono ht le_rfl
  let U₀ := smallerLp hle U
  have hU₀ : U₀ =ᵐ[μ₀] U := smallerLp_coeFn hle U
  let W := scalarLpMultiplier hb U₀
  have hW : W =ᵐ[μ₀] fun p => w p * U p := by
    filter_upwards [scalarLpMultiplier_coeFn hb U₀, hU₀] with p hp hu
    exact hp.trans (congrArg (fun z => w p * z) hu)
  have hU := (chart_product_slices q α hΩ hΩc hΩs v).1
  have he : W = J [] := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable W).measurable
        (Lp.stronglyMeasurable (J [])).measurable)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hW, ae_mono ht hU, hn] with r hw hu hj
    have hc := chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc hΩs 2
      (scalarH1ToL2 q (v r))
    filter_upwards [hw, hu, hc, hj] with y hwy huy hcy hjy
    calc
      W (r, y) = w (r, y) * U (r, y) := hwy
      _ = w (r, y) * (riemannianVolumeDensity (g (c - r)) q (κ y) * J [] (r, y)) :=
        congrArg (fun z => w (r, y) * z) (huy.trans (hcy.symm.trans hjy))
      _ = J [] (r, y) := by
        dsimp only [w]
        rw [← mul_assoc, riemannianVolumeDensity_mul_swap, one_mul]
  rw [he] at hW
  exact ⟨hW, hJ.2⟩

set_option maxHeartbeats 800000 in
-- Retained completed 200000/400000-limit failures in consumer-v01/v02.
private lemma weighted_native_third (q : SmoothRiemannianMetric I M)
    {T a b s t : ℝ} (h0a : 0 ≤ a) (hbT : b ≤ T) (has : a < s) (htb : t < b)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {O₁ O₂ : Set Eucl} (hO₁O : closure O₁ ⊆ O)
    (hO₂ : IsOpen O₂) (hO₂O₁ : closure O₂ ⊆ O₁)
    {S : Set ℝ} (hS : IsOpen S) (habS : Icc a b ⊆ S)
    (w : ℝ × Eucl → ℝ) (hw : ContDiffOn ℝ ∞ w (S ×ˢ O)) :
    let ν := timeMeasure T
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
    let μ₁ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₁)
    let μ₂ := (volume.restrict (Icc s t)).prod ((volume : Measure Eucl).restrict O₂)
    let Q := (chartRestrictionLp q α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 q)
    let P := fun i => scalarChartPartial q α hO hOc hOs i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : timeL2 (TensorH1Compl q 0 0) T,
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P i).compLpL 2 ν v)
      ∀ (Dt : Lp ℝ 2 μ₁) (Hn : Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁)
        (Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂)
        (Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂)
        (J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀)
        (K : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀),
        HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁) Dt (fun p => U p) none →
        (∀ i j, HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁)
          (Hn i j) (fun p => DU i p) (some j)) →
        (∀ i j k, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
          (Third i j k) (fun p => Hn i j p) (some k)) →
        (∀ i, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
          (Mixed i) (fun p => DU i p) none) →
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ O) (fun p => w p * U p) J →
        (∀ i j, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ O)
          (K i j) (J [some i]) (some j)) →
        ∃ QT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
        ∃ RT : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
          ((∑ i, ∑ j, ∑ k, ‖QT i j k‖ ^ 2) + ∑ i, ‖RT i‖ ^ 2) ≤
            C * (‖v‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hn i j‖ ^ 2) +
              (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2) ∧
          (∀ i j k, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
            (QT i j k) (fun p => K i j p) (some k)) ∧
          (∀ i, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
            (RT i) (fun p => J [some i] p) none) ∧
          ∀ i, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
            (RT i) (fun p => J [none] p) (some i) := by
  classical
  intro ν μ₀ μ₁ μ₂ Q P
  have ht : Icc s t ⊆ Icc a b := Icc_subset_Icc has.le htb.le
  have hx₁ : O₂ ⊆ O₁ := subset_closure.trans hO₂O₁
  have hx₀ : O₂ ⊆ O := hx₁.trans (subset_closure.trans hO₁O)
  have hO₂O : closure O₂ ⊆ O := hO₂O₁.trans (subset_closure.trans hO₁O)
  have hO₂c : IsCompact (closure O₂) :=
    hOc.of_isClosed_subset isClosed_closure (hO₂O.trans subset_closure)
  have hbound := coefficient_jet_bounded_on_cylinder hO₂.measurableSet hO₂c
    (hS.prod hO) (Set.prod_mono (ht.trans habS) hO₂O) hw
  choose Cw hCw hweighted using weighted_third_derivative_transport μ₂
    (Ioo s t ×ˢ O₂) (isOpen_Ioo.prod hO₂) (product_measure_ae_interior hO₂.measurableSet)
    w (hw.mono (Set.prod_mono (Ioo_subset_Icc_self.trans (ht.trans habS)) hx₀))
    (fun z _ => hbound z)
  let Cg := 1 + ‖Q‖ ^ 2 + ∑ i, ‖P i‖ ^ 2
  have hsum : 0 ≤ ∑ i, ‖P i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  refine ⟨Cw * Cg, mul_nonneg hCw hCg, ?_⟩
  intro v U DU Dt Hn Third Mixed J K hDt hH hT hM hJ hK
  have htime : volume.restrict (Icc s t) ≤ ν :=
    Measure.restrict_mono (ht.trans (Icc_subset_Icc h0a hbT)) le_rfl
  have hle : μ₂ ≤ ν.prod (volume.restrict O) :=
    Measure.prod_mono htime (Measure.restrict_mono hx₀ le_rfl)
  have hle₀ : μ₂ ≤ μ₀ := Measure.prod_mono (Measure.restrict_mono ht le_rfl)
    (Measure.restrict_mono hx₀ le_rfl)
  have hle₁ : μ₂ ≤ μ₁ := Measure.prod_mono (Measure.restrict_mono ht le_rfl)
    (Measure.restrict_mono hx₁ le_rfl)
  have he₀ : μ₂ = μ₀.restrict (Icc s t ×ˢ O₂) := inner_product_measure ht hx₀
  have he₁ : μ₂ = μ₁.restrict (Icc s t ×ˢ O₂) := inner_product_measure ht hx₁
  have htimeO : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo has.le htb.le
  have hsub₀ := Set.prod_mono htimeO hx₀
  have hsub₁ := Set.prod_mono htimeO hx₁
  have hsubK : Ioo s t ×ˢ O₂ ⊆ Icc s t ×ˢ O₂ :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  let U₂ := smallerLp hle U
  let DU₂ := fun i => smallerLp hle (DU i)
  let Dt₂ := smallerLp hle₁ Dt
  let H₂ := fun i j => smallerLp hle₁ (Hn i j)
  let J₂ := fun z => smallerLp hle₀ (J z)
  let K₂ := fun i j => smallerLp hle₀ (K i j)
  have hU₂ : U₂ =ᵐ[μ₂] U := smallerLp_coeFn hle U
  have hDU₂ (i) : DU₂ i =ᵐ[μ₂] DU i := smallerLp_coeFn hle (DU i)
  have hD₂ (i) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂) (DU₂ i) U₂ (some i) := by
    apply product_weak_derivative_of_slice
    have hpart := (chart_product_slices q α hO hOc hOs v).2.2
    filter_upwards [ae_mono htime hpart, Measure.ae_ae_of_ae_prod hU₂,
      Measure.ae_ae_of_ae_prod (hDU₂ i)] with r hr hu hd
    exact ((hr i).restrict hO₂ hx₀).congr_ae
      (EventuallyEq.symm hu) (EventuallyEq.symm hd)
  have hDt₂ : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂) Dt₂ U₂ none := by
    have hh := product_weak_derivative_restrict hsub₁ hsubK hDt
    rw [← he₁] at hh
    exact product_weak_derivative_congr hh hU₂.symm (smallerLp_coeFn hle₁ Dt).symm
  have hH₂ (i j) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
      (H₂ i j) (DU₂ i) (some j) := by
    have hh := product_weak_derivative_restrict hsub₁ hsubK (hH i j)
    rw [← he₁] at hh
    exact product_weak_derivative_congr hh (hDU₂ i).symm
      (smallerLp_coeFn hle₁ (Hn i j)).symm
  have hT₂ (i j k) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
      (Third i j k) (H₂ i j) (some k) :=
    product_weak_derivative_congr (hT i j k) (smallerLp_coeFn hle₁ (Hn i j)).symm
      EventuallyEq.rfl
  have hM₂ (i) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂) (Mixed i) (DU₂ i) none :=
    product_weak_derivative_congr (hM i) (hDU₂ i).symm EventuallyEq.rfl
  have hJ₂ : HasProductWeakJet 1 μ₂ (Ioo s t ×ˢ O₂) (fun p => w p * U₂ p) J₂ := by
    have hh := product_weak_jet_restrict hle₀ he₀ hsub₀ hsubK hJ
    refine ⟨hh.1.trans ?_, hh.2⟩
    exact hU₂.symm.mono fun p hp => congrArg (fun z => w p * z) hp
  have hK₂ (i j) : HasProductWeakDerivative μ₂ (Ioo s t ×ˢ O₂)
      (K₂ i j) (J₂ [some i]) (some j) := by
    have hh := product_weak_derivative_restrict hsub₀ hsubK (hK i j)
    rw [← he₀] at hh
    exact product_weak_derivative_congr hh (smallerLp_coeFn hle₀ (J [some i])).symm
      (smallerLp_coeFn hle₀ (K i j)).symm
  choose QT RT hn hQT hRT hRT' using hweighted U₂ Dt₂ DU₂ H₂ Third Mixed J₂ K₂
    hD₂ hDt₂ hH₂ hT₂ hM₂ hJ₂ hK₂
  refine ⟨QT, RT, ?_, fun i j k => product_weak_derivative_congr (hQT i j k)
    (smallerLp_coeFn hle₀ (K i j)) EventuallyEq.rfl,
    fun i => product_weak_derivative_congr (hRT i)
      (smallerLp_coeFn hle₀ (J [some i])) EventuallyEq.rfl,
    fun i => product_weak_derivative_congr (hRT' i)
      (smallerLp_coeFn hle₀ (J [none])) EventuallyEq.rfl⟩
  have hUn : ‖U₂‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖v‖ ^ 2 := by
    have hn := (smallerLp_norm hle U).trans (uncurry_clm_norm Q v)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg U₂) hn 2
  have hDn : (∑ i, ‖DU₂ i‖ ^ 2) ≤ (∑ i, ‖P i‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hn := (smallerLp_norm hle (DU i)).trans (uncurry_clm_norm (P i) v)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (DU₂ i)) hn 2
  have hDtn : ‖Dt₂‖ ^ 2 ≤ ‖Dt‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁ Dt) 2
  have hHn : (∑ i, ∑ j, ‖H₂ i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖Hn i j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁ (Hn i j)) 2
  let B := ‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hn i j‖ ^ 2) +
    (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2
  have hB : 0 ≤ B := add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hinput : ‖U₂‖ ^ 2 + ‖Dt₂‖ ^ 2 + (∑ i, ‖DU₂ i‖ ^ 2) +
      (∑ i, ∑ j, ‖H₂ i j‖ ^ 2) + (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) +
      (∑ i, ‖Mixed i‖ ^ 2) ≤ Cg * (‖v‖ ^ 2 + B) := by
    dsimp only [Cg, B]
    nlinarith only [hUn, hDn, hDtn, hHn, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖Q‖) hB, mul_nonneg hsum hB]
  exact (hn.trans (mul_le_mul_of_nonneg_left hinput hCw)).trans_eq (by dsimp only [B]; ring)

set_option maxHeartbeats 400000 in
-- Retained default-limit failure for the dependent data predicate in consumer-v05.
/-- The same canonical data, now with higher derivatives of the canonical component itself. -/
private def canonicalWeightedThirdApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun t => (S.family.metric t).restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
      (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ) (h0a : 0 < a), a < b → ∀ hbT : b < T,
    ∀ (Ω₀ : Set Eucl) (hΩ₀ : IsOpen Ω₀), ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let hΩ₀c : IsCompact (closure Ω₀) :=
      hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
    let hΩ₀s : closure Ω₀ ⊆ Chart.chartTargetEuclid (I := I) α :=
      hΩ₀Ω.trans (subset_closure.trans hΩs)
    let W := (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' Ω₀
    let ξs := fun j => (⟨ξ j, hξ j⟩ : C^∞⟮I, V.val; ℝ⟯)
    ∀ (s t : ℝ), a < s → s < t → t < b →
    ∀ (Ω₁ Ω₂ : Set Eucl), IsOpen Ω₁ → closure Ω₁ ⊆ Ω₀ →
      IsOpen Ω₂ → closure Ω₂ ⊆ Ω₁ →
    let μ₁ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₁)
    let μ₂ := (volume.restrict (Icc s t)).prod ((volume : Measure Eucl).restrict Ω₂)
    ∃ hf : Geometry.compactChartFrameContract (I := I) α η,
    ∃ Γ A : Fin (Module.finrank ℝ E) → ℝ →
      compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ i t x, (Γ i t).val x =
        Pro.MovingMass.vecCoefficient (g t) qV x (gradFun qV (ξ i) x)) ∧
      (∀ i t x, (A i t).val x = -vectorReconstructionAt x
        (Geometry.Connection.rawTensorConnLap (g t) 1 0
          (fun y => (compactTangentTensorEquiv (g t) (Γ i t)).toSection y) x) +
        ricciSharp (g t) x ((Γ i t).val x) +
          metricScalarAt (g t) x • (Γ i t).val x) ∧
    ∃ hm : ∀ i, movingFrameForcingCoefficientContract g D (Γ i) (A i) hf.choose ξs W,
      let aa := fun i t => ((hm i).choose t).choose.choose.choose
      let bb := fun i t => ((hm i).choose t).choose.choose.choose_spec.choose
      ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
        (hb : ∀ i x,
          Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
      ∃ J : Fin (Module.finrank ℝ E) →
        List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ∃ v : Fin (Module.finrank ℝ E) → timeL2 (TensorH1Compl qV 0 0) T,
      ∃ f : Fin (Module.finrank ℝ E) →
        timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T,
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      let ν := timeMeasure T
      let μ := (volume : Measure Eucl).restrict Ω₀
      let R := chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
      let hle : μ₀ ≤ ν.prod μ :=
        Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl) le_rfl
      let F := fun i => smallerLp hle
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν (f i)))
      ∃ G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      ∃ Hn : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁,
      ∃ Dt : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁,
      ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ Mixed : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ QT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
      ∃ RT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
        (∑ i, (productJetNormSq 1 (J i) + ‖v i‖ ^ 2 + ‖f i‖ ^ 2 +
          (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) + (∑ l, ‖G i l‖ ^ 2) +
          (‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
            (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2))) +
          (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) + ∑ j, ‖RT i j‖ ^ 2)) ≤ N ∧
        ∀ i,
          (((∀ l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀) (G i l) (F i) (some l) ∧
            (G i l =ᵐ[μ₀] fun p =>
              (∑ j, ((aa i (c - p.1) j).val (κ p.2) * J j [some l] p +
                coefficientJet (fun z => (aa i (c - z.1) j).val (κ z.2)) [some l] p *
                  J j [] p)) +
                ∑ j, ∑ k, ((bb i (c - p.1) j k).val (κ p.2) * Hess j k l p +
                  coefficientJet (fun z => (bb i (c - z.1) j k).val (κ z.2)) [some l] p *
                    J j [some k] p))) ∧
          (∀ j l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀)
            (Hess i j l) (J i [some j]) (some l)) ∧
          HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (J i []) (J i) ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            (fun y => J i [] (r, y)) =ᵐ[volume.restrict Ω₀]
              fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
                (hc.choose V Z (pt r)) (κ y)) ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            MemWkp 2 2 (fun y => J i [] (r, y)) Ω₀) ∧
          nativeScalarSpacetimeTesting qV (fun r => g (c - r)) hT (v i) (f i) ∧
          (∀ᵐ r ∂volume.restrict (Icc a b),
            chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
              (scalarH1ToL2 qV (v i r)) =ᵐ[volume.restrict Ω₀] fun y =>
                riemannianVolumeDensity (g (c - r)) qV (κ y) * J i [] (r, y)) ∧
          ∀ᵐ r ∂volume.restrict (Icc a b),
            chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2 (f i r)
              =ᵐ[volume.restrict Ω₀] fun y =>
                (∑ j, J j [] (r, y) * (aa i (c - r) j).val (κ y)) +
                  ∑ j, ∑ l, J j [some l] (r, y) * (bb i (c - r) j l).val (κ y)) ∧
          let Q := R.comp (scalarH1ToL2 qV)
          let P := fun j => scalarChartPartial qV α hΩ₀ hΩ₀c hΩ₀s j
          let Wn := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i))
          let Dn := fun j => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            ((P j).compLpL 2 ν (v i))
          (∀ j l, HasProductWeakDerivative μ₁ (Ioo a b ×ˢ Ω₁)
            (Hn i j l) (fun p => Dn j p) (some l)) ∧
          HasProductWeakDerivative μ₁ (Ioo a b ×ˢ Ω₁) (Dt i) (fun p => Wn p) none ∧
          (∀ j l m, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
            (Third i j l m) (fun p => Hn i j l p) (some m)) ∧
          (∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
            (Mixed i j) (fun p => Dn j p) none) ∧
          ∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
            (Mixed i j) (fun p => Dt i p) (some j)) ∧
          (∀ j l m, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
            (QT i j l m) (fun p => Hess i j l p) (some m)) ∧
          (∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
            (RT i j) (fun p => J i [some j] p) none) ∧
          ∀ j, HasProductWeakDerivative μ₂ (Ioo s t ×ˢ Ω₂)
            (RT i j) (fun p => J i [none] p) (some j)

private theorem canonical_weighted_third {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hsource : canonicalNativeScalarThirdApplication S k hT ht) :
    canonicalWeightedThirdApplication S k hT ht := by
  classical
  unfold canonicalWeightedThirdApplication
  intro q O _σ Test hc pt V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s W ξs s t has hst htb Ω₁ Ω₂
    hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ μ₁ μ₂
  have hg := reversed_metric_smooth (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) c
  let w := fun p : ℝ × Eucl => riemannianVolumeDensity qV (g (c - p.1)) (κ p.2)
  have habS : Icc a b ⊆ (reversedInterval D c).regular :=
    fun r hr => hreg r ⟨h0a.le.trans hr.1, hr.2.trans hbT.le⟩
  have hws : ContDiffOn ℝ ∞ w ((reversedInterval D c).regular ×ˢ Ω) :=
    density_chart_smooth qV hg α (subset_closure.trans hΩs)
  have hweight := coefficient_jet_bounded_on_cylinder hΩ₀.measurableSet hΩ₀c
    ((reversedInterval D c).regular_isOpen.prod hΩ) (Set.prod_mono habS hΩ₀Ω) hws
  choose Cw hCw hweighted using weighted_native_third qV h0a.le hbT.le has htb
    α hΩ₀ hΩ₀c hΩ₀s hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁ (reversedInterval D c).regular_isOpen
    habS w (hws.mono (Set.prod_mono Subset.rfl (subset_closure.trans hΩ₀Ω)))
  choose hf Γ A hΓ hA hm B hB hb N hN hZ using
    hsource V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
      s t has hst htb Ω₁ Ω₂ hΩ₁ hΩ₁Ω₀ hΩ₂ hΩ₂Ω₁
  refine ⟨hf, Γ, A, hΓ, hA, hm, B, hB, hb, (1 + Cw) * N, by positivity, ?_⟩
  intro Z
  choose J v f Hess G Hn Dt Third Mixed hnorm hdata using hZ Z
  have hj (i) := same_chart_weighted_jet qV g h0a.le hbT.le α hΩ₀ hΩ₀c hΩ₀s
    (v i) (J i) (hweight []) (hdata i).1.2.2.2.2.2.2.1 (hdata i).1.2.2.1
  choose QT RT hnewn hnew using fun i => hweighted (v i) (Dt i) (Hn i)
    (Third i) (Mixed i) (J i) (Hess i) (hdata i).2.2.1 (hdata i).2.1
    (hdata i).2.2.2.1 (hdata i).2.2.2.2.1 (hj i) (hdata i).1.2.1
  refine ⟨J, v, f, Hess, G, Hn, Dt, Third, Mixed, QT, RT, ?_,
    fun i => ⟨hdata i, hnew i⟩⟩
  have hinput : (∑ i, (‖v i‖ ^ 2 + ‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hn i j l‖ ^ 2) +
      (∑ j, ∑ l, ∑ m, ‖Third i j l m‖ ^ 2) + ∑ j, ‖Mixed i j‖ ^ 2)) ≤ N := by
    apply le_trans _ hnorm
    apply Finset.sum_le_sum
    intro i _
    have hj := productJetNormSq_nonneg 1 (J i)
    have hh : 0 ≤ ∑ j, ∑ l, ‖Hess i j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg : 0 ≤ ∑ l, ‖G i l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hj, hh, hg, sq_nonneg ‖f i‖]
  have hnSum : (∑ i, ((∑ j, ∑ l, ∑ m, ‖QT i j l m‖ ^ 2) + ∑ j, ‖RT i j‖ ^ 2)) ≤
      Cw * N := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnewn i)
    rw [← Finset.mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hinput hCw)
  exact (add_le_add hnorm hnSum).trans_eq (by ring)

theorem original_unit_sources_weighted_third {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
    (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
    ∃ ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT,
      ∃ hw : nativeCanonicalVectorWeakEquationContract S k hT ht,
        nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw ∧
        canonicalContractionApplication S k hT ht ∧
        canonicalGeneratorForcingApplication S k hT ht ∧
        canonicalChartGreenApplication (c := c) S hT ∧
        nativeCanonicalScalarSpacetimeContract S k hT ht ∧
        canonicalScalarChartSpacetimeApplication S k hT ht ∧
        canonicalScalarNormalizedChartApplication S k hT ht ∧
        canonicalScalarInteriorApplication S k hT ht ∧
        originalCarrierCoframes S c ∧
        nativeCanonicalCoordinateInteriorContract S k hT ht ∧
        nativeCanonicalCoordinateFirstJetContract S k hT ht ∧
        originalCarrierForcingLeibniz S ∧
        originalCarrierCompactFrames S c ∧
        originalCarrierFrameForcing S c ∧
        originalCarrierLocalForcing S c ∧
        originalCarrierScalarDirectional S ∧
        originalCarrierCompletedForcing S c ∧
        originalCarrierMovingCoefficients S c ∧
        canonicalCoordinateTransport S k hT ht hw ∧
        originalCarrierChartDirectional S c ∧
        originalCarrierReferenceForcing S c ∧
        originalCarrierCoordinateLocalization S c ∧
        nativeCanonicalLocalizedJetContract S k hT ht ∧
        nativeCanonicalFirstOrderSystemContract S k hT ht ∧
        canonicalSpatialHessianApplication S k hT ht ∧
        canonicalFirstOrderSpatialSourceApplication S k hT ht ∧
        originalCarrierWeightedInterior S c ∧
        originalCarrierWeightedSpatialBootstrap S c ∧
        canonicalNativeScalarThirdApplication S k hT ht ∧
        canonicalWeightedThirdApplication S k hT ht := by
  intro hki hkm
  have hp := original_unit_sources_native_scalar_third S hS k hk hpos hheat hK U hUK
    hT hreg hki hkm
  obtain ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird⟩ := hp
  exact ⟨ht, hw, he, hc, hf, hg, hsc, hchart, hnorm, hinterior, hcf, hci, hj,
    hfl, hfr, hff, hlf, hsd, hcomp, hmove, htrans, hdir, href, hloc, hlocal, hfirst,
    hhs, hsource, hweighted, hbootstrap, hthird,
    canonical_weighted_third S hS k hT hreg ht hthird⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  original_unit_sources_weighted_third))
end MovingForcingConsumers
