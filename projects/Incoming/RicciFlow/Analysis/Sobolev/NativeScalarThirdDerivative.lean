/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
import RicciFlow.Analysis.Sobolev.NativeMetricWeightedSpatialBootstrap
import RicciFlow.Analysis.Sobolev.FirstOrderSpatialSource

/-! # Higher derivatives of the actual native scalar: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Higher weak derivatives of the given native scalar from its physical source derivative. -/
def nativeScalarThirdDerivativeContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b c d : ℝ) (O₁ O₂ : Set Eucl) : Prop :=
  let ν := timeMeasure T
  let μ := ν.prod ((volume : Measure Eucl).restrict O)
  let μF := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
  let μ₁ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₁)
  let μ₂ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₂)
  let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 q)
  let P := fun i => scalarChartPartial q α hO hOc hOs i
  ∃ N : ℝ, 0 ≤ N ∧
    ∀ (v : timeL2 (TensorH1Compl q 0 0) T)
      (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P i).compLpL 2 ν v)
      let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f)
      ∀ DF : Fin (Module.finrank ℝ E) → Lp ℝ 2 μF,
        nativeScalarSpacetimeTesting q g hT v f →
        (∀ i, HasProductWeakDerivative μF (Ioo a b ×ˢ O) (DF i) (fun p => F p) (some i)) →
        ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁,
        ∃ Dt : Lp ℝ 2 μ₁,
        ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
        ∃ Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
          (‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) +
            (∑ i, ∑ j, ∑ l, ‖Third i j l‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2) ≤
            N * (‖v‖ ^ 2 + ‖f‖ ^ 2 + ∑ i, ‖DF i‖ ^ 2) ∧
          (∀ i j, HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁)
            (Hess i j) (fun p => DU i p) (some j)) ∧
          HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁) Dt (fun p => U p) none ∧
          (∀ i j l, HasProductWeakDerivative μ₂ (Ioo c d ×ˢ O₂)
            (Third i j l) (fun p => Hess i j p) (some l)) ∧
          (∀ i, HasProductWeakDerivative μ₂ (Ioo c d ×ˢ O₂)
            (Mixed i) (fun p => DU i p) none) ∧
          ∀ i, HasProductWeakDerivative μ₂ (Ioo c d ×ˢ O₂)
            (Mixed i) (fun p => Dt p) (some i)

open private native_chart_coefficients coefficient_jet_bounded_on_cylinder
  scalarLpMultiplier scalarLpMultiplier_coeFn smallerLp smallerLp_coeFn smallerLp_norm
  product_weak_derivative_of_slice product_weak_derivative_congr
  product_weak_derivative_restrict weighted_chart_equation_restrict inner_product_measure
  coefficient_test_integrable from RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private finite_weighted_spatial_derivative from
  RicciFlow.Analysis.Sobolev.FirstOrderSpatialSource

private lemma restrict_weak_lp {n : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hle : ν ≤ μ)
    {K Ω Ω' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hΩ : Ω' ⊆ Ω) (hK : Ω' ⊆ K)
    (U V : Lp ℝ 2 μ) (d : JetDirection n)
    (h : HasProductWeakDerivative μ Ω V U d) :
    HasProductWeakDerivative ν Ω' (smallerLp hle V) (smallerLp hle U) d := by
  have hh := product_weak_derivative_restrict hΩ hK h
  rw [← hν] at hh
  exact product_weak_derivative_congr hh (smallerLp_coeFn hle U).symm
    (smallerLp_coeFn hle V).symm

private lemma restricted_source_gradient {n : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure ν]
    (hle : ν ≤ μ) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hb : MemLp ρ ∞ μ)
    (hd : ∀ i, MemLp (coefficientJet ρ [some i]) ∞ ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F S : Lp ℝ 2 μ) (DF : Fin n → Lp ℝ 2 ν),
      (S =ᵐ[μ] fun p => ρ p * F p) →
      (∀ i, HasProductWeakDerivative ν Ω (DF i) (fun p => F p) (some i)) →
      ∃ DS : Fin n → Lp ℝ 2 ν,
        (∑ i, ‖DS i‖ ^ 2) ≤ C * (‖F‖ ^ 2 + ∑ i, ‖DF i‖ ^ 2) ∧
        ∀ i, HasProductWeakDerivative ν Ω (DS i) (smallerLp hle S) (some i) := by
  choose C hC hsource using finite_weighted_spatial_derivative ν Ω hΩ
    (fun (_ _ : Unit) => ρ) (fun _ _ => hρ) (fun _ _ => hb.mono_measure hle)
    (fun _ _ i => hd i)
  refine ⟨C, hC, ?_⟩
  intro F S DF he hDF
  have he' : smallerLp hle S =ᵐ[ν] fun p => ρ p * smallerLp hle F p := by
    filter_upwards [smallerLp_coeFn hle S, smallerLp_coeFn hle F, ae_mono hle he]
      with p hs hf hp
    rw [hs, hf, hp]
  choose G hGn hG using hsource (fun _ => smallerLp hle F) (fun _ => DF)
    (fun _ => smallerLp hle S)
    (fun _ i => product_weak_derivative_congr (hDF i)
      (smallerLp_coeFn hle F).symm EventuallyEq.rfl)
    (fun _ => by simpa only [Fintype.sum_unique] using he')
  refine ⟨G (), ?_, fun i => (hG () i).1⟩
  simp only [Fintype.sum_unique] at hGn
  exact hGn.trans (mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle F) 2) le_rfl) hC)

private lemma physical_weighted_equation {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j, ContinuousOn (A i j) Ω)
    (U F S : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ)
    (hS : S =ᵐ[μ] fun p => ρ p * F p)
    (hw : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∫ p, ∑ i, ∑ j, A i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, ρ p * F p * φ p ∂μ) :
    ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ := by
  intro φ hφ hc hs
  have hi (i j) : Integrable (fun p => A i j p * DU i p *
      fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ :=
    coefficient_test_integrable hΩ ((Lp.memLp (DU i)).locallyIntegrable (by norm_num))
      (hA i j) ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  rw [hw φ hφ hc hs]
  congr 1
  · rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  · exact integral_congr_ae (hS.symm.mono fun p hp => congrArg (· * φ p) hp)

set_option maxHeartbeats 400000 in
-- Retained completed default-limit failures in helpers-v01 and helpers-v02.
/-- The actual native scalar gains higher derivatives from its actual physical source gradient. -/
theorem native_scalar_third_derivative
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hg : MetricFamilySmoothOn D g)
    (T C : ℝ) (hT : 0 < T) (hKD : Icc (0 : ℝ) T ⊆ D.regular)
    (hb : ∀ r ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (α : M) (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b c d : ℝ) (h0a : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b) (hbT : b < T)
    (O₁ O₂ : Set Eucl) (hO₁ : IsOpen O₁) (hO₁O : closure O₁ ⊆ O)
    (hO₂ : IsOpen O₂) (hO₂O₁ : closure O₂ ⊆ O₁) :
    nativeScalarThirdDerivativeContract q g hT α hO hOc hOs a b c d O₁ O₂ := by
  classical
  unfold nativeScalarThirdDerivativeContract
  intro ν μ μF μ₁ μ₂ R Q P
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  let Γ := D.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΓ, hρ, hA, _hne⟩ := native_chart_coefficients hg α
  have hclosed : Icc (0 : ℝ) T ×ˢ closure O ⊆ Γ := Set.prod_mono hKD hOs
  have hopen : Ioo (0 : ℝ) T ×ˢ O ⊆ Γ :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hρb : MemLp ρ ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed hρ []
  have hleF : μF ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl) le_rfl
  have hle₁F : μ₁ ≤ μF := Measure.prod_mono le_rfl
    (Measure.restrict_mono (subset_closure.trans hO₁O) le_rfl)
  have hle₁ : μ₁ ≤ μ := hle₁F.trans hleF
  have hrest₁ : μ₁ = μ.restrict (Icc a b ×ˢ O₁) :=
    inner_product_measure (Icc_subset_Icc h0a.le hbT.le) (subset_closure.trans hO₁O)
  have hrest₁F : μ₁ = μF.restrict (Icc a b ×ˢ O₁) :=
    inner_product_measure Subset.rfl (subset_closure.trans hO₁O)
  have hs₁ := Set.prod_mono (Ioo_subset_Ioo h0a.le hbT.le) (subset_closure.trans hO₁O)
  have hk₁ := Set.prod_mono (Ioo_subset_Icc_self (a := a) (b := b)) (Subset.rfl (s := O₁))
  have hO₁c : IsCompact (closure O₁) :=
    hOc.of_isClosed_subset isClosed_closure (hO₁O.trans subset_closure)
  have hO₁s : closure O₁ ⊆ Chart.chartTargetEuclid (I := I) α :=
    hO₁O.trans (subset_closure.trans hOs)
  choose Nc hNc hchart using native_scalar_chart_spacetime q g D hg hT hKD hb α hO hOc hOs
  choose N₁ hN₁ hfirst using native_metric_weighted_interior_regularity g D hg 0 T a b
    h0a (hac.trans (hcd.trans hdb)) hbT hKD α O O₁ hO hOc hOs hO₁ hO₁O
  choose N₃ hN₃ hthird using native_metric_weighted_spatial_bootstrap g D hg a b c d
    hac hcd hdb ((Icc_subset_Icc h0a.le hbT.le).trans hKD)
    α O₁ O₂ hO₁ hO₁c hO₁s hO₂ hO₂O₁
  choose Cs hCs hsource using restricted_source_gradient hleF (isOpen_Ioo.prod hO)
    ρ (hρ.mono ((Set.prod_mono (Ioo_subset_Ioo h0a.le hbT.le) Subset.rfl).trans hopen)) hρb
    (fun i => (coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed
      hρ [some i]).mono_measure hleF)
  let L := scalarLpMultiplier hρb
  let C₁ := N₁ * (1 + ‖L‖ ^ 2) * Nc
  let C₃ := N₃ * (Nc + C₁ + Cs * (Nc + 1))
  have hNc0 : 0 ≤ Nc := zero_le_one.trans hNc
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₃, by positivity, ?_⟩
  intro v f U DU F DF hw hDF
  have hdata := hchart v f
  have hnorm := hdata.1
  have hDU (i) : HasProductWeakDerivative μ (Ioo (0 : ℝ) T ×ˢ O) (DU i) U (some i) :=
    product_weak_derivative_of_slice i (hdata.2.2.2.2.1.mono fun _ ht => ht i)
  let S := L F
  have hS : S =ᵐ[μ] fun p => ρ p * F p := scalarLpMultiplier_coeFn hρb F
  have hweak := physical_weighted_equation (isOpen_Ioo.prod hO) ρ A
    (fun i j => (hA i j).continuousOn.mono hopen) U F S DU hS
    (fun φ hφ hc hs => (hdata.2.2.2.2.2 hw φ hφ hc hs).2.2.2)
  choose Hess Dt hDn hH hDt _hformula using hfirst U S DU hDU hweak
  choose DS hDSn hDS using hsource F S DF hS hDF
  let U₁ := smallerLp hle₁ U
  let D₁ := fun i => smallerLp hle₁ (DU i)
  let S₁ := smallerLp hle₁ S
  let DS₁ := fun i => smallerLp hle₁F (DS i)
  have hDU₁ (i) := restrict_weak_lp hle₁ hrest₁ hs₁ hk₁ U (DU i) (some i) (hDU i)
  have hH₁ (i j) := product_weak_derivative_congr (hH i j)
    (smallerLp_coeFn hle₁ (DU i)).symm EventuallyEq.rfl
  have hDt₁ := product_weak_derivative_congr hDt (smallerLp_coeFn hle₁ U).symm EventuallyEq.rfl
  have hDS₁ (i) : HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁) (DS₁ i) S₁ (some i) := by
    have hh := restrict_weak_lp hle₁F hrest₁F
      (Set.prod_mono Subset.rfl (subset_closure.trans hO₁O)) hk₁
      (smallerLp hleF S) (DS i) (some i) (hDS i)
    apply product_weak_derivative_congr hh _ EventuallyEq.rfl
    filter_upwards [smallerLp_coeFn hle₁F (smallerLp hleF S),
      ae_mono hle₁F (smallerLp_coeFn hleF S), smallerLp_coeFn hle₁ S]
      with p hp hq hr
    exact hp.trans (hq.trans hr.symm)
  have hweak₁ := weighted_chart_equation_restrict hle₁ hrest₁ hs₁ hk₁ ρ A U S DU hweak
  choose Third Mixed hTM hThird hMixed hMixedDt using
    hthird U₁ Dt S₁ D₁ DS₁ Hess hDU₁ hH₁ hDS₁ hDt₁ hweak₁
  have hle₂₁ : μ₂ ≤ μ₁ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₂O₁) le_rfl)
  refine ⟨Hess, Dt, Third, Mixed, ?_, hH, hDt, hThird, fun i =>
    product_weak_derivative_congr (hMixed i)
      (ae_mono hle₂₁ (smallerLp_coeFn hle₁ (DU i))) EventuallyEq.rfl, hMixedDt⟩
  let B₀ := ‖v‖ ^ 2 + ‖f‖ ^ 2
  let B := B₀ + ∑ i, ‖DF i‖ ^ 2
  have hB : 0 ≤ B := by positivity
  have hB₀B : B₀ ≤ B := le_add_of_nonneg_right (by positivity)
  have hNcB : Nc * B₀ ≤ Nc * B := mul_le_mul_of_nonneg_left hB₀B hNc0
  have hsp0 : 0 ≤ ∑ i, ‖DU i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFn : ‖F‖ ^ 2 ≤ Nc * B₀ := by linarith only [hnorm, sq_nonneg ‖U‖, hsp0]
  have hSn : ‖S‖ ^ 2 ≤ ‖L‖ ^ 2 * (Nc * B₀) := by
    have hn := pow_le_pow_left₀ (norm_nonneg S) (L.le_opNorm F) 2
    have hs : ‖S‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖F‖ ^ 2 := by simpa only [mul_pow] using hn
    exact hs.trans (mul_le_mul_of_nonneg_left hFn (sq_nonneg ‖L‖))
  have hfirstInput : ‖S‖ ^ 2 + ‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) ≤
      (1 + ‖L‖ ^ 2) * (Nc * B₀) := by
    nlinarith only [hSn, hnorm, sq_nonneg ‖F‖]
  have hfirstBound : ‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ C₁ * B := by
    have hh := hDn.trans (mul_le_mul_of_nonneg_left hfirstInput hN₁)
    have hs : C₁ * B₀ ≤ C₁ * B := mul_le_mul_of_nonneg_left hB₀B hC₁
    dsimp only [C₁] at *
    nlinarith only [hh, hs]
  have hU₁n := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁ U) 2
  have hD₁n := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁ (DU i)) 2)
  have hDS₁n := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁F (DS i)) 2)
  have hDFB : (∑ i, ‖DF i‖ ^ 2) ≤ B := le_add_of_nonneg_left (by positivity)
  have hDSbound : (∑ i, ‖DS₁ i‖ ^ 2) ≤ Cs * (Nc + 1) * B := by
    have hn := hDS₁n.trans hDSn
    have hs := mul_le_mul_of_nonneg_left (add_le_add (hFn.trans hNcB) hDFB) hCs
    nlinarith only [hn, hs]
  have hInput : ‖U₁‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖D₁ i‖ ^ 2) +
      (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + (∑ i, ‖DS₁ i‖ ^ 2) ≤
      (Nc + C₁ + Cs * (Nc + 1)) * B := by
    dsimp only [U₁, D₁]
    nlinarith only [hU₁n, hD₁n, hnorm, hNcB, hfirstBound, hDSbound, sq_nonneg ‖F‖]
  have hthirdBound : (∑ i, ∑ j, ∑ l, ‖Third i j l‖ ^ 2) +
      (∑ i, ‖Mixed i‖ ^ 2) ≤ C₃ * B :=
    (hTM.trans (mul_le_mul_of_nonneg_left hInput hN₃)).trans_eq (by dsimp only [C₃]; ring)
  dsimp only [B, B₀] at *
  nlinarith only [hfirstBound, hthirdBound]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
