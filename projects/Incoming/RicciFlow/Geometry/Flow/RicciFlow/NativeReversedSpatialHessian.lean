/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalFirstOrderSystem


/-! # Spatial Hessians of the same canonical jets: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Bounded spatial Hessians of any given first weak jet of the actual unweighted scalar. -/
def nativeReversedSpatialHessianContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M)
    {c T : ℝ} (hT : 0 < T) (α : M) {Ω : Set Eucl}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : ℝ) (Ω₀ : Set Eucl) : Prop :=
  let ν := timeMeasure T
  let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
  let Q := (chartRestrictionLp q α hΩ.measurableSet hΩc hΩs 2).comp (scalarH1ToL2 q)
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let w := fun p : ℝ × Eucl => riemannianVolumeDensity q (S.family.metric (c - p.1)) (κ p.2)
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : timeL2 (TensorH1Compl q 0 0) T)
      (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      ∀ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
        nativeScalarSpacetimeTesting q (fun r => S.family.metric (c - r)) hT v f →
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (fun p => w p * U p) J →
        ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
          (∑ j, ∑ l, ‖Hess j l‖ ^ 2) ≤ C * (‖v‖ ^ 2 + ‖f‖ ^ 2) ∧
          ∀ j l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ Ω₀)
            (Hess j l) (J [some j]) (some l)


open private product_weak_derivative_mul product_weak_derivative_add
  product_weak_derivative_congr product_weak_derivative_unique coefficient_jet_smooth
  scalarLpMultiplier scalarLpMultiplier_coeFn from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private finite_coefficient_source from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryTemporalBootstrap

private lemma weighted_spatial_hessian {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContDiffOn ℝ ∞ w Ω) (hb : ∀ z, MemLp (coefficientJet w z) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
      (Hess : Fin n → Fin n → Lp ℝ 2 μ)
      (J : List (JetDirection n) → Lp ℝ 2 μ),
      (∀ j, HasProductWeakDerivative μ Ω (D j) U (some j)) →
      (∀ j l, HasProductWeakDerivative μ Ω (Hess j l) (D j) (some l)) →
      HasProductWeakJet 1 μ Ω (fun p => w p * U p) J →
      ∃ H : Fin n → Fin n → Lp ℝ 2 μ,
        (∑ j, ∑ l, ‖H j l‖ ^ 2) ≤
          C * (‖U‖ ^ 2 + (∑ j, ‖D j‖ ^ 2) + ∑ j, ∑ l, ‖Hess j l‖ ^ 2) ∧
        ∀ j l, HasProductWeakDerivative μ Ω (H j l) (J [some j]) (some l) := by
  classical
  let dw := fun j => coefficientJet w [some j]
  let ddw := fun j l => coefficientJet w [some l, some j]
  let a := fun j l => ![w, dw l, dw j, ddw j l]
  have ha (j l) (k : Fin 4) : MemLp (a j l k) ∞ μ := by
    fin_cases k
    · exact hb []
    · exact hb [some l]
    · exact hb [some j]
    · exact hb [some l, some j]
  have hs (j l) := finite_coefficient_source (a j l) (ha j l)
  choose Cs hCs hsource using hs
  refine ⟨4 * ∑ j, ∑ l, Cs j l,
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => hCs j l), ?_⟩
  intro U D Hess J hD hH hJ
  let Y := fun j l => ![Hess j l, D j, D l, U]
  choose H hHe hHn using fun j l => hsource j l (Y j l)
  let B := ‖U‖ ^ 2 + (∑ j, ‖D j‖ ^ 2) + ∑ j, ∑ l, ‖Hess j l‖ ^ 2
  have hDn (j) : ‖D j‖ ^ 2 ≤ B := by
    have hj := Finset.single_le_sum (f := fun k => ‖D k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hh : 0 ≤ ∑ j, ∑ l, ‖Hess j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [B]
    nlinarith only [hj, hh, sq_nonneg ‖U‖]
  have hHessn (j l) : ‖Hess j l‖ ^ 2 ≤ B := by
    have hj := Finset.single_le_sum (f := fun k => ‖Hess j k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    have hi := Finset.single_le_sum (f := fun k => ∑ l, ‖Hess k l‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hd : 0 ≤ ∑ j, ‖D j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [B]
    nlinarith only [hj, hi, hd, sq_nonneg ‖U‖]
  have hUn : ‖U‖ ^ 2 ≤ B := by
    have hd : 0 ≤ ∑ j, ‖D j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh : 0 ≤ ∑ j, ∑ l, ‖Hess j l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [B]
    linarith only [hd, hh]
  have hYn (j l k) : ‖Y j l k‖ ^ 2 ≤ B := by
    fin_cases k
    · exact hHessn j l
    · exact hDn j
    · exact hDn l
    · exact hUn
  have hn (j l) : ‖H j l‖ ^ 2 ≤ Cs j l * (4 * B) :=
    (hHn j l).trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun k _ => hYn j l k).trans_eq (by simp)) (hCs j l))
  refine ⟨H, ?_, ?_⟩
  · calc
      _ ≤ ∑ j, ∑ l, Cs j l * (4 * B) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hn j l
      _ = _ := by simp only [← Finset.sum_mul]; ring
  · intro j l
    let D' := scalarLpMultiplier (hb []) (D j) + scalarLpMultiplier (hb [some j]) U
    have hDe : D' =ᵐ[μ] fun p => w p * D j p + dw j p * U p := by
      filter_upwards [Lp.coeFn_add (scalarLpMultiplier (hb []) (D j))
        (scalarLpMultiplier (hb [some j]) U), scalarLpMultiplier_coeFn (hb []) (D j),
        scalarLpMultiplier_coeFn (hb [some j]) U] with p hp h₁ h₂
      exact hp.trans (congrArg₂ (· + ·) h₁ h₂)
    have hu := (Lp.memLp U).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hd (k) := (Lp.memLp (D k)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hh := (Lp.memLp (Hess j l)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfirst := product_weak_derivative_mul hΩ hu (hd j) hw (hD j)
    have hfirst' : HasProductWeakDerivative μ Ω D' (fun p => w p * U p) (some j) :=
      product_weak_derivative_congr hfirst EventuallyEq.rfl hDe.symm
    have heq : D' = J [some j] := product_weak_derivative_unique hΩ hμΩ hfirst'
      (product_weak_derivative_congr (hJ.2 [] (by simp) (some j)) hJ.1 EventuallyEq.rfl)
    have hsecond₁ := product_weak_derivative_mul hΩ (hd j) hh hw (hH j l)
    have hsecond₂ := product_weak_derivative_mul hΩ hu (hd l)
      (coefficient_jet_smooth hΩ hw [some j]) (hD l)
    have hsecond := product_weak_derivative_add hsecond₁ hsecond₂
    have hHeq : H j l =ᵐ[μ] fun p =>
        (w p * Hess j l p + dw l p * D j p) +
          (dw j p * D l p + ddw j l p * U p) := by
      filter_upwards [hHe j l] with p hp
      convert hp using 1
      simp [a, Y, Fin.sum_univ_succ, add_assoc]
    have hout : HasProductWeakDerivative μ Ω (H j l) D' (some l) :=
      product_weak_derivative_congr hsecond hDe.symm hHeq.symm
    rwa [heq] at hout


open private chart_product_slices uncurry_clm_norm from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private smallerLp smallerLp_coeFn smallerLp_norm product_measure_ae_interior
  coefficient_jet_bounded_on_cylinder product_weak_derivative_of_slice from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

set_option maxHeartbeats 1200000 in
-- Retained completed default and 600000-limit failures at the native product-L2 interface.
private lemma weighted_native_hessian (q : SmoothRiemannianMetric I M)
    {T a b : ℝ} (h0a : 0 ≤ a) (hbT : b ≤ T) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    {S : Set ℝ} (hS : IsOpen S) (habS : Icc a b ⊆ S)
    (w : ℝ × Eucl → ℝ) (hw : ContDiffOn ℝ ∞ w (S ×ˢ O)) :
    let ν := timeMeasure T
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₀)
    let Q := (chartRestrictionLp q α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 q)
    let P := fun i => scalarChartPartial q α hO hOc hOs i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : timeL2 (TensorH1Compl q 0 0) T,
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P i).compLpL 2 ν v)
      ∀ (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀)
        (J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀),
        (∀ j l, ∀ᵐ r ∂volume.restrict (Icc a b), _root_.DeGiorgi.HasWeakPartialDeriv l
          (fun y => Hess j l (r, y)) (fun y => DU j (r, y)) O₀) →
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ O₀) (fun p => w p * U p) J →
        ∃ H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
          (∑ j, ∑ l, ‖H j l‖ ^ 2) ≤ C * (‖v‖ ^ 2 + ∑ j, ∑ l, ‖Hess j l‖ ^ 2) ∧
          ∀ j l, HasProductWeakDerivative μ₀ (Ioo a b ×ˢ O₀)
            (H j l) (J [some j]) (some l) := by
  classical
  intro ν μ₀ Q P
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hfb := coefficient_jet_bounded_on_cylinder hO₀.measurableSet hO₀c
    (hS.prod hO) (prod_mono habS hO₀O) hw
  have hsmall := prod_mono (Ioo_subset_Icc_self.trans habS) (subset_closure.trans hO₀O)
  obtain ⟨Cw, hCw, hweighted⟩ := weighted_spatial_hessian (μ := μ₀) (isOpen_Ioo.prod hO₀)
    (product_measure_ae_interior hO₀.measurableSet) w (hw.mono hsmall) hfb
  let Cg := 1 + ‖Q‖ ^ 2 + ∑ i, ‖P i‖ ^ 2
  have hsum : 0 ≤ ∑ i, ‖P i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCg : 0 ≤ Cg := add_nonneg (add_nonneg zero_le_one (sq_nonneg _)) hsum
  refine ⟨Cw * Cg, mul_nonneg hCw hCg, ?_⟩
  intro v U DU Hess J hH hJ
  have htmeas : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl
  have hxmeas : volume.restrict O₀ ≤ volume.restrict O :=
    Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
  have hle : μ₀ ≤ ν.prod (volume.restrict O) := Measure.prod_mono htmeas hxmeas
  let U₀ := smallerLp hle U
  let DU₀ := fun i => smallerLp hle (DU i)
  have hU₀ : U₀ =ᵐ[μ₀] U := smallerLp_coeFn hle U
  have hDU₀ (i) : DU₀ i =ᵐ[μ₀] DU i := smallerLp_coeFn hle (DU i)
  have hpart := (chart_product_slices q α hO hOc hOs v).2.2
  have hfirst (i) : HasProductWeakDerivative μ₀ (Ioo a b ×ˢ O₀) (DU₀ i) U₀ (some i) := by
    apply product_weak_derivative_of_slice
    filter_upwards [ae_mono htmeas hpart, Measure.ae_ae_of_ae_prod hU₀,
      Measure.ae_ae_of_ae_prod (hDU₀ i)] with r hr hu hd
    exact ((hr i).restrict hO₀ (subset_closure.trans hO₀O)).congr_ae
      (EventuallyEq.symm hu) (EventuallyEq.symm hd)
  have hsecond (j l) :
      HasProductWeakDerivative μ₀ (Ioo a b ×ˢ O₀) (Hess j l) (DU₀ j) (some l) := by
    apply product_weak_derivative_of_slice
    filter_upwards [hH j l, Measure.ae_ae_of_ae_prod (hDU₀ j)] with r hr hd
    exact hr.congr_ae (EventuallyEq.symm hd) EventuallyEq.rfl
  have hJ₀ : HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ O₀) (fun p => w p * U₀ p) J := by
    refine ⟨hJ.1.trans ?_, hJ.2⟩
    exact hU₀.symm.mono fun p hp => congrArg (fun u => w p * u) hp
  obtain ⟨Hess₀, hbound, hweak⟩ := hweighted U₀ DU₀ Hess J hfirst hsecond hJ₀
  have hUn : ‖U₀‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖v‖ ^ 2 := by
    have hn := (smallerLp_norm hle U).trans (uncurry_clm_norm Q v)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg U₀) hn 2
  have hDn : (∑ i, ‖DU₀ i‖ ^ 2) ≤ (∑ i, ‖P i‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hn := (smallerLp_norm hle (DU i)).trans (uncurry_clm_norm (P i) v)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (DU₀ i)) hn 2
  have hHn : 0 ≤ ∑ j, ∑ l, ‖Hess j l‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖U₀‖ ^ 2 + (∑ i, ‖DU₀ i‖ ^ 2) + (∑ j, ∑ l, ‖Hess j l‖ ^ 2) ≤
      Cg * (‖v‖ ^ 2 + ∑ j, ∑ l, ‖Hess j l‖ ^ 2) := by
    dsimp only [Cg]
    nlinarith only [hUn, hDn, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖Q‖) hHn, mul_nonneg hsum hHn]
  refine ⟨Hess₀, ?_, hweak⟩
  exact (hbound.trans (mul_le_mul_of_nonneg_left hn hCw)).trans_eq (by ring)

open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
open private density_chart_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet

/-- The actual scalar PDE supplies spatial Hessians of the same inverse-density-weighted jet. -/
theorem native_reversed_spatial_hessian {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {c T C : ℝ} (hT : 0 < T)
    (hreg : ∀ r ∈ Icc (0 : ℝ) T, c - r ∈ D.regular)
    (hb : ∀ r ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric (c - r)) C)
    (α : M) {Ω : Set Eucl} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hbT : b < T)
    (Ω₀ : Set Eucl) (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    nativeReversedSpatialHessianContract S q (c := c) hT α hΩ hΩc hΩs a b Ω₀ := by
  classical
  unfold nativeReversedSpatialHessianContract
  intro ν μ₀ Q κ w
  have hg := reversed_metric_smooth S hS c
  have habS : Icc a b ⊆ (reversedInterval D c).regular :=
    fun r hr => hreg r ⟨h0a.le.trans hr.1, hr.2.trans hbT.le⟩
  have hws : ContDiffOn ℝ ∞ w ((reversedInterval D c).regular ×ˢ Ω) :=
    density_chart_smooth q hg α (subset_closure.trans hΩs)
  obtain ⟨Cw, hCw, hweight⟩ :=
    weighted_native_hessian q h0a.le hbT.le α hΩ hΩc hΩs hΩ₀ hΩ₀Ω
      (reversedInterval D c).regular_isOpen habS w hws
  obtain ⟨Nr, hNr, hregularity⟩ := native_reversed_scalar_interior_regularity
    S hS q hT hreg hb α hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
  refine ⟨Cw * (1 + Nr), mul_nonneg hCw (by linarith only [hNr]), ?_⟩
  intro v f U J hPDE hJ
  obtain ⟨G, Hess, Dt, hnorm, _hG, hWeak, _hW, _hDt, _hTests⟩ :=
    hregularity v f hPDE
  obtain ⟨Hess₀, hbound, hweak⟩ := hweight v Hess J hWeak hJ
  have hinput : ‖v‖ ^ 2 + (∑ j, ∑ l, ‖Hess j l‖ ^ 2) ≤
      (1 + Nr) * (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
    nlinarith only [hnorm, sq_nonneg ‖G‖, sq_nonneg ‖Dt‖, sq_nonneg ‖f‖]
  refine ⟨Hess₀, ?_, hweak⟩
  exact (hbound.trans (mul_le_mul_of_nonneg_left hinput hCw)).trans_eq (by ring)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
