/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeScalarThirdDerivative
import RicciFlow.Analysis.Sobolev.NativeMetricWeightedTemporalBootstrap
import RicciFlow.Analysis.Sobolev.FiniteSourceTimeDerivative

/-! # Second time derivatives of the actual native scalar: contract -/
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

/-- Second time and time-Hessian derivatives of the same native scalar. -/
def nativeScalarTemporalDerivativeContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T : ℝ} (hT : 0 < T) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b c d : ℝ) (O₁ O₂ : Set Eucl) : Prop :=
  let ν := timeMeasure T
  let μ := ν.prod ((volume : Measure Eucl).restrict O)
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
      ∀ (Dt Ft : Lp ℝ 2 μ₁)
        (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁)
        (Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₁),
        nativeScalarSpacetimeTesting q g hT v f →
        (∀ i j, HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁)
          (Hess i j) (fun p => DU i p) (some j)) →
        HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁) Dt (fun p => U p) none →
        (∀ i, HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁)
          (Mixed i) (fun p => DU i p) none) →
        HasProductWeakDerivative μ₁ (Ioo a b ×ˢ O₁) Ft (fun p => F p) none →
        ∃ HessT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₂,
        ∃ Dtt : Lp ℝ 2 μ₂,
          (‖Dtt‖ ^ 2 + ∑ i, ∑ j, ‖HessT i j‖ ^ 2) ≤
            N * (‖v‖ ^ 2 + ‖f‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Ft‖ ^ 2 +
              ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ i, ‖Mixed i‖ ^ 2) ∧
          (∀ i j, HasProductWeakDerivative μ₂ (Ioo c d ×ˢ O₂)
            (HessT i j) (fun p => Mixed i p) (some j)) ∧
          (∀ i j, HasProductWeakDerivative μ₂ (Ioo c d ×ˢ O₂)
            (HessT i j) (fun p => Hess i j p) none) ∧
          HasProductWeakDerivative μ₂ (Ioo c d ×ˢ O₂) Dtt (fun p => Dt p) none

open private native_chart_coefficients coefficient_jet_bounded_on_cylinder
  scalarLpMultiplier scalarLpMultiplier_coeFn smallerLp smallerLp_coeFn smallerLp_norm
  product_weak_derivative_of_slice product_weak_derivative_congr
  weighted_chart_equation_restrict inner_product_measure from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private restrict_weak_lp physical_weighted_equation from
  RicciFlow.Analysis.Sobolev.NativeScalarThirdDerivative

private lemma restricted_source_time {n : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure ν]
    (hle : ν ≤ μ) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hb : MemLp ρ ∞ μ)
    (hd : MemLp (coefficientJet ρ [none]) ∞ ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F S : Lp ℝ 2 μ) (Ft : Lp ℝ 2 ν),
      (S =ᵐ[μ] fun p => ρ p * F p) →
      HasProductWeakDerivative ν Ω Ft (fun p => F p) none →
      ∃ St : Lp ℝ 2 ν,
        ‖St‖ ^ 2 ≤ C * (‖F‖ ^ 2 + ‖Ft‖ ^ 2) ∧
        HasProductWeakDerivative ν Ω St (smallerLp hle S) none := by
  choose C hC hsource using finite_source_time_derivative ν Ω hΩ
    (fun (_ _ : Unit) => ρ) (fun _ _ => hρ) (fun _ _ => hb.mono_measure hle)
    (fun _ _ => hd)
  refine ⟨C, hC, ?_⟩
  intro F S Ft he hFt
  have he' : smallerLp hle S =ᵐ[ν] fun p => ρ p * smallerLp hle F p := by
    filter_upwards [smallerLp_coeFn hle S, smallerLp_coeFn hle F, ae_mono hle he]
      with p hs hf hp
    rw [hs, hf, hp]
  choose St hStn hSt using hsource (fun _ => smallerLp hle F) (fun _ => Ft)
    (fun _ => smallerLp hle S)
    (fun _ => product_weak_derivative_congr hFt
      (smallerLp_coeFn hle F).symm EventuallyEq.rfl)
    (fun _ => by simpa only [Fintype.sum_unique] using he')
  refine ⟨St (), ?_, (hSt ()).1⟩
  simp only [Fintype.sum_unique] at hStn
  exact hStn.trans (mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle F) 2) le_rfl) hC)

set_option maxHeartbeats 400000 in
-- Retained completed default-limit exhaustion in helpers-v01.
/-- The native scalar gains second time derivatives from its physical source time derivative. -/
theorem native_scalar_temporal_derivative
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hg : MetricFamilySmoothOn D g)
    (T C : ℝ) (hT : 0 < T) (hKD : Icc (0 : ℝ) T ⊆ D.regular)
    (hb : ∀ r ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (α : M) (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b c d : ℝ) (h0a : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b) (hbT : b < T)
    (O₁ O₂ : Set Eucl) (hO₁ : IsOpen O₁) (hO₁O : closure O₁ ⊆ O)
    (hO₂ : IsOpen O₂) (hO₂O₁ : closure O₂ ⊆ O₁) :
    nativeScalarTemporalDerivativeContract q g hT α hO hOc hOs a b c d O₁ O₂ := by
  classical
  unfold nativeScalarTemporalDerivativeContract
  intro ν μ μ₁ μ₂ R Q P
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  let Γ := D.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΓ, hρ, hA, _hne⟩ := native_chart_coefficients hg α
  have hclosed : Icc (0 : ℝ) T ×ˢ closure O ⊆ Γ := Set.prod_mono hKD hOs
  have hopen : Ioo (0 : ℝ) T ×ˢ O ⊆ Γ :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hρb : MemLp ρ ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed hρ []
  have hle₁ : μ₁ ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₁O) le_rfl)
  have hrest₁ : μ₁ = μ.restrict (Icc a b ×ˢ O₁) :=
    inner_product_measure (Icc_subset_Icc h0a.le hbT.le) (subset_closure.trans hO₁O)
  have hs₁ := Set.prod_mono (Ioo_subset_Ioo h0a.le hbT.le) (subset_closure.trans hO₁O)
  have hk₁ := Set.prod_mono (Ioo_subset_Icc_self (a := a) (b := b)) (Subset.rfl (s := O₁))
  have hO₁c : IsCompact (closure O₁) :=
    hOc.of_isClosed_subset isClosed_closure (hO₁O.trans subset_closure)
  have hO₁s : closure O₁ ⊆ Chart.chartTargetEuclid (I := I) α :=
    hO₁O.trans (subset_closure.trans hOs)
  choose Nc hNc hchart using native_scalar_chart_spacetime q g D hg hT hKD hb α hO hOc hOs
  choose Nt hNt htemporal using native_metric_weighted_temporal_bootstrap g D hg a b c d
    hac hcd hdb ((Icc_subset_Icc h0a.le hbT.le).trans hKD)
    α O₁ O₂ hO₁ hO₁c hO₁s hO₂ hO₂O₁
  choose Cs hCs hsource using restricted_source_time hle₁ (isOpen_Ioo.prod hO₁)
    ρ (hρ.mono (hs₁.trans hopen)) hρb
    ((coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed
      hρ [none]).mono_measure hle₁)
  have hNc0 : 0 ≤ Nc := zero_le_one.trans hNc
  refine ⟨Nt * (Nc + Cs * (Nc + 1) + 1), by positivity, ?_⟩
  intro v f U DU F Dt Ft Hess Mixed hw hH ht hM hFt
  have hdata := hchart v f
  have hnorm := hdata.1
  have hDU (i) : HasProductWeakDerivative μ (Ioo (0 : ℝ) T ×ˢ O) (DU i) U (some i) :=
    product_weak_derivative_of_slice i (hdata.2.2.2.2.1.mono fun _ ht => ht i)
  let S := scalarLpMultiplier hρb F
  have hS : S =ᵐ[μ] fun p => ρ p * F p := scalarLpMultiplier_coeFn hρb F
  have hweak := physical_weighted_equation (isOpen_Ioo.prod hO) ρ A
    (fun i j => (hA i j).continuousOn.mono hopen) U F S DU hS
    (fun φ hφ hc hs => (hdata.2.2.2.2.2 hw φ hφ hc hs).2.2.2)
  choose St hStn hSt using hsource F S Ft hS hFt
  let U₁ := smallerLp hle₁ U
  let D₁ := fun i => smallerLp hle₁ (DU i)
  let S₁ := smallerLp hle₁ S
  have hDU₁ (i) := restrict_weak_lp hle₁ hrest₁ hs₁ hk₁ U (DU i) (some i) (hDU i)
  have hH₁ (i j) := product_weak_derivative_congr (hH i j)
    (smallerLp_coeFn hle₁ (DU i)).symm EventuallyEq.rfl
  have ht₁ := product_weak_derivative_congr ht (smallerLp_coeFn hle₁ U).symm EventuallyEq.rfl
  have hM₁ (i) := product_weak_derivative_congr (hM i)
    (smallerLp_coeFn hle₁ (DU i)).symm EventuallyEq.rfl
  have hweak₁ := weighted_chart_equation_restrict hle₁ hrest₁ hs₁ hk₁ ρ A U S DU hweak
  choose HessT Dtt hn hspace htime htt using
    htemporal U₁ Dt S₁ St D₁ Mixed Hess hDU₁ hH₁ hM₁ hSt ht₁ hweak₁
  refine ⟨HessT, Dtt, ?_, hspace, htime, htt⟩
  let B₀ := ‖v‖ ^ 2 + ‖f‖ ^ 2
  let B := B₀ + ‖Dt‖ ^ 2 + ‖Ft‖ ^ 2 +
    (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2
  have hHn : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMn : 0 ≤ ∑ i, ‖Mixed i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDn : 0 ≤ ∑ i, ‖DU i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB₀B : B₀ ≤ B := by dsimp only [B]; linarith [sq_nonneg ‖Dt‖, sq_nonneg ‖Ft‖]
  have hNcB := mul_le_mul_of_nonneg_left hB₀B hNc0
  have hFn : ‖F‖ ^ 2 ≤ Nc * B := by
    linarith only [hnorm, hNcB, sq_nonneg ‖U‖, hDn]
  have hFtn : ‖Ft‖ ^ 2 ≤ B := by
    dsimp only [B, B₀]
    linarith [sq_nonneg ‖v‖, sq_nonneg ‖f‖, sq_nonneg ‖Dt‖]
  have hStbound : ‖St‖ ^ 2 ≤ Cs * (Nc + 1) * B := by
    have hh := hStn.trans (mul_le_mul_of_nonneg_left (add_le_add hFn hFtn) hCs)
    nlinarith only [hh]
  have hU₁n := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁ U) 2
  have hD₁n := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle₁ (DU i)) 2)
  have htail : ‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) +
      (∑ i, ‖Mixed i‖ ^ 2) ≤ B := by
    dsimp only [B, B₀]
    linarith [sq_nonneg ‖v‖, sq_nonneg ‖f‖, sq_nonneg ‖Ft‖]
  have hinput : ‖U₁‖ ^ 2 + ‖Dt‖ ^ 2 + ‖St‖ ^ 2 + (∑ i, ‖D₁ i‖ ^ 2) +
      (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + (∑ i, ‖Mixed i‖ ^ 2) ≤
        (Nc + Cs * (Nc + 1) + 1) * B := by
    dsimp only [U₁, D₁]
    nlinarith only [hU₁n, hD₁n, hnorm, hNcB, hStbound, htail, sq_nonneg ‖F‖]
  exact (hn.trans (mul_le_mul_of_nonneg_left hinput hNt)).trans_eq (by ring)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
