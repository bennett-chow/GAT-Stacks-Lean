/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeMetricWeightedInteriorRegularity

/-! # Second temporal and time-Hessian derivatives for smooth moving metrics: contract -/
noncomputable section
open Bundle Manifold MeasureTheory Filter Function Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Second temporal and time-Hessian weak derivatives of the same weighted chart solution. -/
def nativeMetricWeightedTemporalBootstrapContract
    (g : ℝ → SmoothRiemannianMetric I M) (a b c d : ℝ)
    (α : M) (O O₀ : Set Eucl) : Prop :=
  let μ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
  let μ₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  ∃ N : ℝ, 0 ≤ N ∧ ∀ (U Dt F Ft : Lp ℝ 2 μ)
    (DU Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
    (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
    (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (DU i) U (some i)) →
    (∀ i j, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (Hess i j) (DU i) (some j)) →
    (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (Mixed i) (DU i) none) →
    HasProductWeakDerivative μ (Ioo a b ×ˢ O) Ft F none →
    HasProductWeakDerivative μ (Ioo a b ×ˢ O) Dt U none →
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, F p * φ p ∂μ) →
    ∃ HessT : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
    ∃ Dtt : Lp ℝ 2 μ₀,
      (‖Dtt‖ ^ 2 + ∑ i, ∑ j, ‖HessT i j‖ ^ 2) ≤
        N * (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Ft‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
          ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ i, ‖Mixed i‖ ^ 2) ∧
      (∀ i j, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
        (HessT i j) (fun p => Mixed i p) (some j)) ∧
      (∀ i j, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
        (HessT i j) (fun p => Hess i j p) none) ∧
      HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀) Dtt (fun p => Dt p) none

open private compact_coefficient_jets native_chart_coefficients from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundarySpatialBootstrap
open private weighted_derivative_packet product_weak_derivative_comm
  product_weak_derivative_restrict product_weak_derivative_congr smallerLp smallerLp_coeFn from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma temporal_derivative_norm {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Cs Ch : ℝ} (hCs : 0 ≤ Cs) (hCh : 0 ≤ Ch)
    (U Dt Ft S : X) (DU Mixed : ι → X) (Hess : ι → ι → X)
    (Dtt : Y) (HessT : ι → ι → Y)
    (hS : ‖S‖ ^ 2 ≤ Cs * (‖Ft‖ ^ 2 + ‖U‖ ^ 2 + ‖Dt‖ ^ 2 +
      (∑ i, ∑ _j : ι, ‖DU i‖ ^ 2) + ∑ i, ∑ j, ‖Hess i j‖ ^ 2))
    (hT : ‖Dtt‖ ^ 2 + (∑ i, ∑ j, ‖HessT i j‖ ^ 2) ≤
      Ch * (‖S‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖Mixed i‖ ^ 2)) :
    ‖Dtt‖ ^ 2 + (∑ i, ∑ j, ‖HessT i j‖ ^ 2) ≤
      Ch * (Cs * (Fintype.card ι + 1) + 1) *
        (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Ft‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
          ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ i, ‖Mixed i‖ ^ 2) := by
  classical
  let B := ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Ft‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
    ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ i, ‖Mixed i‖ ^ 2
  have hD : 0 ≤ ∑ i, ‖DU i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hH : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hM : 0 ≤ ∑ i, ‖Mixed i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hb : ‖Ft‖ ^ 2 + ‖U‖ ^ 2 + ‖Dt‖ ^ 2 +
      (∑ i, ∑ _j : ι, ‖DU i‖ ^ 2) + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
        (Fintype.card ι + 1 : ℝ) * B := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [B]
    have hh := mul_nonneg hn
      (add_nonneg (add_nonneg (add_nonneg (sq_nonneg ‖U‖) (sq_nonneg ‖Dt‖))
        (sq_nonneg ‖Ft‖)) (add_nonneg hH hM))
    nlinarith only [hh, hD, hM]
  have hs := hS.trans (mul_le_mul_of_nonneg_left hb hCs)
  have ht : ‖Dt‖ ^ 2 + (∑ i, ‖Mixed i‖ ^ 2) ≤ B := by
    dsimp only [B]
    linarith [sq_nonneg ‖U‖, sq_nonneg ‖Ft‖]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hs ht) hCh
  change _ ≤ _ * B
  nlinarith only [hT, hh]

private lemma restricted_time_hessian {n : ℕ}
    {a b c d : ℝ} {O O₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hac : a ≤ c) (hdb : d ≤ b) (hO : O₀ ⊆ O)
    (DU Mixed : Fin n → Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Hess : Fin n → Fin n →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (HessT : Fin n → Fin n →
      Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (hM : ∀ i, HasProductWeakDerivative
      ((volume.restrict (Icc a b)).prod (volume.restrict O)) (Ioo a b ×ˢ O)
      (Mixed i) (DU i) none)
    (hH : ∀ i j, HasProductWeakDerivative
      ((volume.restrict (Icc a b)).prod (volume.restrict O)) (Ioo a b ×ˢ O)
      (Hess i j) (DU i) (some j))
    (hT : ∀ i j, HasProductWeakDerivative
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)) (Ioo c d ×ˢ O₀)
      (HessT i j) (fun p => Mixed i p) (some j)) :
    ∀ i j, HasProductWeakDerivative
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)) (Ioo c d ×ˢ O₀)
      (HessT i j) (fun p => Hess i j p) none := by
  have hle := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac hdb) (le_rfl : volume ≤ volume))
    (Measure.restrict_mono hO (le_rfl : volume ≤ volume))
  have hrest : (volume.restrict (Icc c d)).prod (volume.restrict O₀) =
      ((volume.restrict (Icc a b)).prod (volume.restrict O)).restrict (Icc c d ×ˢ O₀) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset (Icc_subset_Icc hac hdb),
      Measure.restrict_restrict_of_subset hO]
  have hs := Set.prod_mono (Ioo_subset_Ioo hac hdb) hO
  have hk := Set.prod_mono (Ioo_subset_Icc_self (a := c) (b := d)) (Subset.rfl (s := O₀))
  intro i j
  have hm := product_weak_derivative_restrict hs hk (hM i)
  have hh := product_weak_derivative_restrict hs hk (hH i j)
  rw [← hrest] at hm hh
  have hm' := product_weak_derivative_congr hm EventuallyEq.rfl
    (smallerLp_coeFn hle (Mixed i)).symm
  have hh' := product_weak_derivative_congr hh EventuallyEq.rfl
    (smallerLp_coeFn hle (Hess i j)).symm
  have ht := product_weak_derivative_congr (hT i j)
    (smallerLp_coeFn hle (Mixed i)).symm EventuallyEq.rfl
  exact product_weak_derivative_congr (product_weak_derivative_comm hm' hh' ht)
    (smallerLp_coeFn hle (Hess i j)) EventuallyEq.rfl

/-- The time-differentiated weighted equation supplies second time and time-Hessian jets. -/
theorem native_metric_weighted_temporal_bootstrap
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (hg : MetricFamilySmoothOn T g) (a b c d : ℝ)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hKT : Icc a b ⊆ T.regular)
    (α : M) (O O₀ : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    nativeMetricWeightedTemporalBootstrapContract g a b c d α O O₀ := by
  classical
  unfold nativeMetricWeightedTemporalBootstrapContract
  intro μ μ₀ ρ A
  let Γ := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΓ, hρ, hA, _hne⟩ := native_chart_coefficients hg α
  have hclosed : Icc a b ×ˢ closure O ⊆ Γ := Set.prod_mono hKT hOs
  have hopen : Ioo a b ×ˢ O ⊆ Γ :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hρjet := compact_coefficient_jets hO.measurableSet hOc hΓ hclosed hρ
  have hAjet (i j) := compact_coefficient_jets hO.measurableSet hOc hΓ hclosed (hA i j)
  choose Cs hCs hdiff using weighted_derivative_packet
    (isOpen_Ioo.prod hO) A none (hρ.mono hopen) (fun i j => (hA i j).mono hopen)
    (fun i j => (hAjet i j).2.1 (1, 0))
    (fun i j => (hAjet i j).2.2 (1, 0) (0, EuclideanSpace.single j 1))
    (hρjet.2.1 (1, 0)) (hρjet.2.2 (1, 0) (1, 0))
  choose Ch hCh hsecond using native_metric_weighted_interior_regularity
    g T hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
  refine ⟨Ch * (Cs * (Fintype.card (Fin (Module.finrank ℝ E)) + 1) + 1),
    by positivity, ?_⟩
  intro U Dt F Ft DU Mixed Hess hDU hHess hMixed hFt ht hbase
  choose S _hSformula hSn hSeq using hdiff U Dt Dt F Ft DU Mixed Hess
    ht ht hMixed hHess hFt hbase
  have hMD (i) := product_weak_derivative_comm (hDU i) ht (hMixed i)
  choose HessT Dtt hTn hTspace hDtt _hDttformula using hsecond Dt S Mixed hMD hSeq
  exact ⟨HessT, Dtt, temporal_derivative_norm hCs hCh U Dt Ft S DU Mixed Hess
    Dtt HessT hSn hTn, hTspace,
    restricted_time_hessian hac.le hdb.le (subset_closure.trans hO₀O)
      DU Mixed Hess HessT hMixed hHess hTspace, hDtt⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
