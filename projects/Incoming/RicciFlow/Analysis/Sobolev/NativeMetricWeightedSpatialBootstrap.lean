/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeMetricWeightedInteriorRegularity

/-! # Third spatial and mixed derivatives for smooth moving metrics: contract -/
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

/-- Third spatial and mixed weak derivatives of the same weighted chart solution. -/
def nativeMetricWeightedSpatialBootstrapContract
    (g : ℝ → SmoothRiemannianMetric I M) (a b c d : ℝ)
    (α : M) (O O₀ : Set Eucl) : Prop :=
  let μ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
  let μ₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  ∃ N : ℝ, 0 ≤ N ∧ ∀ (U Dt F : Lp ℝ 2 μ)
    (DU DF : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
    (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
    (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (DU i) U (some i)) →
    (∀ i j, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (Hess i j) (DU i) (some j)) →
    (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (DF i) F (some i)) →
    HasProductWeakDerivative μ (Ioo a b ×ˢ O) Dt U none →
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, F p * φ p ∂μ) →
    ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
    ∃ Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      ((∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2) ≤
        N * (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
          ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ i, ‖DF i‖ ^ 2) ∧
      (∀ i j k, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
        (Third i j k) (fun p => Hess i j p) (some k)) ∧
      (∀ i, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
        (Mixed i) (fun p => DU i p) none) ∧
      ∀ i, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
        (Mixed i) (fun p => Dt p) (some i)

open private differentiated_chart_packet compact_coefficient_jets finite_data_square_bound
  native_chart_coefficients from RicciFlow.Analysis.Sobolev.ScalarWeakBoundarySpatialBootstrap
open private product_spatial_derivative_ae product_weak_derivative_of_slice
  product_weak_derivative_comm product_weak_derivative_restrict product_weak_derivative_congr
  smallerLp smallerLp_coeFn inner_product_measure from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma third_mixed_norm {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Cs Ch Csum : ℝ} (hCh : 0 ≤ Ch) (hCsum : 0 ≤ Csum)
    (U Dt : X) (DU DF : ι → X) (Hess : ι → ι → X) (S : ι → X)
    (P : ι → ι → ι → Y) (Mixed : ι → Y)
    (hS : ∀ k, ‖S k‖ ≤ Cs *
      (‖DF k‖ + ‖U‖ + ‖Dt‖ + ∑ i, ‖DU i‖ + ∑ i, ∑ j, ‖Hess i j‖))
    (hP : ∀ k, ‖Mixed k‖ ^ 2 + (∑ i, ∑ j, ‖P k i j‖ ^ 2) ≤
      Ch * (‖S k‖ ^ 2 + ‖DU k‖ ^ 2 + ∑ i, ‖Hess i k‖ ^ 2))
    (hsum : ∀ (x y z : ℝ) (v : ι → ℝ) (w : ι → ι → ℝ),
      (x + y + z + ∑ i, v i + ∑ i, ∑ j, w i j) ^ 2 ≤
        Csum * (x ^ 2 + y ^ 2 + z ^ 2 + ∑ i, v i ^ 2 + ∑ i, ∑ j, w i j ^ 2)) :
    ((∑ i, ∑ j, ∑ k, ‖P j i k‖ ^ 2) + ∑ i, ‖Mixed i‖ ^ 2) ≤
      Ch * (Cs ^ 2 * Csum * (Fintype.card ι + 1) + 1) *
        (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
          ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ k, ‖DF k‖ ^ 2) := by
  classical
  let B := ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2
  let D := ∑ k, ‖DF k‖ ^ 2
  have hB : 0 ≤ B := by positivity
  have hSn (k) : ‖S k‖ ^ 2 ≤ Cs ^ 2 * Csum * (‖DF k‖ ^ 2 + B) := by
    have hn := pow_le_pow_left₀ (norm_nonneg (S k)) (hS k) 2
    have hs := mul_le_mul_of_nonneg_left
      (hsum ‖DF k‖ ‖U‖ ‖Dt‖ (fun i => ‖DU i‖) (fun i j => ‖Hess i j‖)) (sq_nonneg Cs)
    dsimp only [B]
    nlinarith only [hn, hs]
  have hSnSum : (∑ k, ‖S k‖ ^ 2) ≤
      Cs ^ 2 * Csum * (D + Fintype.card ι * B) := by
    have hh := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hSn k)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hh
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D] using hh
  have hSall : (∑ k, ‖S k‖ ^ 2) ≤
      Cs ^ 2 * Csum * (Fintype.card ι + 1) * (B + D) := by
    have hh : D + Fintype.card ι * B ≤ (Fintype.card ι + 1 : ℝ) * (B + D) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card ι by positivity)
        (show 0 ≤ D by positivity)]
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg Cs) hCsum)
    nlinarith only [hSnSum, ht]
  have hall := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hP k)
  have hPsum : (∑ k, ∑ i, ∑ j, ‖P k i j‖ ^ 2) = ∑ i, ∑ k, ∑ j, ‖P k i j‖ ^ 2 :=
    Finset.sum_comm
  have hHsum : (∑ k, ∑ i, ‖Hess i k‖ ^ 2) = ∑ i, ∑ k, ‖Hess i k‖ ^ 2 :=
    Finset.sum_comm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hPsum, hHsum] at hall
  have htail : (∑ i, ‖DU i‖ ^ 2) + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ B + D := by
    dsimp only [B]
    linarith [sq_nonneg ‖U‖, sq_nonneg ‖Dt‖, show 0 ≤ D by positivity]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hSall htail) hCh
  change _ ≤ _ * (B + D)
  nlinarith only [hall, hh]

private lemma restricted_mixed_comm {n : ℕ}
    {a b c d : ℝ} {O O₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hac : a ≤ c) (hdb : d ≤ b) (hO : O₀ ⊆ O)
    (U Dt : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (DU : Fin n → Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Mixed : Fin n → Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (hU : ∀ i, HasProductWeakDerivative
      ((volume.restrict (Icc a b)).prod (volume.restrict O)) (Ioo a b ×ˢ O)
      (DU i) U (some i))
    (ht : HasProductWeakDerivative ((volume.restrict (Icc a b)).prod (volume.restrict O))
      (Ioo a b ×ˢ O) Dt U none)
    (hM : ∀ i, HasProductWeakDerivative
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)) (Ioo c d ×ˢ O₀)
      (Mixed i) (fun p => DU i p) none) :
    ∀ i, HasProductWeakDerivative
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)) (Ioo c d ×ˢ O₀)
      (Mixed i) (fun p => Dt p) (some i) := by
  have hle := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac hdb) (le_rfl : volume ≤ volume))
    (Measure.restrict_mono hO (le_rfl : volume ≤ volume))
  have hrest : (volume.restrict (Icc c d)).prod (volume.restrict O₀) =
      ((volume.restrict (Icc a b)).prod (volume.restrict O)).restrict (Icc c d ×ˢ O₀) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset (Icc_subset_Icc hac hdb),
      Measure.restrict_restrict_of_subset hO]
  have hs := Set.prod_mono (Ioo_subset_Ioo hac hdb) hO
  have hk := Set.prod_mono (Ioo_subset_Icc_self (a := c) (b := d)) (Subset.rfl (s := O₀))
  have hD (i) := product_weak_derivative_restrict hs hk (hU i)
  have hT := product_weak_derivative_restrict hs hk ht
  rw [← hrest] at hT
  intro i
  have hd := hD i
  rw [← hrest] at hd
  have hd' := product_weak_derivative_congr hd EventuallyEq.rfl
    (smallerLp_coeFn hle (DU i)).symm
  have ht' := product_weak_derivative_congr hT EventuallyEq.rfl
    (smallerLp_coeFn hle Dt).symm
  have hm := product_weak_derivative_congr (hM i)
    (smallerLp_coeFn hle (DU i)).symm EventuallyEq.rfl
  exact product_weak_derivative_congr (product_weak_derivative_comm hd' ht' hm)
    (smallerLp_coeFn hle Dt) EventuallyEq.rfl

/-- Differentiating the actual weighted equation gives third spatial and mixed regularity. -/
theorem native_metric_weighted_spatial_bootstrap
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (hg : MetricFamilySmoothOn T g) (a b c d : ℝ)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hKT : Icc a b ⊆ T.regular)
    (α : M) (O O₀ : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    nativeMetricWeightedSpatialBootstrapContract g a b c d α O O₀ := by
  classical
  unfold nativeMetricWeightedSpatialBootstrapContract
  intro μ μ₀ ρ A
  let Γ := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΓ, hρ, hA, _hne⟩ := native_chart_coefficients hg α
  have hclosed : Icc a b ×ˢ closure O ⊆ Γ := Set.prod_mono hKT hOs
  have hopen : Ioo a b ×ˢ O ⊆ Γ :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hρjet := compact_coefficient_jets hO.measurableSet hOc hΓ hclosed hρ
  have hAjet (i j) := compact_coefficient_jets hO.measurableSet hOc hΓ hclosed (hA i j)
  choose Cs hCs hdiff using differentiated_chart_packet hO isOpen_Ioo A
    (hρ.mono hopen) (fun i j => (hA i j).mono hopen)
    (fun i j k => (hAjet i j).2.1 (0, EuclideanSpace.single k 1))
    (fun i j k => (hAjet i j).2.2 (0, EuclideanSpace.single k 1)
      (0, EuclideanSpace.single j 1))
    (fun k => hρjet.2.1 (0, EuclideanSpace.single k 1))
    (fun k => hρjet.2.2 (0, EuclideanSpace.single k 1) (1, 0))
  choose Ch hCh hsecond using native_metric_weighted_interior_regularity
    g T hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
  choose Csum hCsum hsum using finite_data_square_bound (ι := Fin (Module.finrank ℝ E))
  refine ⟨Ch * (Cs ^ 2 * Csum * (Fintype.card (Fin (Module.finrank ℝ E)) + 1) + 1),
    by positivity, ?_⟩
  intro U Dt F DU DF Hess hDU hHess hDF ht hbase
  have hUs (i) := product_spatial_derivative_ae U (DU i) i (hDU i)
  have hHs (i j) := product_spatial_derivative_ae (DU i) (Hess i j) j (hHess i j)
  have hFs (i) := product_spatial_derivative_ae F (DF i) i (hDF i)
  choose S hSn hDcomm hSeq using hdiff U Dt F DU DF Hess hUs hHs hFs
    (fun φ hφ hc hs => (ht φ hφ hc hs).2.2) hbase
  choose P Mixed hPn hPweak hMweak _hformula using fun k =>
    hsecond (DU k) (S k) (fun i => Hess i k)
      (fun i => product_weak_derivative_of_slice i (hDcomm k i)) (hSeq k)
  refine ⟨fun i j k => P j i k, Mixed,
    third_mixed_norm hCh hCsum U Dt DU DF Hess S P Mixed hSn hPn hsum,
    fun i j k => hPweak j i k, hMweak, ?_⟩
  exact restricted_mixed_comm hac.le hdb.le (subset_closure.trans hO₀O)
    U Dt DU Mixed hDU ht hMweak

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
