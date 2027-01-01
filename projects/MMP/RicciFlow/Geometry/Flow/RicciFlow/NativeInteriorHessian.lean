/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVolumeRemoval
import RicciFlow.Analysis.Sobolev.NativeMetricWeakInteriorRegularity

/-! # Interior L² regularity on a moving chart -/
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

/-- Interior regularity of a normalized product equation with a prescribed
spatial weak gradient. The estimate is uniform in the scalar, gradient and source. -/
def nativeInteriorHessianContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ T : RealTimeInterval, MetricFamilySmoothOn T g →
    ∀ a b : ℝ, Icc a b ⊆ T.regular →
    ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) β →
      ∀ c d : ℝ, a < c → c < d → d < b →
      ∀ V : Set Eucl, IsOpen V → closure V ⊆ O →
      let ν := (volume.restrict (Icc c d)).prod (volume.restrict V)
      let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
      let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) β p.2
      let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) β i j p.2
      ∃ N : ℝ, 0 ≤ N ∧
      ∀ (U H₀ : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
        (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * D i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) -
              ∫ p, (ρ p * H₀ p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂μ) →
        ∃ (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν) (L : Lp ℝ 2 ν),
          (‖L‖ ^ 2 + (∑ i, ∑ j, ‖B i j‖ ^ 2) ≤
            N * (‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + ‖H₀‖ ^ 2)) ∧
          (∀ i j, HasProductWeakDerivative ν (Ioo c d ×ˢ V) (B i j) (D i) (some j)) ∧
          HasProductWeakDerivative ν (Ioo c d ×ˢ V) L U none ∧
          L =ᵐ[ν] fun p => (ρ p)⁻¹ * (∑ i, ∑ j, (A i j p * B i j p +
            fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) * D i p)) + H₀ p

open private square_sum_with_scalar_le smallerLp smallerLp_coeFn smallerLp_norm
  inner_product_measure normalized_chart_equation_restrict normalized_chart_equation_congr
  NormalizedChartEquation product_weak_derivative_of_slice product_weak_derivative_congr from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma lift_square_cost {ι : Type*} [Fintype ι]
    {C N w f x z : ℝ} {v : ι → ℝ} (hw : 0 ≤ w) (hf : 0 ≤ f) (hN : 0 ≤ N)
    (h : w ≤ C * (x + ∑ i, v i)) (h' : f ≤ z) :
    N * (w ^ 2 + f ^ 2) ≤ N * (C ^ 2 * (Fintype.card ι + 1 : ℝ) + 1) *
      (x ^ 2 + (∑ i, v i ^ 2) + z ^ 2) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hN
  have hh := pow_le_pow_left₀ hw h 2
  rw [mul_pow] at hh
  have hsq := hh.trans (mul_le_mul_of_nonneg_left (square_sum_with_scalar_le x v) (sq_nonneg C))
  rw [← mul_assoc] at hsq
  let K := C ^ 2 * (Fintype.card ι + 1 : ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  have hy : 0 ≤ x ^ 2 + ∑ i, v i ^ 2 := by positivity
  have hz := pow_le_pow_left₀ hf h' 2
  rw [add_mul, one_mul]
  exact add_le_add (hsq.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg z)) hk)) (hz.trans (le_add_of_nonneg_left hy))

private lemma transfer_partial {n : ℕ} {c d : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hle : (volume.restrict (Icc c d)).prod (volume.restrict V) ≤ μ)
    (D : Lp ℝ 2 μ) (B : Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict V)))
    (j : Fin n) (h : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun y => B (t, y)) (fun y => D (t, y)) V) :
    HasProductWeakDerivative ((volume.restrict (Icc c d)).prod (volume.restrict V))
      (Ioo c d ×ˢ V) B D (some j) := by
  refine product_weak_derivative_congr
    (product_weak_derivative_of_slice (U := smallerLp hle D) (D := B) j ?_)
    (smallerLp_coeFn hle D) EventuallyEq.rfl
  filter_upwards [h, Measure.ae_ae_of_ae_prod (smallerLp_coeFn hle D)] with t ht he
  exact ht.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl

/-- Gain one time and two spatial derivatives on an interior cylinder.
The reference metric for the lift is a single slice of the given family. -/
theorem native_interior_hessian (g : ℝ → SmoothRiemannianMetric I M) :
    nativeInteriorHessianContract g := by
  intro T hg a b ht β O ho hc hs c d hac hcd hdb V hV hVO ν μ ρ A
  have hVc := hc.of_isClosed_subset isClosed_closure (hVO.trans subset_closure)
  obtain ⟨O₁, h1, hv1, h1O, h1c⟩ := exists_open_between_and_isCompact_closure hVc ho hVO
  have h1s := h1O.trans (subset_closure.trans hs)
  have hsub := subset_closure.trans h1O
  have hab := hac.trans (hcd.trans hdb)
  let q := g a
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let μ₁ := τ.prod (volume.restrict O₁)
  have hle : μ₁ ≤ μ := Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
  have hle' : ν ≤ μ₁ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hv1) le_rfl)
  obtain ⟨C, _, hlift⟩ := native_interior_chart_lift q β O ho hc hs O₁ h1 h1c h1s h1O
  obtain ⟨N, hN, hreg⟩ := native_metric_weak_interior_regularity q g T hg a b hab ht
    β O₁ h1 h1c h1s c d hac hdb V hV hv1
  have hN' := zero_le_one.trans hN
  refine ⟨N * (C ^ 2 * (Fintype.card (Fin (Module.finrank ℝ E)) + 1 : ℝ) + 1),
    by positivity, ?_⟩
  intro U H₀ D hD hw
  obtain ⟨w, hwn, hu, hd⟩ := hlift a b hab U D hD
  let Q := (chartRestrictionLp q β h1.measurableSet h1c h1s 2).comp (scalarH1ToL2 q)
  let P := fun i => scalarChartPartial q β h1 h1c h1s i
  let U' := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 τ w)
  let D' := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((P i).compLpL 2 τ w)
  have he := normalized_chart_equation_restrict hle
    (inner_product_measure (Subset.rfl : Icc a b ⊆ Icc a b) hsub)
    (Set.prod_mono (Subset.rfl : Ioo a b ⊆ Ioo a b) hsub)
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl) ρ A U H₀ D hw
  have he' : NormalizedChartEquation μ₁ (Ioo a b ×ˢ O₁) ρ A U' D' (smallerLp hle H₀) :=
    normalized_chart_equation_congr (Lp.ext ((smallerLp_coeFn hle U).trans hu.symm))
      rfl (fun i => Lp.ext ((smallerLp_coeFn hle (D i)).trans (hd i).symm)) he
  have htt := native_volume_removal g T hg a b ht β O₁ h1 h1c h1s U' (smallerLp hle H₀) D' he'
  obtain ⟨B, L, hbound, hB, _, hformula, hL⟩ := hreg w (smallerLp hle H₀) htt
  refine ⟨B, L, hbound.trans (lift_square_cost (norm_nonneg w) (norm_nonneg _)
    hN' hwn (smallerLp_norm hle H₀)), ?_, ?_, ?_⟩
  · intro i j
    exact product_weak_derivative_congr (transfer_partial hle' (D' i) (B i j) j (hB i j))
      (ae_mono hle' (hd i)) EventuallyEq.rfl
  · exact product_weak_derivative_congr
      (show HasProductWeakDerivative ν (Ioo c d ×ˢ V) L U' none from hL)
      (ae_mono hle' hu) EventuallyEq.rfl
  · have heq : ∀ᵐ p ∂ν, ∀ i, D' i p = D i p :=
      ae_all_iff.mpr fun i => ae_mono hle' (hd i)
    filter_upwards [hformula, ae_mono hle' (smallerLp_coeFn hle H₀), heq] with p hp hf hh
    change L p = (ρ p)⁻¹ * (∑ i, ∑ j, (A i j p * B i j p +
      fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) * D' i p)) +
        smallerLp hle H₀ p at hp
    simpa only [hf, hh] using hp

end DifferentialGeometry.PDE.RicciFlow
end
