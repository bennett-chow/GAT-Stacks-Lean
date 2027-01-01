/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeMetricWeightedInteriorRegularity

/-! # Arbitrary-order scalar regularity for the actual smooth moving metric -/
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

/-- Finite-order interior jets with the actual metric, measure and normalized source. -/
def nativeMetricJetEstimateContract (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) : Prop :=
  ∀ (_hg : MetricFamilySmoothOn T g) (a b c d : ℝ), a < c → c < d → d < b →
    Icc a b ⊆ T.regular →
    ∀ (α : M) (O O₀ : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α → IsOpen O₀ → closure O₀ ⊆ O →
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    let B := fun i j p => (ρ p)⁻¹ * A i j p
    let bvec := fun i (p : ℝ × Eucl) => (ρ p)⁻¹ *
      ∑ j, fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (U : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (HJ : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p *
            fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
          ∫ p, (ρ p * HJ [] p + fderiv ℝ ρ p (jetDirection none) * U p) * φ p ∂μ) →
      HasProductWeakJet m μ (Ioo a b ×ˢ O) (HJ []) HJ →
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ∃ Hess : List (JetDirection (Module.finrank ℝ E)) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        HasProductWeakJet (m + 1) μ₀ (Ioo c d ×ˢ O₀) (fun p => U p) J ∧
        (∀ i, J [some i] =ᵐ[μ₀] D i) ∧
        (∀ z, z.length ≤ m → ∀ i j,
          HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
            (Hess z i j) (J (some i :: z)) (some j)) ∧
        (∀ i j, HasProductWeakJet m μ₀ (Ioo c d ×ˢ O₀)
          (Hess [] i j) (fun z => Hess z i j)) ∧
        (J [none] =ᵐ[μ₀] fun p => (∑ i, ∑ j, B i j p * Hess [] i j p) +
          (∑ i, bvec i p * D i p) + HJ [] p) ∧
        productJetNormSq (m + 1) J +
          (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤
            N * (‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq m HJ)

open private FixedJetEstimate JetDirectionalEquations LocalJetPacket NormalizedChartEquation
  WeightedChartEquation coefficient_jet_bounded_on_cylinder directional_source_family firstJet
  firstJet_norm_bound firstJet_weak hessian_jet_weak inner_product_measure
  jet_direction_equation jet_directional_equations_smaller jet_next_from_estimates
  native_chart_coefficients normalized_chart_equation_congr normalized_chart_equation_restrict
  productJetNormSq_mono productJetNormSq_nonneg productJetNormSq_restrict_le
  product_measure_ae_interior product_spatial_derivative_ae product_weak_derivative_congr
  product_weak_derivative_of_slice product_weak_jet_of_self product_weak_jet_restrict
  scalarLpMultiplier scalarLpMultiplier_coeFn smallerLp smallerLp_coeFn smallerLp_comp
  smallerLp_norm smaller_weak_partial wordCount wordCount_nonneg
  word_norm_sq_le_productJetNormSq from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private def SmoothMetricJetEstimate (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) : Prop :=
  ∀ (_hg : MetricFamilySmoothOn T g) (a b c d : ℝ), a < c → c < d → d < b →
    Icc a b ⊆ T.regular →
    ∀ (α : M) (O O₀ : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α → IsOpen O₀ → closure O₀ ⊆ O →
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    let B := fun i j p => (ρ p)⁻¹ * A i j p
    let bvec := fun i (p : ℝ × Eucl) => (ρ p)⁻¹ *
      ∑ j, fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (U : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (HJ : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
      NormalizedChartEquation μ (Ioo a b ×ˢ O) ρ A U D (HJ []) →
      HasProductWeakJet m μ (Ioo a b ×ˢ O) (HJ []) HJ →
      ∃ hle : μ₀ ≤ μ,
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ∃ Hess : List (JetDirection (Module.finrank ℝ E)) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        LocalJetPacket m μ₀ (Ioo c d ×ˢ O₀) (smallerLp hle U) (smallerLp hle (HJ []))
          (fun i => smallerLp hle (D i)) B bvec J Hess ∧
        productJetNormSq (m + 1) J +
          (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤
            N * (‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq m HJ)

private lemma smooth_metric_jet_zero
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    SmoothMetricJetEstimate 0 g T := by
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O μ μ₀ ρ A B bvec
  have hle : μ₀ ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl)
  obtain ⟨hΓ, hρ, _hA, _hne⟩ := native_chart_coefficients hg α
  have hsub := Set.prod_mono hKT hOs
  have hρb : MemLp ρ ∞ μ := coefficient_jet_bounded_on_cylinder
    hO.measurableSet hOc hΓ hsub hρ []
  have hrt : MemLp (fun p => fderiv ℝ ρ p (jetDirection none)) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub hρ [none]
  let Mr := scalarLpMultiplier hρb
  let Mt := scalarLpMultiplier hrt
  choose Nh hNh hlocal using native_metric_weighted_interior_regularity g T hg
    a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
  let Cjet : ℝ := ∑ k ∈ Finset.range 2,
    (Fintype.card (Fin k → JetDirection (Module.finrank ℝ E)) : ℝ)
  let Cs := 2 * (‖Mr‖ ^ 2 + ‖Mt‖ ^ 2)
  have hCjet : 0 ≤ Cjet := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hCs : 0 ≤ Cs := by positivity
  refine ⟨(Cjet + 1) * (1 + Nh * (Cs + 1)), by positivity, ?_⟩
  intro U D HJ hD hweak _hHJ
  let S := Mr (HJ []) + Mt U
  have hS : S =ᵐ[μ] fun p => ρ p * HJ [] p + fderiv ℝ ρ p (jetDirection none) * U p := by
    filter_upwards [Lp.coeFn_add (Mr (HJ [])) (Mt U), scalarLpMultiplier_coeFn hρb (HJ []),
      scalarLpMultiplier_coeFn hrt U] with p hp hr ht
    exact hp.trans (congrArg₂ (· + ·) hr ht)
  have hw : WeightedChartEquation μ (Ioo a b ×ˢ O) ρ A U D S := by
    intro φ hφ hc hs
    refine (hweak φ hφ hc hs).trans ?_
    congr 1
    exact integral_congr_ae (hS.symm.mono fun p hp => congrArg (· * φ p) hp)
  obtain ⟨Hess, Dt, hreg, hH, htime, hTf⟩ := hlocal U S D hD hw
  have hs (i) := smaller_weak_partial
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl) hO₀
    (subset_closure.trans hO₀O) U (D i) i (product_spatial_derivative_ae U (D i) i (hD i))
  let J := firstJet (smallerLp hle U) Dt (fun i => smallerLp hle (D i))
  have htime₀ := product_weak_derivative_congr htime
    (smallerLp_coeFn hle U).symm EventuallyEq.rfl
  have hJ := firstJet_weak (smallerLp hle U) Dt (fun i => smallerLp hle (D i)) htime₀
    (fun i => product_weak_derivative_of_slice i (hs i))
  have hclosed : ∀ᵐ p ∂μ₀, p ∈ Icc a b ×ˢ closure O := by
    apply ae_mono hle
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod isClosed_closure.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact ⟨ht, subset_closure hy⟩
  have hTf₀ : Dt =ᵐ[μ₀] fun p => (∑ i, ∑ j, B i j p * Hess i j p) +
      (∑ i, bvec i p * smallerLp hle (D i) p) + smallerLp hle (HJ []) p := by
    filter_upwards [hTf, ae_mono hle hS, smallerLp_coeFn hle (HJ []),
      ae_all_iff.mpr (fun i => smallerLp_coeFn hle (D i)), hclosed] with p ht hs hh hd hp
    rw [ht, hs, hh]
    simp only [hd]
    have hn : ρ p ≠ 0 := (densityOnEuclid_pos (g p.1) α (hOs hp.2)).ne'
    dsimp only [B, bvec, ρ, A, jetDirection] at hn ⊢
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    field_simp
    ring
  refine ⟨hle, J, fun _ => Hess, ?_, ?_⟩
  · refine ⟨hJ, fun _ => rfl, ?_, hTf₀⟩
    intro w hw i j
    have hz : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact product_weak_derivative_congr (hH i j)
      (smallerLp_coeFn hle (D i)).symm EventuallyEq.rfl
  · let Z := ‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq 0 HJ
    have hDn : 0 ≤ ∑ i, ‖D i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hUn : ‖U‖ ^ 2 ≤ Z := by
      dsimp only [Z]; linarith only [hDn, productJetNormSq_nonneg 0 HJ]
    have hHn : ‖HJ []‖ ^ 2 ≤ Z := by
      have hh := word_norm_sq_le_productJetNormSq HJ [] (by simp : [].length ≤ 0)
      dsimp only [Z]; linarith only [hh, hDn, sq_nonneg ‖U‖]
    have hSn : ‖S‖ ^ 2 ≤ Cs * Z := by
      have hn : ‖S‖ ≤ ‖Mr‖ * ‖HJ []‖ + ‖Mt‖ * ‖U‖ :=
        (norm_add_le _ _).trans (add_le_add (Mr.le_opNorm _) (Mt.le_opNorm _))
      have hsq := pow_le_pow_left₀ (norm_nonneg S) hn 2
      have h₁ := mul_le_mul_of_nonneg_left hHn (sq_nonneg ‖Mr‖)
      have h₂ := mul_le_mul_of_nonneg_left hUn (sq_nonneg ‖Mt‖)
      dsimp only [Cs]
      nlinarith only [hsq, h₁, h₂, sq_nonneg (‖Mr‖ * ‖HJ []‖ - ‖Mt‖ * ‖U‖)]
    have hbase : ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2 ≤ Z :=
      le_add_of_nonneg_right (productJetNormSq_nonneg 0 HJ)
    have hregZ : ‖Dt‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2 ≤ (Nh * (Cs + 1)) * Z := by
      calc
        _ ≤ Nh * (‖S‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := hreg
        _ ≤ Nh * (Cs * Z + Z) := mul_le_mul_of_nonneg_left
          (by linarith only [hSn, hbase]) hNh
        _ = _ := by ring
    have hrestr : ‖smallerLp hle U‖ ^ 2 + ∑ i, ‖smallerLp hle (D i)‖ ^ 2 ≤ Z :=
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2)
        (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (D i)) 2)).trans hbase
    have hHpos : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hj := firstJet_norm_bound 1 (smallerLp hle U) Dt (fun i => smallerLp hle (D i))
    have htop : productJetNormSq 1 J + ∑ i, ∑ j, ‖Hess i j‖ ^ 2 ≤
        (Cjet + 1) * (1 + Nh * (Cs + 1)) * Z := by
      have hmid : ‖smallerLp hle U‖ ^ 2 + ‖Dt‖ ^ 2 +
          (∑ i, ‖smallerLp hle (D i)‖ ^ 2) ≤ (1 + Nh * (Cs + 1)) * Z := by
        nlinarith only [hrestr, hregZ, hHpos]
      have ht := hj.trans (mul_le_mul_of_nonneg_left hmid hCjet)
      have hHupper : (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ (1 + Nh * (Cs + 1)) * Z := by
        have hZ : 0 ≤ Z := add_nonneg (add_nonneg (sq_nonneg _) hDn)
          (productJetNormSq_nonneg 0 HJ)
        nlinarith only [hregZ, sq_nonneg ‖Dt‖, hZ]
      exact (add_le_add ht hHupper).trans_eq (by ring)
    simpa only [Z, productJetNormSq, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Fintype.sum_unique, List.ofFn_zero] using htop

omit [T2Space M] [SigmaCompactSpace M] in
private lemma smooth_metric_jet_succ {m : ℕ}
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (ih : SmoothMetricJetEstimate m g T) : SmoothMetricJetEstimate (m + 1) g T := by
  classical
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O μ μ₀ ρ A B bvec
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  obtain ⟨O₂, hO₂, h02, h2O, hO₂c⟩ := exists_open_between_and_isCompact_closure hO₀c hO hO₀O
  obtain ⟨O₁, hO₁, h21, h1O, hO₁c⟩ := exists_open_between_and_isCompact_closure hO₂c hO h2O
  let a₁ := (a + c) / 2
  let a₂ := (a₁ + c) / 2
  let b₁ := (d + b) / 2
  let b₂ := (d + b₁) / 2
  have haa₁ : a < a₁ := by dsimp only [a₁]; linarith only [hac]
  have ha₁a₂ : a₁ < a₂ := by dsimp only [a₂, a₁]; linarith only [hac]
  have ha₂c : a₂ < c := by dsimp only [a₂, a₁]; linarith only [hac]
  have hdb₂ : d < b₂ := by dsimp only [b₂, b₁]; linarith only [hdb]
  have hb₂b₁ : b₂ < b₁ := by dsimp only [b₂, b₁]; linarith only [hdb]
  have hb₁b : b₁ < b := by dsimp only [b₁]; linarith only [hdb]
  have ha₁b₁ := ha₁a₂.trans (ha₂c.trans (hcd.trans (hdb₂.trans hb₂b₁)))
  have ha₂b₂ := ha₂c.trans (hcd.trans hdb₂)
  have ht10 : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc haa₁.le hb₁b.le
  have ht21 : Icc a₂ b₂ ⊆ Icc a₁ b₁ := Icc_subset_Icc ha₁a₂.le hb₂b₁.le
  have ht02 : Icc c d ⊆ Icc a₂ b₂ := Icc_subset_Icc ha₂c.le hdb₂.le
  have hx10 : O₁ ⊆ O := subset_closure.trans h1O
  have hx21 : O₂ ⊆ O₁ := subset_closure.trans h21
  have hx02 : O₀ ⊆ O₂ := subset_closure.trans h02
  have hO₁s : closure O₁ ⊆ Chart.chartTargetEuclid (I := I) α :=
    h1O.trans (subset_closure.trans hOs)
  have hO₂s : closure O₂ ⊆ Chart.chartTargetEuclid (I := I) α :=
    h21.trans (subset_closure.trans hO₁s)
  let μ₁ := (volume.restrict (Icc a₁ b₁)).prod (volume.restrict O₁)
  let μ₂ := (volume.restrict (Icc a₂ b₂)).prod (volume.restrict O₂)
  let Ω₁ := Ioo a₁ b₁ ×ˢ O₁
  let Ω₂ := Ioo a₂ b₂ ×ˢ O₂
  have h10 : μ₁ ≤ μ := Measure.prod_mono (Measure.restrict_mono ht10 le_rfl)
    (Measure.restrict_mono hx10 le_rfl)
  have h21μ : μ₂ ≤ μ₁ := Measure.prod_mono (Measure.restrict_mono ht21 le_rfl)
    (Measure.restrict_mono hx21 le_rfl)
  have h02μ : μ₀ ≤ μ₂ := Measure.prod_mono (Measure.restrict_mono ht02 le_rfl)
    (Measure.restrict_mono hx02 le_rfl)
  have he10 : μ₁ = μ.restrict (Icc a₁ b₁ ×ˢ O₁) := inner_product_measure ht10 hx10
  have he21 : μ₂ = μ₁.restrict (Icc a₂ b₂ ×ˢ O₂) := inner_product_measure ht21 hx21
  have he02 : μ₀ = μ₂.restrict (Icc c d ×ˢ O₀) := inner_product_measure ht02 hx02
  have ho10 : Ω₁ ⊆ Ioo a b ×ˢ O := Set.prod_mono (Ioo_subset_Ioo haa₁.le hb₁b.le) hx10
  have ho21 : Ω₂ ⊆ Ω₁ := Set.prod_mono (Ioo_subset_Ioo ha₁a₂.le hb₂b₁.le) hx21
  have ho02 : Ioo c d ×ˢ O₀ ⊆ Ω₂ := Set.prod_mono (Ioo_subset_Ioo ha₂c.le hdb₂.le) hx02
  have hk10 : Ω₁ ⊆ Icc a₁ b₁ ×ˢ O₁ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hk21 : Ω₂ ⊆ Icc a₂ b₂ ×ˢ O₂ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hk02 : Ioo c d ×ˢ O₀ ⊆ Icc c d ×ˢ O₀ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have firstEstimate := ih hg a b a₁ b₁ haa₁ ha₁b₁ hb₁b hKT
    α O O₁ hO hOc hOs hO₁ h1O
  obtain ⟨Np, hNp, hp⟩ := firstEstimate
  have secondEstimate := ih hg a₁ b₁ a₂ b₂ ha₁a₂ ha₂b₂ hb₂b₁ (ht10.trans hKT)
    α O₁ O₂ hO₁ hO₁c hO₁s hO₂ h21
  obtain ⟨Ns, hNs, hs⟩ := secondEstimate
  have thirdEstimate := ih hg a₂ b₂ c d ha₂c hcd hdb₂ ((ht21.trans ht10).trans hKT)
    α O₂ O₀ hO₂ hO₂c hO₂s hO₀ h02
  obtain ⟨Nt, hNt, ht⟩ := thirdEstimate
  have hsfix : FixedJetEstimate m μ₁ μ₂ h21μ Ω₁ Ω₂ ρ A B bvec Ns := by
    intro U D HJ hd hw hh
    obtain ⟨_hle, J, Hess, hp, hn⟩ := hs U D HJ hd hw hh
    exact ⟨J, Hess, hp, hn⟩
  have htfix : FixedJetEstimate m μ₂ μ₀ h02μ Ω₂ (Ioo c d ×ˢ O₀) ρ A B bvec Nt := by
    intro U D HJ hd hw hh
    obtain ⟨_hle, J, Hess, hp, hn⟩ := ht U D HJ hd hw hh
    exact ⟨J, Hess, hp, hn⟩
  obtain ⟨hΓ, hρ, hA, hne⟩ := native_chart_coefficients hg α
  have hsub := Set.prod_mono (ht10.trans hKT) hO₁s
  have hsubΩ : Ω₁ ⊆ T.regular ×ˢ Chart.chartTargetEuclid (I := I) α :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub
  have sourceEstimate := directional_source_family hO₁ hO₁c hΓ hsub A hρ hne hA m
  obtain ⟨Nd, hNd, hdsource⟩ := sourceEstimate
  let Cd := Np + Nd * (1 + Np)
  let Cstep := (wordCount (Module.finrank ℝ E) (m + 2) + wordCount (Module.finrank ℝ E) (m + 1)) *
    (1 + (Module.finrank ℝ E : ℝ) * (2 * Ns) + Nt * (2 + (Module.finrank ℝ E : ℝ) * (2 * Ns)))
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hCstep : 0 ≤ Cstep := by
    exact mul_nonneg (add_nonneg (wordCount_nonneg _ _) (wordCount_nonneg _ _)) (by positivity)
  refine ⟨Cstep * Cd, mul_nonneg hCstep hCd, ?_⟩
  intro U D HJ hD hw hHJ
  have hhJ : HasProductWeakJet m μ (Ioo a b ×ˢ O) (HJ []) HJ :=
    ⟨hHJ.1, fun w hw d => hHJ.2 w (hw.trans_le (Nat.le_succ m)) d⟩
  obtain ⟨_hle, J, Hess, hpack, hbound⟩ := hp U D HJ hD hw hhJ
  let HJ₁ := fun w => smallerLp h10 (HJ w)
  have hHJ₁ : HasProductWeakJet (m + 1) μ₁ Ω₁ (HJ₁ []) HJ₁ :=
    product_weak_jet_of_self (product_weak_jet_restrict h10 he10 ho10 hk10 hHJ)
  have hJ : HasProductWeakJet (m + 1) μ₁ Ω₁ (J []) J := product_weak_jet_of_self hpack.1
  obtain ⟨NJ, hNJ, hNJn, hNJformula⟩ := hdsource J HJ₁ Hess hJ hHJ₁ hpack.2.2.1
  have hbase : NormalizedChartEquation μ₁ Ω₁ ρ A (J []) (fun i => J [some i]) (HJ₁ []) :=
    normalized_chart_equation_congr (Lp.ext hpack.1.1).symm rfl (fun i => (hpack.2.1 i).symm)
      (normalized_chart_equation_restrict h10 he10 ho10 hk10 ρ A U (HJ []) D hw)
  have hρb (w) : MemLp (coefficientJet ρ w) ∞ μ₁ :=
    coefficient_jet_bounded_on_cylinder hO₁.measurableSet hO₁c hΓ hsub hρ w
  have hdir : JetDirectionalEquations μ₁ Ω₁ ρ A J NJ := by
    intro d G hG
    exact jet_direction_equation (isOpen_Ioo.prod hO₁)
      (product_measure_ae_interior hO₁.measurableSet)
      ρ A (hρ.mono hsubΩ) (fun i j => (hA i j).mono hsubΩ) (fun p hp => hne p (hsubΩ hp))
      hρb J HJ₁ Hess hJ hHJ₁ (fun i j => hpack.2.2.1 [] (by simp) i j)
      hbase d G (NJ d []) hG (hNJformula d)
  have hdir₂ : JetDirectionalEquations μ₂ Ω₂ ρ A (fun w => smallerLp h21μ (J w))
      (fun d w => smallerLp h21μ (NJ d w)) :=
    jet_directional_equations_smaller h21μ he21 ho21 hk21 (isOpen_Ioo.prod hO₂)
      (product_measure_ae_interior hO₂.measurableSet) ρ A (hρ.mono hsubΩ)
      (fun i j => (hA i j).mono hsubΩ) (fun p hp => hne p (hsubΩ hp)) hρb
      J HJ₁ Hess NJ hJ hHJ₁ (fun i j => hpack.2.2.1 [] (by simp) i j) hbase hNJformula
  let Z := ‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq (m + 1) HJ
  have hZ : 0 ≤ Z := add_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (productJetNormSq_nonneg _ _)
  have hJbound : productJetNormSq (m + 1) J +
      (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤ Np * Z :=
    hbound.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (productJetNormSq_mono HJ (Nat.le_succ m))) hNp)
  have hHJbound : productJetNormSq (m + 1) HJ₁ ≤ Z :=
    (productJetNormSq_restrict_le (m + 1) h10 HJ).trans
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hNJbound (d) : productJetNormSq m (NJ d) ≤ (Nd * (1 + Np)) * Z := by
    calc
      _ ≤ Nd * (productJetNormSq (m + 1) HJ₁ + productJetNormSq (m + 1) J +
          ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) := hNJn d
      _ ≤ Nd * (Z + Np * Z) := mul_le_mul_of_nonneg_left
        (by linarith only [hHJbound, hJbound]) hNd
      _ = _ := by ring
  have hJtotal : productJetNormSq (m + 1) J +
      (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤ Cd * Z :=
    hJbound.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hNd (by positivity))) hZ)
  have hNJtotal (d) : productJetNormSq m (NJ d) ≤ Cd * Z :=
    (hNJbound d).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hNp) hZ)
  obtain ⟨J₀, Hess₀, hp₀, hn₀⟩ := jet_next_from_estimates h21μ h02μ he21 he02 ho21 hk21 ho02 hk02
    hNs hNt hsfix htfix (smallerLp h10 U) (HJ₁ []) (fun i => smallerLp h10 (D i))
    J Hess NJ hpack hNJ hdir hdir₂ hJtotal hNJtotal
  refine ⟨h02μ.trans (h21μ.trans h10), J₀, Hess₀, ?_, ?_⟩
  · simpa only [HJ₁, smallerLp_comp] using hp₀
  · exact hn₀.trans_eq (by dsimp only [Cstep, Z]; ring)

private lemma smooth_metric_jet (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    SmoothMetricJetEstimate m g T := by
  induction m with
  | zero => exact smooth_metric_jet_zero g T
  | succ m ih => exact smooth_metric_jet_succ g T ih

/-- Arbitrary finite-order scalar jets for the actual smooth metric, in either time direction. -/
theorem native_metric_jet_estimate (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    nativeMetricJetEstimateContract m g T := by
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O μ μ₀ ρ A B bvec
  choose N hN hest using smooth_metric_jet m g T hg a b c d hac hcd hdb hKT
    α O O₀ hO hOc hOs hO₀ hO₀O
  refine ⟨N, hN, ?_⟩
  intro U D HJ hD hw hHJ
  choose hle J Hess hp hn using hest U D HJ hD hw hHJ
  refine ⟨J, Hess, ⟨hp.1.1.trans (smallerLp_coeFn hle U), hp.1.2⟩, ?_,
    hp.2.2.1, ?_, ?_, hn⟩
  · intro i
    rw [hp.2.1 i]
    exact smallerLp_coeFn hle (D i)
  · intro i j
    exact hessian_jet_weak (isOpen_Ioo.prod hO₀) (product_measure_ae_interior hO₀.measurableSet)
      J Hess (product_weak_jet_of_self hp.1) hp.2.2.1 i j
  · filter_upwards [hp.2.2.2, smallerLp_coeFn hle (HJ []),
      ae_all_iff.mpr (fun i => smallerLp_coeFn hle (D i))] with p he hh hd
    simpa only [hh, hd] using he

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
