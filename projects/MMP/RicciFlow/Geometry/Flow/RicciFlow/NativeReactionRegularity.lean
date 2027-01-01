/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorHessian
import RicciFlow.Analysis.Sobolev.ScalarProductSmoothRepresentative

/-! # Smooth recovery with reaction on a moving chart -/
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

/-- Recover all weak jets and a unique smooth representative inside a
chart for a smooth metric family and a locally smooth reaction coefficient. -/
def nativeReactionRegularityContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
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
      ∀ F : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ F (Ioo a b ×ˢ O) →
      ∀ (U H₀ : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
        (H₀ =ᵐ[μ] fun p => F p * U p) →
        (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * D i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) -
              ∫ p, (ρ p * H₀ p + fderiv ℝ ρ p (1, 0) * U p) * φ p ∂μ) →
        (∀ m : ℕ, ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 ν,
          HasProductWeakJet m ν (Ioo c d ×ˢ V) U J) ∧
        ∃ v : ℝ × Eucl → ℝ, ContDiffOn ℝ ∞ v (Ioo c d ×ˢ V) ∧ U =ᵐ[ν] v ∧
          ∀ w : ℝ × Eucl → ℝ, ContinuousOn w (Ioo c d ×ˢ V) →
            w =ᵐ[ν] U → EqOn w v (Ioo c d ×ˢ V)

/- Adapted from Bennett Chow's ScalarWeakBoundaryJetBootstrap, using its
ordered words and differentiated equations. The new base estimate only
uses local smooth metric coefficients. -/
open private product_spatial_derivative_ae product_weak_derivative_of_slice
  product_weak_derivative_congr smallerLp smallerLp_coeFn smallerLp_norm
  productJetNormSq_nonneg word_norm_sq_le_productJetNormSq productJetNormSq_restrict_le
  firstJet firstJet_norm_bound firstJet_weak smaller_weak_partial native_chart_coefficients
  coefficient_jet_bounded_on_cylinder inner_product_measure productJetNormSq_mono
  product_weak_jet_of_self NormalizedChartEquation LocalJetPacket product_weak_jet_restrict
  normalized_chart_equation_restrict smallerLp_comp product_measure_ae_interior
  directional_source_family wordCount wordCount_nonneg normalized_chart_equation_congr
  jet_direction_equation FixedJetEstimate JetDirectionalEquations jet_next_from_estimates
  jet_directional_equations_smaller product_weak_jet_mul productJetMul from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private def MovingJetEstimate (m : ℕ)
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

private lemma moving_jet_estimate_zero
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    MovingJetEstimate 0 g T := by
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O μ μ₀ ρ A B bvec
  have hle : μ₀ ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl)
  obtain ⟨Nh, hNh, hlocal⟩ := native_interior_hessian g T hg a b hKT α O hO hOc hOs
    c d hac hcd hdb O₀ hO₀ hO₀O
  let Cjet : ℝ := ∑ k ∈ Finset.range 2,
    (Fintype.card (Fin k → JetDirection (Module.finrank ℝ E)) : ℝ)
  have hCjet : 0 ≤ Cjet := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(Cjet + 1) * (1 + Nh), by positivity, ?_⟩
  intro U D HJ hD hweak _hHJ
  obtain ⟨Hess, Dt, hreg, hH, htime₀, hTf⟩ := hlocal U (HJ []) D hD hweak
  have htime := product_weak_derivative_congr htime₀
    (smallerLp_coeFn hle U).symm EventuallyEq.rfl
  have hs (i) := smaller_weak_partial
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl) hO₀
    (subset_closure.trans hO₀O) U (D i) i (product_spatial_derivative_ae U (D i) i (hD i))
  let J := firstJet (smallerLp hle U) Dt (fun i => smallerLp hle (D i))
  have hJ := firstJet_weak (smallerLp hle U) Dt (fun i => smallerLp hle (D i)) htime
    (fun i => product_weak_derivative_of_slice i (hs i))
  have hTf₀ : Dt =ᵐ[μ₀] fun p => (∑ i, ∑ j, B i j p * Hess i j p) +
      (∑ i, bvec i p * smallerLp hle (D i) p) + smallerLp hle (HJ []) p := by
    have he : ∀ᵐ p ∂μ₀, ∀ i, smallerLp hle (D i) p = D i p :=
      ae_all_iff.mpr fun i => smallerLp_coeFn hle (D i)
    filter_upwards [hTf, he, smallerLp_coeFn hle (HJ [])] with p ht hd hh
    rw [ht, hh]
    simp only [B, bvec, ρ, A, hd, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
  refine ⟨hle, J, fun _ => Hess, ?_, ?_⟩
  · refine ⟨hJ, fun _ => rfl, ?_, hTf₀⟩
    intro w hw i j
    have hz : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact product_weak_derivative_congr (hH i j) (smallerLp_coeFn hle (D i)).symm
      EventuallyEq.rfl
  · let Z := ‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq 0 HJ
    have hDn : 0 ≤ ∑ i, ‖D i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbase : ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2 ≤ Z :=
      le_add_of_nonneg_right (productJetNormSq_nonneg 0 HJ)
    have hregZ : ‖Dt‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2 ≤ Nh * Z := by
      have hh := word_norm_sq_le_productJetNormSq HJ [] (by simp : [].length ≤ 0)
      exact hreg.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hNh)
    have hrestr : ‖smallerLp hle U‖ ^ 2 + ∑ i, ‖smallerLp hle (D i)‖ ^ 2 ≤ Z :=
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2)
        (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (D i)) 2)).trans hbase
    have hHpos : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hj := firstJet_norm_bound 1 (smallerLp hle U) Dt (fun i => smallerLp hle (D i))
    have htop : productJetNormSq 1 J + ∑ i, ∑ j, ‖Hess i j‖ ^ 2 ≤
        (Cjet + 1) * (1 + Nh) * Z := by
      have hmid : ‖smallerLp hle U‖ ^ 2 + ‖Dt‖ ^ 2 +
          (∑ i, ‖smallerLp hle (D i)‖ ^ 2) ≤ (1 + Nh) * Z := by
        nlinarith only [hrestr, hregZ, hHpos]
      have ht := hj.trans (mul_le_mul_of_nonneg_left hmid hCjet)
      have hHupper : (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ (1 + Nh) * Z := by
        have hZ : 0 ≤ Z := add_nonneg (add_nonneg (sq_nonneg _) hDn)
          (productJetNormSq_nonneg 0 HJ)
        nlinarith only [hregZ, sq_nonneg ‖Dt‖, hZ]
      exact (add_le_add ht hHupper).trans_eq (by ring)
    simpa only [Z, productJetNormSq, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Fintype.sum_unique, List.ofFn_zero] using htop

omit [T2Space M] [SigmaCompactSpace M] in
private lemma moving_jet_estimate_succ {m : ℕ}
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (ih : MovingJetEstimate m g T) : MovingJetEstimate (m + 1) g T := by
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

private lemma moving_jet_estimate (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) : MovingJetEstimate m g T := by
  induction m with
  | zero => exact moving_jet_estimate_zero g T
  | succ m ih => exact moving_jet_estimate_succ g T ih

open private product_weak_derivative_restrict from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma reaction_jets (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (hg : MetricFamilySmoothOn T g) (a b : ℝ) (ht : Icc a b ⊆ T.regular)
    (β : M) (O : Set Eucl) (ho : IsOpen O) (hc : IsCompact (closure O))
    (hs : closure O ⊆ Chart.chartTargetEuclid (I := I) β) (F : ℝ × Eucl → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ O)) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) β p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) β i j p.2
    ∀ (U H₀ : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
      (H₀ =ᵐ[μ] fun p => F p * U p) →
      NormalizedChartEquation μ (Ioo a b ×ˢ O) ρ A U D H₀ →
      ∀ m : ℕ, ∀ c d : ℝ, a < c → c < d → d < b → ∀ V : Set Eucl, IsOpen V → closure V ⊆ O →
      let ν := (volume.restrict (Icc c d)).prod (volume.restrict V)
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 ν,
        HasProductWeakJet m ν (Ioo c d ×ˢ V) U J := by
  intro μ ρ A U H₀ D hD hh hw m
  induction m with
  | zero =>
    intro c d hac _ hdb V _ hVO ν
    have hle : ν ≤ μ := Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
      (Measure.restrict_mono (subset_closure.trans hVO) le_rfl)
    exact ⟨fun _ => smallerLp hle U, smallerLp_coeFn hle U, fun w h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    intro c d hac hcd hdb V hV hVO ν
    obtain ⟨r, har, hrc⟩ := exists_between hac
    obtain ⟨s, hds, hsb⟩ := exists_between hdb
    have hrs := hrc.trans (hcd.trans hds)
    have hv := hc.of_isClosed_subset isClosed_closure (hVO.trans subset_closure)
    obtain ⟨W, hW, hvw, hwo, hWc⟩ := exists_open_between_and_isCompact_closure hv ho hVO
    have hWs := hwo.trans (subset_closure.trans hs)
    let σ := (volume.restrict (Icc r s)).prod (volume.restrict W)
    let Ω := Ioo r s ×ˢ W
    have hts := Icc_subset_Icc har.le hsb.le
    have hx := subset_closure.trans hwo
    have hle : σ ≤ μ := Measure.prod_mono (Measure.restrict_mono hts le_rfl)
      (Measure.restrict_mono hx le_rfl)
    have he : σ = μ.restrict (Icc r s ×ˢ W) := inner_product_measure hts hx
    have hsub : Ω ⊆ Ioo a b ×ˢ O := Set.prod_mono (Ioo_subset_Ioo har.le hsb.le) hx
    have hK : Ω ⊆ Icc r s ×ˢ W := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
    obtain ⟨J, hj⟩ := ih r s har hrs hsb W hW hwo
    have hcl : Icc r s ×ˢ closure W ⊆ Ioo a b ×ˢ O :=
      Set.prod_mono (Icc_subset_Ioo har hsb) hwo
    have hfb (w) : MemLp (coefficientJet F w) ∞ σ :=
      coefficient_jet_bounded_on_cylinder hW.measurableSet hWc (isOpen_Ioo.prod ho) hcl hF w
    let HJ := productJetMul F hfb J
    have hHJ := product_weak_jet_mul (isOpen_Ioo.prod hW) F (hF.mono hsub) hfb U J hj
    have hs₀ : smallerLp hle H₀ = HJ [] :=
      Lp.ext (((smallerLp_coeFn hle H₀).trans (ae_mono hle hh)).trans hHJ.1.symm)
    have hw' := normalized_chart_equation_restrict hle he hsub hK ρ A U H₀ D hw
    rw [hs₀] at hw'
    have hd (i) : HasProductWeakDerivative σ Ω (smallerLp hle (D i)) (smallerLp hle U)
        (some i) := by
      have h := product_weak_derivative_restrict hsub hK (hD i)
      rw [← he] at h
      exact product_weak_derivative_congr h (smallerLp_coeFn hle U).symm
        (smallerLp_coeFn hle (D i)).symm
    obtain ⟨_, _, hgain⟩ := moving_jet_estimate m g T hg r s c d hrc hcd hds
      (hts.trans ht) β W V hW hWc hWs hV hvw
    obtain ⟨hle', J', _, hj', _⟩ := hgain (smallerLp hle U) (fun i => smallerLp hle (D i))
      HJ hd hw' (product_weak_jet_of_self hHJ)
    exact ⟨J', hj'.1.1.trans ((smallerLp_coeFn hle' (smallerLp hle U)).trans
      (ae_mono hle' (smallerLp_coeFn hle U))), hj'.1.2⟩

/-- Gain all interior product derivatives and recover the unique smooth
representative with a locally smooth zeroth order reaction term. -/
theorem native_reaction_regularity (g : ℝ → SmoothRiemannianMetric I M) :
    nativeReactionRegularityContract g := by
  intro T hg a b ht β O ho hc hs c d hac hcd hdb V hV hVO ν μ ρ A F hF U H₀ D hD hh hw
  have jets := fun m => reaction_jets g T hg a b ht β O ho hc hs F hF U H₀ D hD hh hw
    m c d hac hcd hdb V hV hVO
  obtain ⟨v, hv, hu, he, _⟩ := exists_smoothRepresentative_of_productWeakJets c d V hV U jets
  exact ⟨jets, v, hv, hu, he⟩

end DifferentialGeometry.PDE.RicciFlow
end
