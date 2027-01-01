/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeMetricJetEstimate
import RicciFlow.Analysis.Sobolev.NormalizedSpatialSourceJets

/-! # One step of coupled regularity for the actual normalized metric equation -/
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

/-- Improve the same coupled field and construct its higher source jet on an inner cylinder. -/
def nativeCoupledJetStepContract {ι : Type*} [Fintype ι] (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) : Prop :=
  ∀ (_hg : MetricFamilySmoothOn T g) (a b c d : ℝ), a < c → c < d → d < b →
    Icc a b ⊆ T.regular →
    ∀ (α : M) (O O₀ : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α → IsOpen O₀ → closure O₀ ⊆ O →
    ∀ (Γ : Set (ℝ × Eucl)), IsOpen Γ → Icc a b ×ˢ closure O ⊆ Γ →
    ∀ (ac : ι → ι → ℝ × Eucl → ℝ)
      (bc : ι → ι → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (ac i j) Γ) →
      (∀ i j l, ContDiffOn ℝ ∞ (bc i j l) Γ) →
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let Ω := Ioo a b ×ˢ O
    let Ω₀ := Ioo c d ×ˢ O₀
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (J : ι → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ)
        (Hess : ι → List (JetDirection (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
        (F : ι → Lp ℝ 2 μ),
        (∀ i, HasProductWeakJet (m + 1) μ Ω (J i []) (J i)) →
        (∀ i z, z.length ≤ m → ∀ l j,
          HasProductWeakDerivative μ Ω (Hess i z l j) (J i (some l :: z)) (some j)) →
        (∀ i, F i =ᵐ[μ] fun p => (∑ j, ac i j p * J j [] p) +
          ∑ j, ∑ l, bc i j l p * J j [some l] p) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p, ρ p * J i [] p * fderiv ℝ φ p (jetDirection none) ∂μ) =
            (∑ l, ∑ j, ∫ p, A l j p * J i [some l] p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
            ∫ p, (ρ p * F i p + coefficientJet ρ [none] p * J i [] p) * φ p ∂μ) →
        ∃ K : ι → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
        ∃ Hess₀ : ι → List (JetDirection (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        ∃ FJ : ι → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
          (∀ i, HasProductWeakJet (m + 2) μ₀ Ω₀ (fun p => J i [] p) (K i)) ∧
          (∀ i l, K i [some l] =ᵐ[μ₀] J i [some l]) ∧
          (∀ i z, z.length ≤ m + 1 → ∀ l j,
            HasProductWeakDerivative μ₀ Ω₀ (Hess₀ i z l j) (K i (some l :: z)) (some j)) ∧
          (∀ i l j, HasProductWeakJet (m + 1) μ₀ Ω₀ (Hess₀ i [] l j)
            (fun z => Hess₀ i z l j)) ∧
          (∀ i, HasProductWeakJet (m + 1) μ₀ Ω₀ (fun p => F i p) (FJ i)) ∧
          (∀ i, FJ i [] =ᵐ[μ₀] fun p => (∑ j, ac i j p * K j [] p) +
            ∑ j, ∑ l, bc i j l p * K j [some l] p) ∧
          (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω₀ →
            (∫ p, ρ p * K i [] p * fderiv ℝ φ p (jetDirection none) ∂μ₀) =
              (∑ l, ∑ j, ∫ p, A l j p * K i [some l] p *
                fderiv ℝ φ p (jetDirection (some j)) ∂μ₀) -
              ∫ p, (ρ p * FJ i [] p + coefficientJet ρ [none] p * K i [] p) * φ p ∂μ₀) ∧
          (∑ i, (productJetNormSq (m + 2) (K i) +
            (∑ l, ∑ j, productJetNormSq (m + 1) (fun z => Hess₀ i z l j)) +
              productJetNormSq (m + 1) (FJ i))) ≤
            C * (∑ i, (productJetNormSq (m + 1) (J i) +
              ∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j)))

open private finite_weighted_jet from RicciFlow.Analysis.Sobolev.FirstOrderSourceJets
open private NormalizedChartEquation native_chart_coefficients
  coefficient_jet_bounded_on_cylinder product_weak_jet_of_self product_weak_jet_shift
  hessian_jet_weak product_measure_ae_interior productJetNormSq_shift_bound wordCount
  wordCount_nonneg productJetNormSq_nonneg productJetNormSq_mono
  product_weak_derivative_congr normalized_chart_equation_congr
  normalized_chart_equation_restrict product_weak_jet_restrict
  productJetNormSq_restrict_le smallerLp smallerLp_coeFn smallerLp_norm
  inner_product_measure word_norm_sq_le_productJetNormSq from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma sum_row_le {κ : Type*} [Fintype κ] (f : κ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (k : κ) : f k ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ k)

private lemma coupled_source_jet {n : ℕ} {ι : Type*} [Fintype ι] (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (ac : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (bc : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (ac i j) Ω)
    (hb : ∀ i j l, ContDiffOn ℝ ∞ (bc i j l) Ω)
    (haB : ∀ i j z, MemLp (coefficientJet (ac i j) z) ∞ μ)
    (hbB : ∀ i j l z, MemLp (coefficientJet (bc i j l) z) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U F : ι → Lp ℝ 2 μ) (D : ι → Fin n → Lp ℝ 2 μ)
      (UJ : ι → List (JetDirection n) → Lp ℝ 2 μ)
      (DJ : ι → Fin n → List (JetDirection n) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakJet m μ Ω (U i) (UJ i)) →
      (∀ i l, HasProductWeakJet m μ Ω (D i l) (DJ i l)) →
      (∀ i, F i =ᵐ[μ] fun p => (∑ j, ac i j p * U j p) +
        ∑ j, ∑ l, bc i j l p * D j l p) →
      ∃ K : ι → List (JetDirection n) → Lp ℝ 2 μ,
        (∀ i, HasProductWeakJet m μ Ω (F i) (K i)) ∧
        (∑ i, productJetNormSq m (K i)) ≤ C *
          ((∑ i, productJetNormSq m (UJ i)) + ∑ i, ∑ l, productJetNormSq m (DJ i l)) := by
  classical
  let B := fun i => Sum.elim (ac i) (fun jl : ι × Fin n => bc i jl.1 jl.2)
  have hs (i) (j : ι ⊕ (ι × Fin n)) : ContDiffOn ℝ ∞ (B i j) Ω := by
    rcases j with j | ⟨j, l⟩
    · exact ha i j
    · exact hb i j l
  have hB (i) (j : ι ⊕ (ι × Fin n)) (z) : MemLp (coefficientJet (B i j) z) ∞ μ := by
    rcases j with j | ⟨j, l⟩
    · exact haB i j z
    · exact hbB i j l z
  choose C hC hjet using fun i => finite_weighted_jet m μ Ω hΩ (B i) (hs i) (hB i)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro U F D UJ DJ hU hD hF
  let Y := Sum.elim U (fun jl : ι × Fin n => D jl.1 jl.2)
  let YJ := Sum.elim UJ (fun jl : ι × Fin n => DJ jl.1 jl.2)
  have hY (j : ι ⊕ (ι × Fin n)) : HasProductWeakJet m μ Ω (Y j) (YJ j) := by
    rcases j with j | ⟨j, l⟩
    · exact hU j
    · exact hD j l
  have hF' (i) : F i =ᵐ[μ] fun p => ∑ j, B i j p * Y j p := by
    simpa only [B, Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hF i
  choose K hK hn using fun i => hjet i Y YJ (F i) hY (hF' i)
  refine ⟨K, hK, ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i)
  simpa only [YJ, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_mul] using hh

private lemma coupled_spatial_sources {n : ℕ} {ι : Type*} [Fintype ι]
    (m : ℕ) (a b : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (Γ : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΓ : IsOpen Γ)
    (hsub : Icc a b ×ˢ closure O ⊆ Γ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Γ) (hne : ∀ p ∈ Γ, ρ p ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Γ)
    (ac : ι → ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (bc : ι → ι → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (ac i j) (Ioo a b ×ˢ O))
    (hb : ∀ i j l, ContDiffOn ℝ ∞ (bc i j l) (Ioo a b ×ˢ O))
    (haB : ∀ i j z, MemLp (coefficientJet (ac i j) z) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hbB : ∀ i j l z, MemLp (coefficientJet (bc i j l) z) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let Ω := Ioo a b ×ˢ O
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (J : ι → List (JetDirection n) → Lp ℝ 2 μ)
        (Hess : ι → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
        (F : ι → Lp ℝ 2 μ),
        (∀ i, HasProductWeakJet (m + 1) μ Ω (J i []) (J i)) →
        (∀ i z, z.length ≤ m → ∀ l j,
          HasProductWeakDerivative μ Ω (Hess i z l j) (J i (some l :: z)) (some j)) →
        (∀ i, F i =ᵐ[μ] fun p => (∑ j, ac i j p * J j [] p) +
          ∑ j, ∑ l, bc i j l p * J j [some l] p) →
        (∀ i, NormalizedChartEquation μ Ω ρ A (J i []) (fun l => J i [some l]) (F i)) →
        ∃ NJ : ι → Fin n → List (JetDirection n) → Lp ℝ 2 μ,
          (∀ i l, HasProductWeakJet m μ Ω (NJ i l []) (NJ i l)) ∧
          (∀ i l j, HasProductWeakDerivative μ Ω (Hess i [] j l) (J i [some l]) (some j)) ∧
          (∀ i l, NormalizedChartEquation μ Ω ρ A (J i [some l])
            (fun j => Hess i [] j l) (NJ i l [])) ∧
          (∑ i, ∑ l, productJetNormSq m (NJ i l)) ≤
            C * (∑ i, (productJetNormSq (m + 1) (J i) +
              ∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j))) := by
  classical
  intro μ Ω
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hO
  have hμΩ : ∀ᵐ p ∂μ, p ∈ Ω := product_measure_ae_interior hO.measurableSet
  obtain ⟨Cf, hCf, hf⟩ := first_order_source_jets m μ Ω hΩ ac bc ha hb haB hbB
  choose Cn hCn hn using fun l =>
    normalized_spatial_source_jets m l a b O hO hOc Γ hΓ hsub ρ A hρ hne hA
  let W := wordCount n m
  let Cs := Cf * (1 + (n : ℝ) * W)
  let Cn₀ := ∑ l, Cn l
  have hW : 0 ≤ W := wordCount_nonneg n m
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hCn₀ : 0 ≤ Cn₀ := Finset.sum_nonneg fun l _ => hCn l
  refine ⟨(Fintype.card ι : ℝ) * n * Cn₀ * (1 + 2 * Cs), by positivity, ?_⟩
  intro J Hess F hJ hH hF heq
  have hJm (i) : HasProductWeakJet m μ Ω (J i []) (J i) :=
    ⟨(hJ i).1, fun z hz d => (hJ i).2 z (hz.trans_le (Nat.le_succ m)) d⟩
  have hD (i l) := (hJ i).2 [] (by simp) (some l)
  have hHm (i l j) := hessian_jet_weak hΩ hμΩ (J i) (Hess i) (hJ i) (hH i) l j
  obtain ⟨FJ, DFJ, hnorm, hFJ, hDFJ⟩ := hf (fun i => J i []) F
    (fun i l => J i [some l]) (fun i l j => Hess i [] l j) J
    (fun i l z => J i (some l :: z)) (fun i l j z => Hess i z l j)
    hJm (fun i l => product_weak_jet_shift hΩ hμΩ (J i) (hJ i) (some l))
    hHm hD (fun i l j => hH i [] (by simp) l j) hF
  have hbase (i) : NormalizedChartEquation μ Ω ρ A (J i [])
      (fun l => J i [some l]) (FJ i []) :=
    normalized_chart_equation_congr rfl (Lp.ext (hFJ i).1).symm (fun _ => rfl) (heq i)
  have hDF (i l) : HasProductWeakDerivative μ Ω (DFJ i l []) (FJ i []) (some l) :=
    product_weak_derivative_congr (hDFJ i l).1 (hFJ i).1.symm EventuallyEq.rfl
  choose NJ hNJ hNJn _hNJe hgrad hPDE using fun i l => hn l (J i) (FJ i) (DFJ i l)
    (Hess i) (hJ i) (product_weak_jet_of_self (hFJ i)) (hDFJ i l).2.1
    (hDF i l) (hH i) (hbase i)
  refine ⟨NJ, hNJ, hgrad, hPDE, ?_⟩
  let jn := fun i => productJetNormSq (m + 1) (J i)
  let hh := fun i => ∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j)
  let Z := ∑ i, (jn i + hh i)
  have hjn (i) : 0 ≤ jn i := productJetNormSq_nonneg _ _
  have hhh (i) : 0 ≤ hh i := Finset.sum_nonneg fun l _ =>
    Finset.sum_nonneg fun j _ => productJetNormSq_nonneg _ _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => add_nonneg (hjn i) (hhh i)
  have hrow (i) : jn i + hh i ≤ Z :=
    sum_row_le (fun i => jn i + hh i) (fun i => add_nonneg (hjn i) (hhh i)) i
  have hinput (i) : productJetNormSq m (J i) +
      (∑ l, productJetNormSq m (fun z => J i (some l :: z))) + hh i ≤
        (1 + (n : ℝ) * W) * (jn i + hh i) := by
    have hm := productJetNormSq_mono (J i) (Nat.le_succ m)
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun l _ => productJetNormSq_shift_bound (J i) m (some l))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    change (∑ l, productJetNormSq m (fun z => J i (some l :: z))) ≤ n * (W * jn i) at hs
    change productJetNormSq m (J i) ≤ jn i at hm
    have hmul : 0 ≤ (n : ℝ) * W * hh i := mul_nonneg (by positivity) (hhh i)
    nlinarith only [hm, hs, hmul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hinput i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsrc : (∑ i, productJetNormSq m (FJ i)) +
      (∑ i, ∑ l, productJetNormSq m (DFJ i l)) ≤ Cs * Z := by
    have ht := hnorm.trans (mul_le_mul_of_nonneg_left hsum hCf)
    simpa only [Cs, Z, jn, hh, Finset.sum_add_distrib, mul_assoc] using ht
  have hFi (i) : productJetNormSq m (FJ i) ≤ Cs * Z :=
    (sum_row_le _ (fun i => productJetNormSq_nonneg m (FJ i)) i).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun l _ => productJetNormSq_nonneg m (DFJ i l))).trans hsrc)
  have hDi (i l) : productJetNormSq m (DFJ i l) ≤ Cs * Z :=
    (sum_row_le _ (fun l => productJetNormSq_nonneg m (DFJ i l)) l).trans
      ((sum_row_le _ (fun i => Finset.sum_nonneg fun l _ =>
        productJetNormSq_nonneg m (DFJ i l)) i).trans
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
          productJetNormSq_nonneg m (FJ i))).trans hsrc))
  have hN (i l) : productJetNormSq m (NJ i l) ≤ Cn₀ * (1 + 2 * Cs) * Z := by
    have hin : jn i + productJetNormSq m (FJ i) + productJetNormSq m (DFJ i l) + hh i ≤
        (1 + 2 * Cs) * Z := by linarith only [hrow i, hFi i, hDi i l]
    have ht := (hNJn i l).trans (mul_le_mul_of_nonneg_left hin (hCn l))
    have hc : Cn l * ((1 + 2 * Cs) * Z) ≤ Cn₀ * ((1 + 2 * Cs) * Z) :=
      mul_le_mul_of_nonneg_right (sum_row_le Cn hCn l) (mul_nonneg (by positivity) hZ)
    exact ht.trans (hc.trans_eq (by dsimp only [Cn₀]; ring))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun l _ => hN i l))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc, Z, jn, hh] using ht

open private hessian_column_root_bound from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma restricted_jet_energy {n m : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hle : ν ≤ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) :
    ‖smallerLp hle (J [])‖ ^ 2 + (∑ l, ‖smallerLp hle (J [some l])‖ ^ 2) ≤
      (1 + (n : ℝ)) * productJetNormSq (m + 1) J := by
  have hu := (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (J [])) 2).trans
    (word_norm_sq_le_productJetNormSq (m := m + 1) J [] (by simp))
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (J [some l])) 2).trans
      (word_norm_sq_le_productJetNormSq (m := m + 1) J [some l] (by simp)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  linarith only [hu, hd]

/-- Improve the actual coupled field by constructing, rather than assuming, the higher source. -/
theorem native_coupled_jet_step {ι : Type*} [Fintype ι] (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    nativeCoupledJetStepContract (ι := ι) m g T := by
  classical
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
    Γ hΓ hsub ac bc ha hb μ μ₀ Ω Ω₀ ρ A
  have hO₀c := hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  obtain ⟨O₁, hO₁, h01, h1O, hO₁c⟩ :=
    exists_open_between_and_isCompact_closure hO₀c hO hO₀O
  let e := (a + c) / 2
  let f := (d + b) / 2
  have hae : a < e := by dsimp only [e]; linarith only [hac]
  have hec : e < c := by dsimp only [e]; linarith only [hac]
  have hdf : d < f := by dsimp only [f]; linarith only [hdb]
  have hfb : f < b := by dsimp only [f]; linarith only [hdb]
  have hef := hec.trans (hcd.trans hdf)
  have ht10 : Icc e f ⊆ Icc a b := Icc_subset_Icc hae.le hfb.le
  have ht01 : Icc c d ⊆ Icc e f := Icc_subset_Icc hec.le hdf.le
  have hx10 : O₁ ⊆ O := subset_closure.trans h1O
  have hx01 : O₀ ⊆ O₁ := subset_closure.trans h01
  have hO₁s := h1O.trans (subset_closure.trans hOs)
  let μ₁ := (volume.restrict (Icc e f)).prod (volume.restrict O₁)
  let Ω₁ := Ioo e f ×ˢ O₁
  have h10 : μ₁ ≤ μ := Measure.prod_mono (Measure.restrict_mono ht10 le_rfl)
    (Measure.restrict_mono hx10 le_rfl)
  have h01μ : μ₀ ≤ μ₁ := Measure.prod_mono (Measure.restrict_mono ht01 le_rfl)
    (Measure.restrict_mono hx01 le_rfl)
  have h00 := h01μ.trans h10
  have he10 : μ₁ = μ.restrict (Icc e f ×ˢ O₁) := inner_product_measure ht10 hx10
  have he01 : μ₀ = μ₁.restrict (Icc c d ×ˢ O₀) := inner_product_measure ht01 hx01
  have he00 : μ₀ = μ.restrict (Icc c d ×ˢ O₀) :=
    inner_product_measure (ht01.trans ht10) (hx01.trans hx10)
  have ho10 : Ω₁ ⊆ Ω := Set.prod_mono (Ioo_subset_Ioo hae.le hfb.le) hx10
  have ho01 : Ω₀ ⊆ Ω₁ := Set.prod_mono (Ioo_subset_Ioo hec.le hdf.le) hx01
  have hk10 : Ω₁ ⊆ Icc e f ×ˢ O₁ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hk01 : Ω₀ ⊆ Icc c d ×ˢ O₀ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hopen : Ω ⊆ Γ := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub
  have hclosed₁ : Icc e f ×ˢ closure O₁ ⊆ Γ :=
    (Set.prod_mono ht10 (h1O.trans subset_closure)).trans hsub
  have hcoeff := native_chart_coefficients (I := I) (T := T) (g := g) hg α
  obtain ⟨CN, hCN, hspatial⟩ := coupled_spatial_sources m a b O hO hOc
    (T.regular ×ˢ Chart.chartTargetEuclid (I := I) α) hcoeff.1
    (Set.prod_mono hKT hOs) ρ A hcoeff.2.1 hcoeff.2.2.2 hcoeff.2.2.1 ac bc
    (fun i j => (ha i j).mono hopen) (fun i j l => (hb i j l).mono hopen)
    (fun i j z => coefficient_jet_bounded_on_cylinder hO.measurableSet hOc
      hΓ hsub (ha i j) z)
    (fun i j l z => coefficient_jet_bounded_on_cylinder hO.measurableSet hOc
      hΓ hsub (hb i j l) z)
  obtain ⟨Ns, hNs, hs⟩ := native_metric_jet_estimate m g T hg a b e f hae hef hfb hKT
    α O O₁ hO hOc hOs hO₁ h1O
  obtain ⟨Nt, hNt, ht⟩ := native_metric_jet_estimate (m + 1) g T hg e f c d hec hcd hdf
    (ht10.trans hKT) α O₁ O₀ hO₁ hO₁c hO₁s hO₀ h01
  obtain ⟨Cf, hCf, hf⟩ := coupled_source_jet (m + 1) μ₁ Ω₁ (isOpen_Ioo.prod hO₁) ac bc
    (fun i j => (ha i j).mono (ho10.trans hopen))
    (fun i j l => (hb i j l).mono (ho10.trans hopen))
    (fun i j z => coefficient_jet_bounded_on_cylinder hO₁.measurableSet hO₁c
      hΓ hclosed₁ (ha i j) z)
    (fun i j l z => coefficient_jet_bounded_on_cylinder hO₁.measurableSet hO₁c
      hΓ hclosed₁ (hb i j l) z)
  let CD := Ns * ((Module.finrank ℝ E : ℝ) + CN)
  let CF := Cf * (1 + CD)
  have hCD : 0 ≤ CD := by dsimp only [CD]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  refine ⟨Nt * (1 + (Module.finrank ℝ E : ℝ) + CF) + CF, by positivity, ?_⟩
  intro J Hess F hJ hH hF heq
  obtain ⟨NJ, hNJ, hgrad, hPDE, hNJn⟩ := hspatial J Hess F hJ hH hF heq
  choose CJ CH hCJ hCJd _hCH _hCHm _hCJt hCJn using fun i l =>
    hs (J i [some l]) (fun j => Hess i [] j l) (NJ i l) (hgrad i l) (hPDE i l) (hNJ i l)
  let J₁ := fun i z => smallerLp h10 (J i z)
  let D₁ := fun i l => smallerLp h10 (J i [some l])
  let F₁ := fun i => smallerLp h10 (F i)
  have hJ₁ (i) : HasProductWeakJet (m + 1) μ₁ Ω₁ (J₁ i []) (J₁ i) :=
    product_weak_jet_of_self (product_weak_jet_restrict h10 he10 ho10 hk10 (hJ i))
  have hCJ₁ (i l) : HasProductWeakJet (m + 1) μ₁ Ω₁ (D₁ i l) (CJ i l) :=
    ⟨(hCJ i l).1.trans (smallerLp_coeFn h10 (J i [some l])).symm, (hCJ i l).2⟩
  have hF₁ (i) : F₁ i =ᵐ[μ₁] fun p => (∑ j, ac i j p * J₁ j [] p) +
      ∑ j, ∑ l, bc i j l p * D₁ j l p := by
    filter_upwards [smallerLp_coeFn h10 (F i), ae_mono h10 (hF i),
      ae_all_iff.mpr (fun j => smallerLp_coeFn h10 (J j [])),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l =>
        smallerLp_coeFn h10 (J j [some l])))] with p hp hf hu hd
    simpa only [J₁, D₁, F₁, hu, hd] using hp.trans hf
  obtain ⟨FJ₁, hFJ₁, hFJn⟩ := hf (fun i => J₁ i []) F₁ D₁ J₁ CJ hJ₁ hCJ₁ hF₁
  have hbase₁ (i) : NormalizedChartEquation μ₁ Ω₁ ρ A (J₁ i []) (D₁ i) (FJ₁ i []) :=
    normalized_chart_equation_congr rfl (Lp.ext (hFJ₁ i).1).symm (fun _ => rfl)
      (normalized_chart_equation_restrict h10 he10 ho10 hk10 ρ A
        (J i []) (F i) (fun l => J i [some l]) (heq i))
  have hD₁ (i l) : HasProductWeakDerivative μ₁ Ω₁ (D₁ i l) (J₁ i []) (some l) :=
    (hJ₁ i).2 [] (by simp) (some l)
  choose K Hess₀ hK hKd hH₀ hH₀m _hKt hKn using fun i =>
    ht (J₁ i []) (D₁ i) (FJ₁ i) (hD₁ i) (hbase₁ i) (product_weak_jet_of_self (hFJ₁ i))
  let FJ₀ := fun i z => smallerLp h01μ (FJ₁ i z)
  have hKorig (i) : HasProductWeakJet (m + 2) μ₀ Ω₀ (fun p => J i [] p) (K i) :=
    ⟨(hK i).1.trans (ae_mono h01μ (smallerLp_coeFn h10 (J i []))), (hK i).2⟩
  have hKdorig (i l) : K i [some l] =ᵐ[μ₀] J i [some l] :=
    (hKd i l).trans (ae_mono h01μ (smallerLp_coeFn h10 (J i [some l])))
  have hForig (i) : HasProductWeakJet (m + 1) μ₀ Ω₀ (fun p => F i p) (FJ₀ i) := by
    have hh := product_weak_jet_restrict h01μ he01 ho01 hk01 (hFJ₁ i)
    exact ⟨hh.1.trans (ae_mono h01μ (smallerLp_coeFn h10 (F i))), hh.2⟩
  refine ⟨K, Hess₀, FJ₀, hKorig, hKdorig, hH₀, hH₀m, hForig, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [(hForig i).1, ae_mono h00 (hF i),
      ae_all_iff.mpr (fun j => (hKorig j).1),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l => hKdorig j l))] with p hp hf hu hd
    simpa only [hu, hd] using hp.trans hf
  · intro i
    have hw := normalized_chart_equation_restrict h00 he00 (ho01.trans ho10) hk01
      ρ A (J i []) (F i) (fun l => J i [some l]) (heq i)
    apply normalized_chart_equation_congr ?_ ?_ ?_ hw
    · exact Lp.ext ((smallerLp_coeFn h00 (J i [])).trans (hKorig i).1.symm)
    · exact Lp.ext ((smallerLp_coeFn h00 (F i)).trans (hForig i).1.symm)
    · intro l
      exact Lp.ext ((smallerLp_coeFn h00 (J i [some l])).trans (hKdorig i l).symm)
  · let jn := fun i => productJetNormSq (m + 1) (J i)
    let hh := fun i => ∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j)
    let Z := ∑ i, (jn i + hh i)
    have hjn (i) : 0 ≤ jn i := productJetNormSq_nonneg _ _
    have hhh (i) : 0 ≤ hh i := Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun j _ => productJetNormSq_nonneg _ _
    have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => add_nonneg (hjn i) (hhh i)
    have hJN : (∑ i, jn i) ≤ Z := Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_right (hhh i)
    have hchild (i l) : productJetNormSq (m + 1) (CJ i l) ≤
        Ns * ((jn i + hh i) + productJetNormSq m (NJ i l)) := by
      have hpos : 0 ≤ ∑ j, ∑ k, productJetNormSq m (fun z => CH i l z j k) :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => productJetNormSq_nonneg _ _
      have hu := word_norm_sq_le_productJetNormSq (m := m + 1) (J i) [some l] (by simp)
      have hhcol := hessian_column_root_bound (m := m) (Hess i) l
      exact ((le_add_of_nonneg_right hpos).trans (hCJn i l)).trans
        (mul_le_mul_of_nonneg_left (by dsimp only [jn, hh]; linarith only [hu, hhcol]) hNs)
    have hchildren : (∑ i, ∑ l, productJetNormSq (m + 1) (CJ i l)) ≤ CD * Z := by
      calc
        _ ≤ Ns * (∑ i, ∑ l, ((jn i + hh i) + productJetNormSq m (NJ i l))) := by
          simpa only [Finset.mul_sum] using
            (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
              Finset.sum_le_sum (s := Finset.univ) (fun l _ => hchild i l)))
        _ = Ns * ((Module.finrank ℝ E : ℝ) * Z +
            ∑ i, ∑ l, productJetNormSq m (NJ i l)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Z, mul_add, Finset.mul_sum]
        _ ≤ Ns * ((Module.finrank ℝ E : ℝ) * Z + CN * Z) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hNJn) hNs
        _ = CD * Z := by dsimp only [CD]; ring
    have hJrestrict : (∑ i, productJetNormSq (m + 1) (J₁ i)) ≤ Z :=
      (Finset.sum_le_sum (fun i _ => productJetNormSq_restrict_le (m + 1) h10 (J i))).trans hJN
    have hFn : (∑ i, productJetNormSq (m + 1) (FJ₁ i)) ≤ CF * Z := by
      have hb := hFJn.trans (mul_le_mul_of_nonneg_left (add_le_add hJrestrict hchildren) hCf)
      exact hb.trans_eq (by dsimp only [CF]; ring)
    have henergy : (∑ i, (‖J₁ i []‖ ^ 2 + ∑ l, ‖D₁ i l‖ ^ 2)) ≤
        (1 + (Module.finrank ℝ E : ℝ)) * Z := by
      have hb := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => restricted_jet_energy (m := m) h10 (J i))
      rw [← Finset.mul_sum] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hJN (by positivity))
    have hKsum : (∑ i, (productJetNormSq (m + 2) (K i) +
        ∑ l, ∑ j, productJetNormSq (m + 1) (fun z => Hess₀ i z l j))) ≤
          Nt * (1 + (Module.finrank ℝ E : ℝ) + CF) * Z := by
      have hb : (∑ i, (productJetNormSq (m + 2) (K i) +
          ∑ l, ∑ j, productJetNormSq (m + 1) (fun z => Hess₀ i z l j))) ≤
            Nt * ((∑ i, (‖J₁ i []‖ ^ 2 + ∑ l, ‖D₁ i l‖ ^ 2)) +
              ∑ i, productJetNormSq (m + 1) (FJ₁ i)) := by
        simpa only [Finset.mul_sum, Finset.sum_add_distrib, mul_add] using
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hKn i))
      have ht := hb.trans (mul_le_mul_of_nonneg_left (add_le_add henergy hFn) hNt)
      exact ht.trans_eq (by ring)
    have hFsmall : (∑ i, productJetNormSq (m + 1) (FJ₀ i)) ≤ CF * Z :=
      (Finset.sum_le_sum fun i _ =>
        productJetNormSq_restrict_le (m + 1) h01μ (FJ₁ i)).trans hFn
    have hfinal := add_le_add hKsum hFsmall
    simpa only [Finset.sum_add_distrib, add_mul, Z, jn, hh] using hfinal

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
