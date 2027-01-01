/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeCoupledJetStep

/-! # All finite-order interior jets of the actual coupled metric equation -/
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

/-- All finite-order jets of the coupled weak solution, with no forcing-jet input. -/
def nativeCoupledInteriorJetsContract {ι : Type*} [Fintype ι] (m : ℕ)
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
      ∀ (U F : ι → Lp ℝ 2 μ) (D : ι → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i l, HasProductWeakDerivative μ Ω (D i l) (U i) (some l)) →
        (∀ i, F i =ᵐ[μ] fun p => (∑ j, ac i j p * U j p) +
          ∑ j, ∑ l, bc i j l p * D j l p) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p, ρ p * U i p * fderiv ℝ φ p (jetDirection none) ∂μ) =
            (∑ l, ∑ j, ∫ p, A l j p * D i l p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
            ∫ p, (ρ p * F i p + coefficientJet ρ [none] p * U i p) * φ p ∂μ) →
        ∃ K : ι → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
        ∃ Hess₀ : ι → List (JetDirection (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        ∃ FJ : ι → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
          (∀ i, HasProductWeakJet (m + 1) μ₀ Ω₀ (fun p => U i p) (K i)) ∧
          (∀ i l, K i [some l] =ᵐ[μ₀] D i l) ∧
          (∀ i z, z.length ≤ m → ∀ l j,
            HasProductWeakDerivative μ₀ Ω₀ (Hess₀ i z l j) (K i (some l :: z)) (some j)) ∧
          (∀ i l j, HasProductWeakJet m μ₀ Ω₀ (Hess₀ i [] l j)
            (fun z => Hess₀ i z l j)) ∧
          (∀ i, HasProductWeakJet m μ₀ Ω₀ (fun p => F i p) (FJ i)) ∧
          (∀ i, FJ i [] =ᵐ[μ₀] fun p => (∑ j, ac i j p * K j [] p) +
            ∑ j, ∑ l, bc i j l p * K j [some l] p) ∧
          (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω₀ →
            (∫ p, ρ p * K i [] p * fderiv ℝ φ p (jetDirection none) ∂μ₀) =
              (∑ l, ∑ j, ∫ p, A l j p * K i [some l] p *
                fderiv ℝ φ p (jetDirection (some j)) ∂μ₀) -
              ∫ p, (ρ p * FJ i [] p + coefficientJet ρ [none] p * K i [] p) * φ p ∂μ₀) ∧
          (∑ i, (productJetNormSq (m + 1) (K i) +
            (∑ l, ∑ j, productJetNormSq m (fun z => Hess₀ i z l j)) +
              productJetNormSq m (FJ i))) ≤
            C * ∑ i, (‖U i‖ ^ 2 + (∑ l, ‖D i l‖ ^ 2) + ‖F i‖ ^ 2)

open private NormalizedChartEquation smallerLp smallerLp_coeFn smallerLp_norm
  inner_product_measure product_weak_jet_of_self productJetNormSq_nonneg
  normalized_chart_equation_congr normalized_chart_equation_restrict from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma zero_jet {n : ℕ} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (F : Lp ℝ 2 μ) :
    HasProductWeakJet 0 μ Ω F (fun _ => F) := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  intro z hz
  omega

private lemma zero_jet_norm {n : ℕ} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (F : Lp ℝ 2 μ) : productJetNormSq 0 (fun _ => F) = ‖F‖ ^ 2 := by
  simp only [productJetNormSq, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    Fintype.sum_unique]

private lemma coupled_interior_zero {ι : Type*} [Fintype ι]
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    nativeCoupledInteriorJetsContract (ι := ι) 0 g T := by
  classical
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
    _Γ _hΓ _hsub ac bc _ha _hb μ μ₀ Ω Ω₀ ρ A
  have ht : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hx : O₀ ⊆ O := subset_closure.trans hO₀O
  have hle : μ₀ ≤ μ := Measure.prod_mono (Measure.restrict_mono ht le_rfl)
    (Measure.restrict_mono hx le_rfl)
  have he : μ₀ = μ.restrict (Icc c d ×ˢ O₀) := inner_product_measure ht hx
  have ho : Ω₀ ⊆ Ω := Set.prod_mono (Ioo_subset_Ioo hac.le hdb.le) hx
  have hk : Ω₀ ⊆ Icc c d ×ˢ O₀ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨N, hN, hest⟩ := native_metric_jet_estimate 0 g T hg a b c d hac hcd hdb hKT
    α O O₀ hO hOc hOs hO₀ hO₀O
  refine ⟨N + 1, by positivity, ?_⟩
  intro U F D hD hF heq
  choose K Hess hK hKd hH hHm _hKt hn using fun i =>
    hest (U i) (D i) (fun _ => F i) (hD i) (heq i) (zero_jet Ω (F i))
  let FJ := fun i (_z : List (JetDirection (Module.finrank ℝ E))) => smallerLp hle (F i)
  have hFJ (i) : HasProductWeakJet 0 μ₀ Ω₀ (fun p => F i p) (FJ i) :=
    ⟨smallerLp_coeFn hle (F i), (zero_jet Ω₀ (smallerLp hle (F i))).2⟩
  refine ⟨K, Hess, FJ, hK, hKd, hH, hHm, hFJ, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [(hFJ i).1, ae_mono hle (hF i),
      ae_all_iff.mpr (fun j => (hK j).1),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun l => hKd j l))] with p hp hf hu hd
    simpa only [hu, hd] using hp.trans hf
  · intro i
    have hw := normalized_chart_equation_restrict hle he ho hk ρ A (U i) (F i) (D i) (heq i)
    apply normalized_chart_equation_congr ?_ ?_ ?_ hw
    · exact Lp.ext ((smallerLp_coeFn hle (U i)).trans (hK i).1.symm)
    · exact rfl
    · intro l
      exact Lp.ext ((smallerLp_coeFn hle (D i l)).trans (hKd i l).symm)
  · have hrow (i) : productJetNormSq 1 (K i) +
        (∑ l, ∑ j, productJetNormSq 0 (fun z => Hess i z l j)) +
          productJetNormSq 0 (FJ i) ≤
            (N + 1) * (‖U i‖ ^ 2 + (∑ l, ‖D i l‖ ^ 2) + ‖F i‖ ^ 2) := by
      have hh := hn i
      simp only [zero_jet_norm] at hh
      have hf : productJetNormSq 0 (FJ i) ≤ ‖F i‖ ^ 2 := by
        rw [show FJ i = (fun _ => smallerLp hle (F i)) from rfl, zero_jet_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (F i)) 2
      have hDn : 0 ≤ ∑ l, ‖D i l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [hh, hf, hDn, sq_nonneg ‖U i‖]
    simpa only [Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i))

private lemma coupled_interior_succ {ι : Type*} [Fintype ι] (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (ih : nativeCoupledInteriorJetsContract (ι := ι) m g T) :
    nativeCoupledInteriorJetsContract (ι := ι) (m + 1) g T := by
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
  have hx01 : O₀ ⊆ O₁ := subset_closure.trans h01
  have hO₁s := h1O.trans (subset_closure.trans hOs)
  let μ₁ := (volume.restrict (Icc e f)).prod (volume.restrict O₁)
  have h01μ : μ₀ ≤ μ₁ := Measure.prod_mono (Measure.restrict_mono ht01 le_rfl)
    (Measure.restrict_mono hx01 le_rfl)
  have hclosed₁ : Icc e f ×ˢ closure O₁ ⊆ Γ :=
    (Set.prod_mono ht10 (h1O.trans subset_closure)).trans hsub
  obtain ⟨N, hN, hfirst⟩ := ih hg a b e f hae hef hfb hKT α O O₁ hO hOc hOs hO₁ h1O
    Γ hΓ hsub ac bc ha hb
  obtain ⟨Ns, hNs, hnext⟩ := native_coupled_jet_step (ι := ι) m g T hg e f c d hec hcd hdf
    (ht10.trans hKT) α O₁ O₀ hO₁ hO₁c hO₁s hO₀ h01 Γ hΓ hclosed₁ ac bc ha hb
  refine ⟨Ns * N, mul_nonneg hNs hN, ?_⟩
  intro U F D hD hF heq
  obtain ⟨J, Hess, FJ, hJ, hJd, hH, _hHm, hFJ, hFformula, hPDE, hn⟩ :=
    hfirst U F D hD hF heq
  obtain ⟨K, Hess₀, FJ₀, hK, hKd, hH₀, hH₀m, hFJ₀, hFformula₀, hPDE₀, hn₀⟩ :=
    hnext J Hess (fun i => FJ i []) (fun i => product_weak_jet_of_self (hJ i))
      hH hFformula hPDE
  refine ⟨K, Hess₀, FJ₀, ?_, ?_, hH₀, hH₀m, ?_, hFformula₀, hPDE₀, ?_⟩
  · intro i
    exact ⟨(hK i).1.trans (ae_mono h01μ (hJ i).1), (hK i).2⟩
  · intro i l
    exact (hKd i l).trans (ae_mono h01μ (hJd i l))
  · intro i
    exact ⟨(hFJ₀ i).1.trans (ae_mono h01μ (hFJ i).1), (hFJ₀ i).2⟩
  · have hdrop : (∑ i, (productJetNormSq (m + 1) (J i) +
        ∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j))) ≤
          ∑ i, (productJetNormSq (m + 1) (J i) +
            (∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j)) +
              productJetNormSq m (FJ i)) :=
      Finset.sum_le_sum fun i _ =>
        le_add_of_nonneg_right (productJetNormSq_nonneg m (FJ i))
    have hb := hn₀.trans (mul_le_mul_of_nonneg_left (hdrop.trans hn) hNs)
    exact hb.trans_eq (by ring)

/-- Every finite-order coupled jet follows from the actual low-regularity normalized equation. -/
theorem native_coupled_interior_jets {ι : Type*} [Fintype ι] (m : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    nativeCoupledInteriorJetsContract (ι := ι) m g T := by
  induction m with
  | zero => exact coupled_interior_zero g T
  | succ m ih => exact coupled_interior_succ m g T ih

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
