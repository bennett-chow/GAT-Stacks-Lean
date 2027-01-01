/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeCoupledInteriorJets
import RicciFlow.Analysis.Sobolev.ScalarProductSmoothRepresentative

/-! # Smooth representatives of the actual coupled metric equation -/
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

/-- The same coupled weak field has a unique smooth representative solving the metric PDE. -/
def nativeCoupledSmoothContract {ι : Type*} [Fintype ι]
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
    let B := fun l j p => (ρ p)⁻¹ * A l j p
    let bvec := fun l (p : ℝ × Eucl) => (ρ p)⁻¹ *
      ∑ j, fderiv ℝ (fun y => A l j (p.1, y)) p.2 (EuclideanSpace.single j 1)
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ (U F : ι → Lp ℝ 2 μ) (D : ι → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i l, HasProductWeakDerivative μ Ω (D i l) (U i) (some l)) →
        (∀ i, F i =ᵐ[μ] fun p => (∑ j, ac i j p * U j p) +
          ∑ j, ∑ l, bc i j l p * D j l p) →
        (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p, ρ p * U i p * fderiv ℝ φ p (jetDirection none) ∂μ) =
            (∑ l, ∑ j, ∫ p, A l j p * D i l p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
            ∫ p, (ρ p * F i p + coefficientJet ρ [none] p * U i p) * φ p ∂μ) →
        ∃ V : ι → ℝ × Eucl → ℝ,
          (∀ i, ContDiffOn ℝ ∞ (V i) Ω₀) ∧
          (∀ i, (fun p => U i p) =ᵐ[μ₀] V i) ∧
          (∀ i l, (fun p => D i l p) =ᵐ[μ₀] coefficientJet (V i) [some l]) ∧
          (∀ i, (fun p => F i p) =ᵐ[μ₀] fun p => (∑ j, ac i j p * V j p) +
            ∑ j, ∑ l, bc i j l p * coefficientJet (V j) [some l] p) ∧
          (∀ i z, ContinuousOn z Ω₀ → z =ᵐ[μ₀] (fun p => U i p) → EqOn z (V i) Ω₀) ∧
          (∀ i m (J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀),
            HasProductWeakJet m μ₀ Ω₀ (fun p => U i p) J →
              ∀ w, w.length ≤ m → J w =ᵐ[μ₀] coefficientJet (V i) w) ∧
          (∀ i p, p ∈ Ω₀ → coefficientJet (V i) [none] p =
            (∑ l, ∑ j, B l j p * coefficientJet (V i) [some j, some l] p) +
            (∑ l, bvec l p * coefficientJet (V i) [some l] p) +
            ((∑ j, ac i j p * V j p) +
              ∑ j, ∑ l, bc i j l p * coefficientJet (V j) [some l] p)) ∧
          (∀ m, ∃ K : ι → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
            (∀ i, HasProductWeakJet (m + 1) μ₀ Ω₀ (fun p => U i p) (K i)) ∧
              (∑ i, productJetNormSq (m + 1) (K i)) ≤
                C m * ∑ i, (‖U i‖ ^ 2 + (∑ l, ‖D i l‖ ^ 2) + ‖F i‖ ^ 2))

open private productJetNormSq_nonneg native_chart_coefficients normalized_coefficients_smooth
  product_measure_ae_interior from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private productCylinder_measure smooth_coefficientJet productDerivative_identification from
  RicciFlow.Analysis.Sobolev.ScalarProductSmoothRepresentative
open private zero_jet from RicciFlow.Analysis.Sobolev.NativeCoupledInteriorJets

/-- Smoothness and the classical PDE hold for the same native coupled weak solution. -/
theorem native_coupled_smooth {ι : Type*} [Fintype ι]
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    nativeCoupledSmoothContract (ι := ι) g T := by
  classical
  intro hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
    Γ hΓ hsub ac bc ha hb μ μ₀ Ω Ω₀ ρ A B bvec
  choose C hC hest using fun m => native_coupled_interior_jets (ι := ι) m g T
    hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O Γ hΓ hsub ac bc ha hb
  refine ⟨C, hC, ?_⟩
  intro U F D hD hF heq
  have hjets (i) (m : ℕ) : ∃ J, HasProductWeakJet m μ₀ Ω₀ (fun p => U i p) J := by
    obtain ⟨K, _Hess, _FJ, hK, _⟩ := hest m U F D hD hF heq
    exact ⟨K i, (hK i).1, fun z hz j => (hK i).2 z (by omega) j⟩
  choose V hV hUV huniq hident using fun i =>
    exists_smoothRepresentative_of_productWeakJets c d O₀ hO₀ (fun p => U i p) (hjets i)
  obtain ⟨Ns, _hNs, hscalar⟩ := native_metric_jet_estimate 0 g T
    hg a b c d hac hcd hdb hKT α O O₀ hO hOc hOs hO₀ hO₀O
  choose J Hess hJ hJd hH _hHm hJt _hn using fun i =>
    hscalar (U i) (D i) (fun _ => F i) (hD i) (heq i) (zero_jet Ω (F i))
  have hDi (i l) : (fun p => D i l p) =ᵐ[μ₀] coefficientJet (V i) [some l] :=
    (hJd i l).symm.trans (hident i 1 (J i) (hJ i) [some l] (by simp))
  have hle : μ₀ ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl)
  let Q := fun i p => (∑ j, ac i j p * V j p) +
    ∑ j, ∑ l, bc i j l p * coefficientJet (V j) [some l] p
  have hFi (i) : (fun p => F i p) =ᵐ[μ₀] Q i := by
    filter_upwards [ae_mono hle (hF i), ae_all_iff.mpr hUV,
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (hDi j))] with p hf hu hd
    simpa only [Q, hu, hd] using hf
  refine ⟨V, hV, hUV, hDi, hFi, huniq, hident, ?_, ?_⟩
  · have hΩ₀ : IsOpen Ω₀ := isOpen_Ioo.prod hO₀
    have hinside : Ω₀ ⊆ Γ := (Set.prod_mono
      ((Ioo_subset_Icc_self.trans (Icc_subset_Icc hac.le hdb.le)))
      ((subset_closure.trans hO₀O).trans subset_closure)).trans hsub
    have hc₀ := native_chart_coefficients (I := I) (T := T) (g := g) hg α
    have hmetric : Ω₀ ⊆ T.regular ×ˢ Chart.chartTargetEuclid (I := I) α :=
      Set.prod_mono (Ioo_subset_Icc_self.trans ((Icc_subset_Icc hac.le hdb.le).trans hKT))
        ((subset_closure.trans hO₀O).trans (subset_closure.trans hOs))
    have hcoeff := normalized_coefficients_smooth hΩ₀ A (hc₀.2.1.mono hmetric)
      (fun p hp => hc₀.2.2.2 p (hmetric hp)) (fun l j => (hc₀.2.2.1 l j).mono hmetric)
    have hQ (i) : ContDiffOn ℝ ∞ (Q i) Ω₀ :=
      (ContDiffOn.sum fun j _ => ((ha i j).mono hinside).mul (hV j)).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
          ((hb i j l).mono hinside).mul (smooth_coefficientJet hΩ₀ (hV j) [some l]))
    have hHid (i l j) : Hess i [] l j =ᵐ[μ₀] coefficientJet (V i) [some j, some l] :=
      productDerivative_identification hO₀ (Hess i [] l j)
        (smooth_coefficientJet hΩ₀ (hV i) [some l])
        (hident i 1 (J i) (hJ i) [some l] (by simp)) (some j) (hH i [] (by simp) l j)
    intro i
    have ht := hident i 1 (J i) (hJ i) [none] (by simp)
    have he : coefficientJet (V i) [none] =ᵐ[μ₀] fun p =>
        (∑ l, ∑ j, B l j p * coefficientJet (V i) [some j, some l] p) +
        (∑ l, bvec l p * coefficientJet (V i) [some l] p) + Q i p := by
      filter_upwards [ht, hJt i, hFi i, ae_all_iff.mpr (hDi i),
        ae_all_iff.mpr (fun l => ae_all_iff.mpr (hHid i l))] with p ht hp hf hd hh
      simpa only [ht, hd, hh, hf] using hp
    have hR : ContDiffOn ℝ ∞ (fun p =>
        (∑ l, ∑ j, B l j p * coefficientJet (V i) [some j, some l] p) +
        (∑ l, bvec l p * coefficientJet (V i) [some l] p) + Q i p) Ω₀ :=
      ((ContDiffOn.sum fun l _ => ContDiffOn.sum fun j _ =>
        (hcoeff.1 l j).mul (smooth_coefficientJet hΩ₀ (hV i) [some j, some l])).add
        (ContDiffOn.sum fun l _ =>
          (hcoeff.2 l).mul (smooth_coefficientJet hΩ₀ (hV i) [some l]))).add (hQ i)
    dsimp only [μ₀] at he
    rw [productCylinder_measure] at he
    exact Measure.eqOn_open_of_ae_eq he hΩ₀
      (smooth_coefficientJet hΩ₀ (hV i) [none]).continuousOn hR.continuousOn
  · intro m
    obtain ⟨K, Hess, FJ, hK, _hKd, _hH, _hHm, _hFJ, _hFformula, _hPDE, hn⟩ :=
      hest m U F D hD hF heq
    refine ⟨K, hK, le_trans ?_ hn⟩
    apply Finset.sum_le_sum
    intro i _
    have hh : 0 ≤ ∑ l, ∑ j, productJetNormSq m (fun z => Hess i z l j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg m _
    linarith only [hh, productJetNormSq_nonneg m (FJ i)]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
