/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.UpperEnergyCutoff
import CheegerColdingNaber.Analysis.Integration.GreenCentered

/-! A one-sided weak cutoff bounds positive corrected smooth Laplacians. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An upper value bound and a one-sided viscosity cutoff bound control the
corrected Laplacian against every smaller smooth test. No absolute Laplacian
bound on the cutoff is required. -/
theorem integral_test_corrected_laplacian_le_upper_deficit
    (g : SmoothRiemannianMetric I M) {u b χ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hb : Continuous b) {L : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) {K : Set M} (hK : IsCompact K)
    (hχK : tsupport χ ⊆ interior K) (hχ1 : ∀ x, χ x ≤ 1)
    {a D : ℝ} (hD : 0 ≤ D) (ha : ∀ x ∈ K, u x ≤ a)
    (hb0 : ∀ x ∈ K, 0 ≤ b x)
    (hpositive : ∀ x ∈ K, 0 ≤ ΔG g ⟨u, hu⟩ x + b x)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    (φ : C^∞⟮I, M; ℝ⟯) (hφc : HasCompactSupport (φ : M → ℝ))
    (hφK : tsupport (φ : M → ℝ) ⊆ K)
    (hφχ : ∀ x, φ x ≤ χ x) :
    (∫ x, φ x * (ΔG g ⟨u, hu⟩ x + b x) ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, a - u x ∂riemannianVolumeMeasure I M g) +
        ∫ x in K, b x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hχcont := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hχ
  have hΔcont := (Δ_g_contMDiff g ⟨u, hu⟩).continuous
  have htest : (∫ x, φ x * (ΔG g ⟨u, hu⟩ x + b x) ∂μ) ≤
      ∫ x, χ x * (ΔG g ⟨u, hu⟩ x + b x) ∂μ := by
    apply integral_mono
      ((φ.contMDiff.continuous.mul (hΔcont.add hb)).integrable_of_hasCompactSupport
        hφc.mul_right)
      ((hχcont.mul (hΔcont.add hb)).integrable_of_hasCompactSupport hχc.mul_right)
    intro x
    change φ x * (ΔG g ⟨u, hu⟩ x + b x) ≤ χ x * (ΔG g ⟨u, hu⟩ x + b x)
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hφχ x) (hpositive x hx)
    · have hφz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφK h))
      have hχz : χ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (interior_subset (hχK h)))
      simp only [hφz, hχz, zero_mul, le_refl]
  have hbnd : (∫ x, χ x * b x ∂μ) ≤ ∫ x in K, b x ∂μ := by
    have heq : (∫ x, χ x * b x ∂μ) = ∫ x in K, χ x * b x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (hχK h))), zero_mul]
    rw [heq]
    apply setIntegral_mono_on
      ((hχcont.mul hb).continuousOn.integrableOn_compact hK)
      (hb.continuousOn.integrableOn_compact hK) hK.measurableSet
    intro x hx
    exact mul_le_of_le_one_left (hb0 x hx) (hχ1 x)
  have hweak := integral_lipschitz_cutoff_laplacian_le_upper_deficit
    g hu hχ hχc hK hχK hD ha hupper
  have hsplit : (∫ x, χ x * (ΔG g ⟨u, hu⟩ x + b x) ∂μ) =
      (∫ x, χ x * ΔG g ⟨u, hu⟩ x ∂μ) + ∫ x, χ x * b x ∂μ := by
    simp_rw [mul_add]
    exact integral_add
      ((hχcont.mul hΔcont).integrable_of_hasCompactSupport hχc.mul_right)
      ((hχcont.mul hb).integrable_of_hasCompactSupport hχc.mul_right)
  exact htest.trans (hsplit.le.trans (add_le_add hweak hbnd))

end DifferentialGeometry
