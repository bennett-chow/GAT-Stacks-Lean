import Continuation.DiracSecondCoordinate.CoordinateEnergyBound

/-! Genuine coordinate-value L2 bounds from accepted integrated chart energy. -/
noncomputable section
open MeasureTheory
namespace Smoothability.DiracFirstJetImage
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value part of actual chart energy controls its original L2 norm. -/
theorem valueL2_norm_le_of_energy
    (f : EuclideanSpace ℝ (Fin n) → F)
    (hf : MemLp f 2 volume) (hdf : MemLp (fderiv ℝ f) 2 volume)
    (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (henergy : (∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) ≤ C * N ^ 2) :
    ‖hf.toLp f‖ ≤ (1 + C) * N := by
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 := by
    rw [MemLp.norm_toLp_sq_integral]
    apply integral_mono
      (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
        (hdf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))
    exact fun _ => le_add_of_nonneg_right (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) hN)).mp
  have h := hsq.trans henergy
  nlinarith [mul_nonneg hC (sq_nonneg N), mul_nonneg (sq_nonneg C) (sq_nonneg N)]
end Smoothability.DiracFirstJetImage

namespace IndexTheory.Index.HermitianSectionH1
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A uniform genuine chart-energy estimate controls original coordinate L2 values. -/
theorem exists_coordinateL2_bound_of_chart_energy {S : Type*}
    (σ : S → ContMDiffSection I F ∞ V) (N : S → ℝ) (hN : ∀ u, 0 ≤ N u)
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      (∫ y, ‖chartCoordinatesLinear I a b χ (σ u) y‖ ^ 2 +
        ‖fderiv ℝ (chartCoordinatesLinear I a b χ (σ u)) y‖ ^ 2) ≤ C * (N u) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u,
      (eLpNorm (chartCoordinatesLinear I a b χ (σ u)) 2 volume).toReal ≤ K * N u := by
  obtain ⟨C, hC, he⟩ := he
  refine ⟨1 + C, by linarith, ?_⟩
  intro u
  let f := chartCoordinatesLinear I a b χ (σ u)
  have hf := chartCoordinates_contDiff I a b hχ ha hb (σ u)
  have hfc := chartCoordinates_hasCompactSupport I a b ha (σ u)
  have hfv := chartCoordinates_memLp I a b hχ ha hb (σ u)
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  simpa only [Lp.norm_toLp] using
    Smoothability.DiracFirstJetImage.valueL2_norm_le_of_energy f hfv hfd C (N u) hC (hN u) (he u)
/-- Conversion uses the norm of the same MemLp.toLp directional derivative. -/
theorem exists_derivative_eLpNorm_bound_of_toLp {S : Type*}
    (σ : S → ContMDiffSection I F ∞ V) (N : S → ℝ)
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet) (v : EuStd)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ u,
      ‖derivativeL2Linear I a b hχ ha hb v (σ u)‖ ≤ K * N u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u,
      (eLpNorm (fun y => fderiv ℝ (chartCoordinatesLinear I a b χ (σ u)) y v)
        2 volume).toReal ≤ K * N u := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  intro u
  simpa only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp] using h u
end IndexTheory.Index.HermitianSectionH1
