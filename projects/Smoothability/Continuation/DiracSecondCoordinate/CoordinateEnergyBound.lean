import Continuation.DiracSecondCoordinate.DirectionalEnergy

/-! Uniform directional coordinate bounds from genuine integrated chart energy. -/
noncomputable section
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

/-- Actual cutoff coordinate energy uniformly controls any fixed unit-bounded direction. -/
theorem exists_derivativeL2_bound_of_chart_energy {S : Type*}
    (σ : S → ContMDiffSection I F ∞ V) (N : S → ℝ) (hN : ∀ u, 0 ≤ N u)
    (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (ha : tsupport χ ⊆ (chartAt H a).source)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (w : EuStd) (hw : ‖w‖ ≤ 1)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      (∫ y, ‖chartCoordinatesLinear I a b χ (σ u) y‖ ^ 2 +
        ‖fderiv ℝ (chartCoordinatesLinear I a b χ (σ u)) y‖ ^ 2) ≤ C * (N u) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u,
      ‖derivativeL2Linear I a b hχ ha hb w (σ u)‖ ≤ K * N u := by
  obtain ⟨C, hC, he⟩ := he
  refine ⟨1 + C, by linarith, ?_⟩
  intro u
  let f := chartCoordinatesLinear I a b χ (σ u)
  have hf := chartCoordinates_contDiff I a b hχ ha hb (σ u)
  have hfc := chartCoordinates_hasCompactSupport I a b ha (σ u)
  have hfv := chartCoordinates_memLp I a b hχ ha hb (σ u)
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  exact Smoothability.DiracSecondCoordinate.directionalL2_norm_le_of_energy f w hw hfv hfd
    (chartCoordinates_fderiv_memLp I a b hχ ha hb (σ u) w) C (N u) hC (hN u) (he u)
end IndexTheory.Index.HermitianSectionH1

namespace Smoothability.DiracSecondCoordinate
/-- A uniform two-parameter bound composes with a fixed-parameter estimate. -/
theorem exists_fixed_bound_trans {S A : Type*} (f g : S → A → ℝ) (h : S → ℝ)
    (hf : ∃ L : ℝ, 0 < L ∧ ∀ s a, f s a ≤ L * g s a) (a : A)
    (hg : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, g s a ≤ B * h s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, f s a ≤ K * h s := by
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨L * B, mul_nonneg hL.le hB, ?_⟩
  intro s
  exact (hf s a).trans
    ((mul_le_mul_of_nonneg_left (hg s) hL.le).trans_eq (mul_assoc L B _).symm)

/-- Uniform bounds compose through an actual equivalence without changing either norm. -/
theorem exists_bound_of_equiv {S T : Type*} (e : S ≃ T)
    (L : T → ℝ) (N : S → ℝ) (R : T → ℝ)
    (hL : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, L (e u) ≤ C * N u)
    (hR : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, N u ≤ B * R (e u)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, L v ≤ K * R v := by
  obtain ⟨C, hC, hL⟩ := hL
  obtain ⟨B, hB, hR⟩ := hR
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := e.surjective v
  exact (hL u).trans ((mul_le_mul_of_nonneg_left (hR u) hC).trans_eq (mul_assoc C B _).symm)
end Smoothability.DiracSecondCoordinate
