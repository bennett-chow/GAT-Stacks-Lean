/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.LocalAffineJets
import RicciFlow.CheegerJiangNaber.Sharp.Energies

/-! The actual local coordinate construction in equation `e:udef`.
The harmonicity and corrected-energy estimate are proved. Existence of the
Poisson functions, separation of vertices, and Gram normalization remain open. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The scalar coordinate `(h₁-h₀-d²)/(2d)` from equation `e:udef`.
In geometric applications `d` is the positive intrinsic distance of the vertices. -/
def poissonDifferenceCoordinate (h₀ h₁ : M → ℝ) (d : ℝ) : M → ℝ :=
  fun y => (h₁ y - h₀ y - d ^ 2) / (2 * d)

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Local smoothness is enough for the coordinate construction. -/
theorem poissonDifferenceCoordinate_smooth {h₀ h₁ : M → ℝ} {U : Set M}
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    (d : ℝ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (poissonDifferenceCoordinate h₀ h₁ d) U :=
  ((h₁s.sub h₀s).sub (contMDiffOn_const (c := d ^ 2))).div_const (2 * d)

omit [TopologicalSpace M] [T2Space M] in
private theorem poissonDifferenceCoordinate_eq (h₀ h₁ : M → ℝ) (d : ℝ) :
    poissonDifferenceCoordinate h₀ h₁ d =
      fun y => (2 * d)⁻¹ * h₁ y + (-(2 * d)⁻¹) * h₀ y + (-(2 * d)⁻¹) * d ^ 2 := by
  funext y
  unfold poissonDifferenceCoordinate
  ring

omit [I.Boundaryless] [T2Space M] in
/-- The gradient is the normalized difference of the actual gradients. -/
theorem grad_poissonDifferenceCoordinate (g : SmoothRiemannianMetric I M)
    {h₀ h₁ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    (d : ℝ) {y : M} (hy : y ∈ U) :
    gradFun g (poissonDifferenceCoordinate h₀ h₁ d) y =
      (2 * d)⁻¹ • (gradFun g h₁ y - gradFun g h₀ y) := by
  rw [poissonDifferenceCoordinate_eq]
  change gradFun g (fun z => (2 * d)⁻¹ * h₁ z + (-(2 * d)⁻¹) * h₀ z +
    (-(2 * d)⁻¹ * d ^ 2)) y = _
  rw [gradFun_affine_two g _ _ _
    ((h₁s.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((h₀s.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  module

/-- The metric offsets cancel exactly in the Hessian of the coordinate. -/
theorem hessian_poissonDifferenceCoordinate (g : SmoothRiemannianMetric I M)
    {h₀ h₁ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    (d : ℝ) {y : M} (hy : y ∈ U) :
    hessTensorAt g (poissonDifferenceCoordinate h₀ h₁ d) y =
      (2 * d)⁻¹ • ((hessTensorAt g h₁ y - (2 : ℝ) • metricTensor0S g y) -
        (hessTensorAt g h₀ y - (2 : ℝ) • metricTensor0S g y)) := by
  rw [poissonDifferenceCoordinate_eq]
  change hessTensorAt g (fun z => (2 * d)⁻¹ * h₁ z + (-(2 * d)⁻¹) * h₀ z +
    (-(2 * d)⁻¹ * d ^ 2)) y = _
  rw [hessTensorAt_affine_two_on g _ _ _ hU h₁s h₀s hy]
  module

omit [I.Boundaryless] in
/-- Equal Poisson right sides cancel, producing a genuinely harmonic function. -/
theorem poissonDifferenceCoordinate_harmonic (g : SmoothRiemannianMetric I M)
    {h₀ h₁ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    (hΔ : ∀ y ∈ U, laplacian (LeviCivita g) g h₁ y = laplacian (LeviCivita g) g h₀ y)
    (d : ℝ) {y : M} (hy : y ∈ U) :
    laplacian (LeviCivita g) g (poissonDifferenceCoordinate h₀ h₁ d) y = 0 := by
  rw [poissonDifferenceCoordinate_eq]
  change laplacian (LeviCivita g) g
    (fun z => (2 * d)⁻¹ * h₁ z + (-(2 * d)⁻¹) * h₀ z + (-(2 * d)⁻¹ * d ^ 2)) y = _
  rw [laplacian_affine_two_on g _ _ _ hU h₁s h₀s hy, hΔ y hy]
  ring

/-- The pointwise sharp linear energy transfer from two Poisson regularizations
to their harmonic difference, with the exact separation factor `1/(2d²)`.
This includes the signed Ricci term and both gradient corrections. -/
theorem sharpEnergy_poissonDifferenceCoordinate_le (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {h₀ h₁ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    {d : ℝ} (hd : 0 < d) {y : M} (hy : y ∈ U) :
    sharpScalarEnergy g n δ (poissonDifferenceCoordinate h₀ h₁ d) y ≤
      (2 * d ^ 2)⁻¹ * (sharpPoissonEnergy g n δ h₁ y + sharpPoissonEnergy g n δ h₀ y) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ) - 1) * δ ^ 2 := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg δ)
  unfold sharpScalarEnergy
  rw [hessian_poissonDifferenceCoordinate g hU h₀s h₁s d hy,
    grad_poissonDifferenceCoordinate g hU h₀s h₁s d hy, correctedJetEnergy_smul]
  have h := mul_le_mul_of_nonneg_left
    (correctedJetEnergy_sub_le g hκ (by simpa only [neg_mul] using hRic) y
      (hessTensorAt g h₁ y - (2 : ℝ) • metricTensor0S g y)
      (hessTensorAt g h₀ y - (2 : ℝ) • metricTensor0S g y)
      (gradFun g h₁ y) (gradFun g h₀ y)) (sq_nonneg ((2 * d)⁻¹))
  convert h using 1
  unfold sharpPoissonEnergy
  field_simp [hd.ne']

end CheegerJiangNaber
