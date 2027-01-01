/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HarmonicEquation
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.PrincipalBounds
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.LocalHessian

/-! # Uniform interior second derivatives of harmonic functions on actual harmonic charts -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n
local notation "U" => ball (0 : E) r

theorem exists_local_hessian_holderBound_of_harmonic
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)) (f : ∀ s, M s → ℝ)
    (hf : ∀ s, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f s) (φ s '' U))
    (hh : ∀ s, ∀ x ∈ φ s '' U, laplacian (LeviCivita (g s)) (g s) (f s) x = 0) {V A : ℝ}
    (hv : ∀ s, ∀ x ∈ U, |f s (φ s x)| ≤ V)
    (hg : ∀ s, ∀ x ∈ U, Real.sqrt (normGradSqFun (g s) (f s) (φ s x)) ≤ A)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∃ K : ℝ≥0, ∀ s,
      (∀ x ∈ closedBall 0 t, ‖fderiv ℝ (fderiv ℝ (f s ∘ φ s)) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (fderiv ℝ (f s ∘ φ s))) (closedBall 0 t) := by
  classical
  let a s := (h s).chart.principal
  let u s := f s ∘ φ s
  let B := n * coordinateMetricBound n L
  let P := coordinateInverseBound n m
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hP : 0 ≤ P := div_nonneg (sq_nonneg _) (sq_nonneg _)
  let b := modelBasis n
  have hr := (h 0).chart.radius_pos
  let : NeZero n := ⟨by simpa only [Coordinates, finrank_euclideanSpace_fin] using
    (NeZero.ne (Module.finrank ℝ (Coordinates n)))⟩
  have hb s := (h s).scalarFluxBounds_of_harmonic (hf s) (hh s) (hg s)
  let Λ := Real.toNNReal (∑ _ : I, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
    modelBasisBound n)
  have hLip s i j : LipschitzOnWith Λ (a s i j) U := by
    obtain ⟨Λ', rfl, hΛ⟩ := (h s).principal_bounds
    exact hΛ i j
  have hsym s x (hx : x ∈ U) i j : a s i j x = a s j i x := by
    let z : coordinateBall n r := ⟨x, hx⟩
    change parameterScalar _ (z : E) = parameterScalar _ (z : E)
    simp only [parameterScalar_apply, IsChart.inverseEntry]
    exact (h s).chart.coordinateMetric.symm ..
  have hval : BoundedScalarFamilyOn U u := boundedScalarFamilyOn_of_le hv
  obtain ⟨D, hD⟩ := exists_norm_fderiv_bound_of_partials (u := u)
    (fun i => boundedScalarFamilyOn_of_le (fun s x hx => (hb s).gradient_bound x hx i))
  have hsub := closedBall_subset_ball (x := (0 : E)) (half_lt_self hr)
  obtain ⟨C, hC⟩ := exists_holderOnWith_fderiv_of_scalarFluxBounds isOpen_ball hB hb hval
    hLip hsym (isCompact_closedBall 0 (r / 2)) hsub hα ha
  obtain ⟨l, L', hl, hL', hEll⟩ := exists_ellipticityBounds_of_frame b B.toNNReal P.toNNReal
  have he s x (hx : x ∈ U) := (hb s).coercive x hx
  have hco s x (hx : x ∈ U) := (hb s).coefficient_bound x hx
  have hstd s := standardPrincipal_posDef b
    (posDef_of_coercivity hB (hsym s 0 (mem_ball_self hr)) (he s 0 (mem_ball_self hr)))
  obtain ⟨t, ht, htr, K, hK⟩ := exists_local_hessian_holderBound_of_harmonic_equations
    (0 : E) (half_pos hr) (fun s => standardPrincipal b (a s)) hl hL' hstd
    (fun s => hEll (a s) 0
      (by simpa only [Real.coe_toNNReal _ hP] using hco s 0 (mem_ball_self hr))
      (by simpa only [Real.coe_toNNReal _ hB] using he s 0 (mem_ball_self hr)))
    (fun s i j => (lipschitzOnWith_standardPrincipal b (a s) (hLip s) i j).mono
      (ball_subset_ball (half_lt_self hr).le))
    (B := Real.toNNReal ((∑ i, ‖b i‖) ^ 2 * P)) (fun s i j x hx =>
      (abs_standardPrincipal_le b (a s) (hco s x (hsub (ball_subset_closedBall hx))) i j).trans
        (Real.le_coe_toNNReal _))
    (fun s => (hb s).scalar_smooth.mono (ball_subset_ball (half_lt_self hr).le))
    (fun s x hx => (hv s x (hsub (ball_subset_closedBall hx))).trans (Real.le_coe_toNNReal V))
    (fun s x hx => hD s x (hsub (ball_subset_closedBall hx))) hα ha
    (fun s => (hC s).mono ball_subset_closedBall)
    (fun s x hx => (h s).chart.standard_harmonic (hf s) (hh s) (hsub (ball_subset_closedBall hx)))
  exact ⟨t, ht, htr.trans (half_lt_self hr), K, hK⟩

end DifferentialGeometry.HarmonicRadius
