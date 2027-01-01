/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.LocalSchauder
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.JetModulus

/-! # Uniform inhomogeneous scalar Schauder estimates in native harmonic-chart frames -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem standardPrincipal_eq_model_contraction (a : MatrixField n) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    (∑ p, ∑ q, standardPrincipal (modelBasis n) a p q x *
      fderiv ℝ (fun y => fderiv ℝ u y (e q)) x (e p)) =
      ∑ i, ∑ j, a i j x * partialDeriv i (partialDeriv j u) x := by
  change (∑ p, ∑ q, standardPrincipal (modelBasis n) a p q x *
    jetDir (e p) (jetDir (e q) u) x) = ∑ i, ∑ j, a i j x * jetDir _ (jetDir _ u) x
  simp only [jetDir_jetDir_eq_hessian hu, contract_standardPrincipal]

variable [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)}
local notation "U" => ball (0 : E) r

theorem exists_local_hessian_holderBound_in_charts
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s))
    {R : ℝ} (hR : 0 < R) (hRr : R ≤ r) {u f : ℕ → E → ℝ}
    (hs : ∀ s, ContDiffOn ℝ ∞ (u s) (ball 0 R))
    {M₀ : ℝ} (hb : ∀ s, ∀ x ∈ ball 0 R, |u s x| ≤ M₀)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1)
    (hd : UniformHolderBound α (fun s (x : ball (0 : E) R) => fderiv ℝ (u s) x))
    (hf : UniformHolderBound α (fun s (x : ball (0 : E) R) => f s x))
    (he : ∀ s, ∀ x ∈ ball 0 R, ∑ i, ∑ j, (h s).chart.principal i j x *
      partialDeriv i (partialDeriv j (u s)) x = f s x) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ ∃ K : ℝ≥0, ∀ s,
      (∀ x ∈ closedBall 0 t, ‖fderiv ℝ (fderiv ℝ (u s)) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (fderiv ℝ (u s))) (closedBall 0 t) := by
  classical
  let a s := (h s).chart.principal
  let B := n * coordinateMetricBound n L
  let P := coordinateInverseBound n m
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hP : 0 ≤ P := coordinateInverseBound_nonneg n m
  let b := modelBasis n
  have hr := (h 0).chart.radius_pos
  let : NeZero n := ⟨by simpa only [Coordinates, finrank_euclideanSpace_fin] using
    (NeZero.ne (Module.finrank ℝ (Coordinates n)))⟩
  let Λ := Real.toNNReal (∑ _ : Idx, (Real.toNNReal (inversePartialBound n m L r) : ℝ) *
    modelBasisBound n)
  have hLip s i j : LipschitzOnWith Λ (a s i j) U := by
    obtain ⟨Λ', rfl, hΛ⟩ := (h s).principal_bounds
    exact hΛ i j
  have hsym s x (hx : x ∈ U) i j : a s i j x = a s j i x := by
    let z : coordinateBall n r := ⟨x, hx⟩
    change parameterScalar _ (z : E) = parameterScalar _ (z : E)
    simp only [parameterScalar_apply, IsChart.inverseEntry]
    exact (h s).chart.coordinateMetric.symm ..
  have hcoe s x (hx : x ∈ U) (d : Idx → ℝ) : ∑ i, d i ^ 2 ≤
      B * ∑ i, ∑ j, a s i j x * d i * d j := by
    let z : coordinateBall n r := ⟨x, hx⟩
    change _ ≤ _ * ∑ i, ∑ j, parameterScalar _ (z : E) * d i * d j
    simpa only [parameterScalar_apply] using (h s).chart.inverseEntry_coercive (h s).ellipticity z d
  have hco s x (hx : x ∈ U) (i j : Idx) : |a s i j x| ≤ P := by
    let z : coordinateBall n r := ⟨x, hx⟩
    change |parameterScalar _ (z : E)| ≤ _
    rw [parameterScalar_apply, IsChart.inverseEntry, (h s).chart.inner_grad_linearCoordinate]
    exact (h s).chart.chartInvGram_bound (h s).ellipticity z i j
  obtain ⟨l, L', hl, hL', hEll⟩ := exists_ellipticityBounds_of_frame b B.toNNReal P.toNNReal
  have hstd s := standardPrincipal_posDef b
    (posDef_of_coercivity hB (hsym s 0 (mem_ball_self hr)) (hcoe s 0 (mem_ball_self hr)))
  obtain ⟨J, C, hJ, hC⟩ := hd
  exact exists_local_hessian_holderBound_of_elliptic_equations (0 : E) hR
    (fun s => standardPrincipal b (a s)) hl hL' hstd
    (fun s => hEll (a s) 0
      (by simpa only [Real.coe_toNNReal _ hP] using hco s 0 (mem_ball_self hr))
      (by simpa only [Real.coe_toNNReal _ hB] using hcoe s 0 (mem_ball_self hr)))
    (fun s i j => (lipschitzOnWith_standardPrincipal b (a s) (hLip s) i j).mono
      (ball_subset_ball hRr))
    (B := Real.toNNReal ((∑ i, ‖b i‖) ^ 2 * P)) (fun s i j x hx =>
      (abs_standardPrincipal_le b (a s) (hco s x (ball_subset_ball hRr hx)) i j).trans
        (Real.le_coe_toNNReal _)) hs
    (fun s x hx => (hb s x hx).trans (Real.le_coe_toNNReal _))
    (fun s x hx => hJ s ⟨x, hx⟩) hα ha (fun s x hx y hy => hC s ⟨x, hx⟩ ⟨y, hy⟩) hf
    (fun s x hx => (standardPrincipal_eq_model_contraction (a s)
      (((hs s).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))).trans (he s x hx))

end DifferentialGeometry.HarmonicRadius
