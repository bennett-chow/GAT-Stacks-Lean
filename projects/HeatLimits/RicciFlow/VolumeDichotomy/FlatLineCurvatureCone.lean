/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalEvolutionFactorFrames
import RicciFlow.VolumeDichotomy.SectionalMinimumInFactor
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-! # From the horizontal Hodge matrix to the full curvature operator -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]

private theorem cone_iff_quad (g : SmoothRiemannianMetric I N) (p : N) :
    metricAlgebraicCurvatureTensorAt g p ∈ algebraicCurvatureOperatorNonnegativeCone ↔
    ∀ (n : ℕ) (a : Fin n → ℝ) (v w : Fin n → TangentSpace I p),
      0 ≤ ∑ i, ∑ j, a i * a j * metricRm04StandardAt g p (v i) (w i) (w j) (v j) := by
  rw [mem_algebraicCurvatureOperatorNonnegativeCone]
  rfl

/-- The full curvature-operator cone transfers back through a genuine local
diffeomorphism. This tests arbitrary bivectors, including sums of simple ones. -/
theorem curvatureOperator_nonneg_of_localPull (G : SmoothRiemannianMetric J M)
    (φ : N → M) (hφ : IsLocalDiffeomorph I J ∞ φ) (p : N)
    (h : metricAlgebraicCurvatureTensorAt (localPullMetric G φ hφ) p ∈
      algebraicCurvatureOperatorNonnegativeCone) :
    metricAlgebraicCurvatureTensorAt G (φ p) ∈ algebraicCurvatureOperatorNonnegativeCone := by
  let e := hφ.mfderivToContinuousLinearEquiv (by simp) p
  have hv (v : TangentSpace J (φ p)) : mfderiv I J φ p (e.symm v) = v := by
    rw [← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact e.apply_symm_apply v
  rw [cone_iff_quad] at h ⊢
  intro n a v w
  simpa only [metricRm04StandardAt_localPullMetric, hv] using
    h n a (fun i => e.symm (v i)) (fun i => e.symm (w i))

/-- All terms involving the one-dimensional factor vanish, even for
arbitrary tangent vectors having nonzero components in both factors. -/
theorem flat_line_curvature_eval [I.Boundaryless] (g : SmoothRiemannianMetric I N)
    (O : TopologicalSpace.Opens ℝ) (p : N × O)
    (a b c d : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    metricRm04StandardAt (g.prod ((euclideanMetric (E := ℝ)).restrictOpen O)) p a b c d =
      metricRm04StandardAt g p.1 a.1 b.1 c.1 d.1 := by
  rw [metricRm04StandardAt_apply, metricRm04At_productMetric_apply,
    metricRm04At_eq_zero_of_finrank_le_one _ (by simp) p.2]
  set_option backward.isDefEq.respectTransparency false in
    change _ + 0 = _
  rw [add_zero]
  change metricRm04At g p.1 _ = metricRm04At g p.1 (vec4 a.1 b.1 c.1 d.1)
  congr 1
  funext i
  fin_cases i <;> rfl

end Pullback

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]

/-- Positive semidefiniteness of a scalar-normalized horizontal matrix in
one adapted frame gives nonnegativity of both the intrinsic three-dimensional
operator and the full operator on the four-dimensional product chart. -/
theorem full_curvature_cone_of_horizontal_matrix [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (hdim : Module.finrank ℝ E = 3) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (p : N × O) (b : Fin 4 → TangentSpace J (φ p))
    (hON : ∀ i j, G.inner (φ p) (b i) (b j) = if i = j then 1 else 0)
    (hv : mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ p (0, 1) = b 0)
    {S : ℝ} (hS : 0 < S)
    (hmat : (S⁻¹ • pointwiseHorizontalHodgeMatrix G (φ p) (fun i => b i.succ)).PosSemidef) :
    metricAlgebraicCurvatureTensorAt g p.1 ∈ algebraicCurvatureOperatorNonnegativeCone ∧
    metricAlgebraicCurvatureTensorAt G (φ p) ∈ algebraicCurvatureOperatorNonnegativeCone := by
  have hμ := (posSemidef_iff_minimumRayleighQuotient3_nonneg hmat.isHermitian).mp hmat
  rw [minimumRayleighQuotient3_smul_nonneg (inv_nonneg.mpr hS.le),
    minimumRayleigh_adapted_frame_eq_threeFactor_least g G hdim O φ hφ hprod p b hON hv] at hμ
  have hc := (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    g (x := p.1) hdim).mp (nonneg_of_mul_nonneg_right hμ (inv_pos.mpr hS))
  refine ⟨hc,curvatureOperator_nonneg_of_localPull (I := I.prod 𝓘(ℝ, ℝ)) G φ hφ p ?_⟩
  rw [hprod, cone_iff_quad]
  intro n a v w
  simpa only [flat_line_curvature_eval] using
    (cone_iff_quad g p.1).mp hc n a (fun i => (v i).1) (fun i => (w i).1)

end RicciFlow.VolumeDichotomy
