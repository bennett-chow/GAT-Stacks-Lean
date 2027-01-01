/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopFieldDerivative
import RicciFlow.VolumeDichotomy.SignedTopEigenHessian

/-! # Directional rotation of the constructed manifold top field -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem scalar_deriv_curve {a : M → ℝ} {c : ℝ → M} {t : ℝ}
    (ha : MDifferentiableAt I 𝓘(ℝ) a (c t))
    (hc : MDifferentiableAt 𝓘(ℝ) I c t) :
    deriv (a ∘ c) t = mvfderiv I a (c t) (mfderiv 𝓘(ℝ) I c t 1) := by
  have h := mvfderiv_comp_apply t ha hc (1 : TangentSpace 𝓘(ℝ, ℝ) t)
  rw [← h]
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  change deriv (a ∘ c) t = fderiv ℝ (a ∘ c) t 1
  exact fderiv_apply_one_eq_deriv.symm

/-- Unit normalization and the genuine local eigen-equation determine every
directional coefficient derivative; no derivative equation is assumed. -/
theorem horizontal_unit_top_coefficients_directional_gap
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (hu0 : ∀ j, u j x = if j = k then 1 else 0)
    (he : ∀ᶠ y in 𝓝 x, (∑ j, (u j y) ^ 2) = 1 ∧
      horizontalHodgeSectionalMatrix g Y y *ᵥ (fun j => u j y) =
        Matrix.trace (horizontalHodgeSectionalMatrix g Y y *
          topLineProjection (horizontalHodgeSectionalMatrix g Y y)) • (fun j => u j y))
    (V : TangentSpace I x) :
    mvfderiv I (u k) x V = 0 ∧ ∀ j, j ≠ k →
      (μ k - μ j) * mvfderiv I (u j) x V =
        mvfderiv I (fun y => horizontalHodgeSectionalMatrix g Y y j k) x V := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, ε, hε, hx, hvel, hgeo, _⟩ :=
    exists_geodesic_segment_with_initial_velocity g x V (U := univ) univ_mem
  subst x
  have hγ := contMDiffAt_of_isGeodesicAt (hgeo 0 ⟨by linarith, hε.le⟩)
  have hd (a : M → ℝ) (ha : ContMDiffAt I 𝓘(ℝ) ∞ a (γ 0)) :
      HasDerivAt (a ∘ γ) (mvfderiv I a (γ 0) V) 0 := by
    have hs : ContDiffAt ℝ ∞ (a ∘ γ) 0 :=
      contMDiffAt_iff_contDiffAt.mp (ha.comp 0 hγ)
    have heq : deriv (a ∘ γ) 0 = mvfderiv I a (γ 0) V := by
      simpa only [hvel] using scalar_deriv_curve
        (ha.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    simpa only [heq] using (hs.differentiableAt (by simp)).hasDerivAt
  let A := horizontalHodgeSectionalMatrix g Y
  let w := fun y => Matrix.trace (A y * topLineProjection (A y))
  have hA i j : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) (γ 0) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (γ 0)
  have hu := fun j => hd (u j) (u j).contMDiff.contMDiffAt
  have hw := hd w (horizontal_top_value_contMDiffAt g Y hdom)
  have heγ := hγ.continuousAt.tendsto.eventually he
  have hEq : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i,
      ∑ j, A (γ s) i j * u j (γ s) = w (γ s) * u i (γ s) := by
    filter_upwards [heγ] with s hs i
    exact congrFun hs.2 i
  have hzero : (fun j => u j (γ 0)) = (fun j => if j = k then 1 else 0) := funext hu0
  have hw0 : w (γ 0) = μ k := by
    simp [w, A, hdiag, topLineProjection_diagonal_simple_top μ k hgap,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  exact ⟨unit_principal_derivative_zero k hu hzero (heγ.mono fun _ h => h.1),
    eigenline_rotation_gap k (fun i j => hd _ (hA i j)) hu hw hEq hdiag hzero hw0⟩

end RicciFlow.VolumeDichotomy
