/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopCurveTrace
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import DifferentialGeometry.Geometry.Geodesic.LocalSegment

/-! # Intrinsic Hessian of the actual top curvature value at a simple eigenline -/

noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem scalar_deriv_along_curve {u : M → ℝ} {c : ℝ → M} {t : ℝ}
    (hu : MDifferentiableAt I 𝓘(ℝ) u (c t)) (hc : MDifferentiableAt 𝓘(ℝ) I c t) :
    deriv (u ∘ c) t = mvfderiv I u (c t) (mfderiv 𝓘(ℝ) I c t 1) := by
  have h := mvfderiv_comp_apply t hu hc (1 : TangentSpace 𝓘(ℝ, ℝ) t)
  rw [← h]
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  change deriv (u ∘ c) t = fderiv ℝ (u ∘ c) t 1
  exact (fderiv_apply_one_eq_deriv).symm

/-- Local smoothness of the top eigenvalue in the spectral domain. -/
theorem horizontal_top_value_contMDiffAt (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) {x : M}
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    let A := horizontalHodgeSectionalMatrix g Y
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => Matrix.trace (A y * topLineProjection (A y))) x := by
  intro A
  let tr : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 3) ℝ ℝ)
  have hP : ContDiffAt ℝ ∞ topLineProjection (A x) := (interior_subset hdom).1.of_le (by simp)
  have hT : ContDiffAt ℝ ∞ (fun B : Mat => Matrix.trace (B * topLineProjection B)) (A x) :=
    tr.contDiff.contDiffAt.comp (A x) (contDiffAt_id.mul hP)
  exact hT.contMDiffAt.comp x (horizontalHodgeSectionalMatrix_contMDiffAt g Y x)

variable [I.Boundaryless]

/-- A tangent vector determines the second variation intrinsically. The proof
chooses its geodesic and obtains the actual coefficients by the chain rule. -/
theorem horizontal_top_eigenvalue_hessian
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (b : Fin 3 → TangentSpace I x) (G : PotentialSynchronousFrameAt g f x b)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain)
    (V : TangentSpace I x) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let w := fun y => Matrix.trace (A y * topLineProjection (A y))
    abstractHessian g w x V V = abstractHessian g (fun y => A y k k) x V V +
      2 * ∑ j ∈ Finset.univ.erase k, (mvfderiv I (fun y => A y j k) x V) ^ 2 / (μ k - μ j) := by
  intro A w
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, ε, hε, hx, hvel, hgeo, _⟩ :=
    exists_geodesic_segment_with_initial_velocity g x V (U := univ) univ_mem
  subst x
  have hg := hgeo 0 ⟨by linarith, hε.le⟩
  have hγ := contMDiffAt_of_isGeodesicAt hg
  have eq_hess (u : M → ℝ) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ 0)) :
      abstractHessian g u (γ 0) V V = iteratedDeriv 2 (u ∘ γ) 0 := by
    have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1 =
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := rfl
    have h := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
      (hu.of_le (by simp)) (hγ.of_le (by simp))
      (BoundarylessManifold.isInteriorPoint (I := I)) (hg.hasGeodesicEquationAt g)
    simpa only [hv, hvel] using h
  have hentry (i j : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) (γ 0) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair i).1, G.horizontal (horizontalHodgePair i).2,
        G.horizontal (horizontalHodgePair j).2, G.horizontal (horizontalHodgePair j).1] (γ 0)
  have hd (j : Fin 3) : deriv (fun s => A (γ s) j k) 0 = mvfderiv I (fun y => A y j k) (γ 0) V := by
    simpa only [Function.comp_def, hvel] using scalar_deriv_along_curve
      ((hentry j k).mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [eq_hess w (horizontal_top_value_contMDiffAt g G.horizontal hdom), eq_hess _ (hentry k k)]
  have he := (horizontal_top_eigenvalue_second_derivative g f γ 0 hγ b G μ k hdiag hgap hdom).1
  change iteratedDeriv 2 (w ∘ γ) 0 = iteratedDeriv 2 ((fun y => A y k k) ∘ γ) 0 +
    2 * ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A (γ s) j k) 0) ^ 2 / (μ k - μ j) at he
  simpa only [hd] using he

/-- The drift direction can be prescribed independently of the four trace
directions. The local geodesic supplies an actual curve with that velocity. -/
theorem horizontal_top_value_mvfderiv
    (g : SmoothRiemannianMetric I M) (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (x : M) (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain)
    (V : TangentSpace I x) :
    let A := horizontalHodgeSectionalMatrix g Y
    mvfderiv I (fun y => Matrix.trace (A y * topLineProjection (A y))) x V =
      mvfderiv I (fun y => A y k k) x V := by
  intro A
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, ε, hε, hx, hvel, hgeo, _⟩ :=
    exists_geodesic_segment_with_initial_velocity g x V (U := univ) univ_mem
  subst x
  have hγ := contMDiffAt_of_isGeodesicAt (hgeo 0 ⟨by linarith, hε.le⟩)
  have hA : ContDiffAt ℝ ∞ (A ∘ γ) 0 :=
    horizontalHodgeSectionalMatrix_curve_contDiffAt g Y γ hγ
  have hentry : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y k k) (γ 0) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair k).1, Y (horizontalHodgePair k).2,
        Y (horizontalHodgePair k).2, Y (horizontalHodgePair k).1] (γ 0)
  have hd (u : M → ℝ) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ 0)) :
      deriv (u ∘ γ) 0 = mvfderiv I u (γ 0) V := by
    simpa only [hvel] using scalar_deriv_along_curve
      (hu.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  exact (hd _ (horizontal_top_value_contMDiffAt g Y hdom)).symm.trans
    ((simpleTopValue_deriv_eq_diagonal hA μ k hdiag hgap hdom).trans (hd _ hentry))

end RicciFlow.VolumeDichotomy
