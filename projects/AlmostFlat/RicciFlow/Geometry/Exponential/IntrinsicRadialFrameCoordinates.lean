/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicPullbackExtension
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.VectorBundle

/-! # Radial normalization of actual exponential coframe coordinates

Radial lines are actual geodesics for the intrinsic pullback metric.
Uniqueness of parallel sections identifies their velocity with the normalized
radial frame. No coordinate normalization is imposed away from the origin.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual normalized radial coframe takes the radial coordinate vector
to itself throughout the pullback region. -/
theorem intrinsicRadialFrame_symm_apply_radial
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {R : ℝ}
    (hmetric : ∀ y ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner y v w = intrinsicFrameMetric g hEnorm p y v w)
    (e : ∀ y : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    {x : E} (hx : x ∈ Metric.ball (0 : E) R) :
    (e x).symm ((NormedSpace.fromTangentSpace x).symm x) = x := by
  let γ : ℝ → E := fun t => t • x
  have hγ : ContDiff ℝ ∞ γ := by dsimp only [γ]; fun_prop
  have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Metric.ball (0 : E) R := by
    simp only [γ, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hgeo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Geodesic.HasGeodesicEquationAt G γ t := by
    have hmet (y : E) (hy : y ∈ Metric.ball (0 : E) R) (v w : E) :
        G.inner y v w = g.inner (framedExpMap g p y)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) y v)
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) y w) := by
      have hh := (hmetric y hy v w).trans (intrinsicFrameMetric_apply g hEnorm p y v w)
      rw [intrinsicFramedExp_eq_framedExpMap] at hh
      exact hh
    exact hasGeodesicEquationAt_smul_of_framedExpMap_pullback g p
      ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ G hmet x t (hstay t ht) (by
        rw [expDomain_eq_univ_of_completeSpace g hEnorm p]
        exact mem_univ _)
  let W : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t) :=
    fun t => (NormedSpace.fromTangentSpace (γ t)).symm x
  have hW : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun t => (⟨γ t, W t⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    have hc : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun y => (⟨y, (NormedSpace.fromTangentSpace y).symm x⟩ :
          TangentBundle 𝓘(ℝ, E) E)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact hc.comp hγ.contMDiff
  have hvel (t : ℝ) : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ univ t
      ((NormedSpace.fromTangentSpace t).symm 1) = W t := by
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    change fderiv ℝ γ t 1 = x
    rw [fderiv_apply_one_eq_deriv]
    have hd : HasDerivAt γ x t := by simpa [γ] using (hasDerivAt_id t).smul_const x
    exact hd.deriv
  have hWp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (LeviCivita G).derivAlongWithin γ W (Icc (0 : ℝ) 1) t = 0 := by
    apply (LeviCivita G).derivAlongWithin_eq_zero_mono
      (hW.mdifferentiable (by simp) t).mdifferentiableWithinAt (subset_univ _)
    have hh := derivAlongWithin_velocity_eq_zero_of_hasGeodesicEquationAt G γ
      Filter.univ_mem ((hγ.contMDiff.of_le (by simp)).contMDiffAt)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E))) (hgeo t ht)
    simpa only [hvel] using hh
  have hZ := (he x).comp hγ.contMDiff
  have hZp (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (LeviCivita G).derivAlongWithin γ (fun s => e (γ s) x) (Icc (0 : ℝ) 1) t = 0 := by
    apply (LeviCivita G).derivAlongWithin_eq_zero_mono
      (hZ.mdifferentiable (by simp) t).mdifferentiableWithinAt (subset_univ _)
    exact hrad x x t
  have hinit : e (γ 0) x = W 0 := by
    change (e ((0 : ℝ) • x) : E ≃L[ℝ] E) x = x
    rw [zero_smul]
    exact he0 x
  have hh := (LeviCivita G).parallel_section_eq_on_interval (LeviCivita_isContMDiff G)
    ordConnected_Icc (left_mem_Icc.mpr zero_le_one)
    ((hγ.contMDiff.of_le (by simp)).contMDiffOn)
    (hZ.mdifferentiable (by simp)).mdifferentiableOn
    (hW.mdifferentiable (by simp)).mdifferentiableOn hZp hWp hinit
    1 (right_mem_Icc.mpr zero_le_one)
  have heq : e x x = (NormedSpace.fromTangentSpace x).symm x := by
    change (e ((1 : ℝ) • x) : E ≃L[ℝ] E) x = x at hh
    rwa [one_smul] at hh
  exact (e x).symm_apply_eq.mpr heq.symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
