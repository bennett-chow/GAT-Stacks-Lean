/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelTransport.RadialTrivialization
import DifferentialGeometry.Geometry.Connection.OrthonormalFrame

/-! # Actual smooth radial coframes

A prescribed orthonormal coframe at the origin extends by parallel transport.
The resulting actual coframe connection form vanishes on the radial vector.
This is the geometric producer for the radial-gauge condition, independent of
any curvature bound. The pinned coframe connection form has the negative of
the usual frame-coefficient sign; its radial vanishing is unaffected.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- Parallel extension of the initial coframe gives an actual smooth global
coframe in radial gauge for the given metric connection. -/
theorem IsMetricCompatible.exists_smooth_radial_coframe
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hmetric : cov.IsMetricCompatible)
    (hcov : ContMDiffCovariantDerivative cov ∞) (q0 : V (0 : E) ≃ₗᵢ[ℝ] F) :
    ∃ q : ∀ x : E, V x ≃ₗᵢ[ℝ] F,
      q 0 = q0 ∧
      (∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V))) ∧
      (∀ x w t, cov.derivAlongWithin (fun s : ℝ => s • x)
        (fun s => (q (s • x)).symm w) univ t = 0) ∧
      ∀ x, cov.coframeConnectionForm (IP := 𝓘(ℝ, E)) q x
        ((NormedSpace.fromTangentSpace x).symm x) = 0 := by
  obtain ⟨Q, hQ0, hQ, hQp⟩ := hmetric.exists_smooth_radial_trivialization hcov
  let q (x : E) : V x ≃ₗᵢ[ℝ] F := (Q x).symm.trans q0
  have hq (w : F) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, (q x).symm w⟩ : TotalSpace F V)) :=
    hQ.comp (contMDiff_id.prodMk (contMDiff_const (c := q0.symm w)))
  have hp (x : E) (w : F) (t : ℝ) : cov.derivAlongWithin (fun s : ℝ => s • x)
      (fun s => (q (s • x)).symm w) univ t = 0 := hQp x (q0.symm w) t
  refine ⟨q, ?_, hq, hp, ?_⟩
  · have h0 : Q 0 = LinearIsometryEquiv.refl ℝ (V (0 : E)) :=
      LinearIsometryEquiv.ext hQ0
    change (Q 0).symm.trans q0 = q0
    rw [h0]
    ext v
    rfl
  · intro x
    ext w
    have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => t • x) :=
      (contDiff_id.smul contDiff_const).contMDiff
    have hcurve (u : F) := (hq u).comp hl
    have hc := cov.coframeConnectionForm_curve_apply (fun t : ℝ => q (t • x))
      (t := 1) (fun u => (hcurve u 1).of_le (by simp)) w
    rw [hp, map_zero, neg_zero] at hc
    have he := cov.coframeConnectionForm_comp_apply (IP := 𝓘(ℝ, E))
      (IQ := 𝓘(ℝ, ℝ)) (f := fun t : ℝ => t • x) (x := (1 : ℝ)) q
      (fun u => (hq u ((1 : ℝ) • x)).of_le (by simp))
      ((hl 1).of_le (by simp)) ((NormedSpace.fromTangentSpace (1 : ℝ)).symm 1) w
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => t • x) 1
        ((NormedSpace.fromTangentSpace (1 : ℝ)).symm 1) =
        ((NormedSpace.fromTangentSpace ((1 : ℝ) • x)).symm x) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun t : ℝ => t • x) 1 1 = x
      have h := ((hasDerivAt_id (1 : ℝ)).smul_const x).hasFDerivAt.fderiv
      simp only [id_eq] at h
      rw [h]
      simp
    rw [hd] at he
    have hz := he.symm.trans hc
    exact (congrArg (fun y : E => cov.coframeConnectionForm (IP := 𝓘(ℝ, E)) q y
      ((NormedSpace.fromTangentSpace y).symm x) w) (one_smul ℝ x)).symm.trans hz

end CovariantDerivative
