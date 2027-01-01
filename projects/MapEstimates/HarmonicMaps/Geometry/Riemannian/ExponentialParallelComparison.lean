/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.JacobiEndpointBounds
import DifferentialGeometry.Geometry.Exponential.Variation.Radial

/-! # The actual exponential differential and radial parallel transport

The canonical radial Jacobi variation supplies both initial and endpoint data.
Its natural open domain retains the entire prescribed unit segment.
-/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open AlongCurve CovariantDerivativeAlong Variation VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual exponential differential differs from radial parallel transport
by a curvature error on the whole original exponential-domain segment. -/
theorem mfderiv_expMap_sub_parallel_le
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (P : ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p x t))
    (hPdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) (radialCurve (I := I) g p x) P t) t)
    (hPpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g (radialCurve (I := I) g p x) P t = 0)
    (hP0 : (P 0 : E) = w) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ Z : TangentSpace I (radialCurve (I := I) g p x t),
        |g.inner (radialCurve (I := I) g p x t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
              (radialCurve (I := I) g p x t)) Z
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) Z| ≤
          κ * g.inner (radialCurve (I := I) g p x t) Z Z) :
    let D := mfderiv 𝓘(ℝ, E) I
      (fun u : E => expMap (I := I) g p (show TangentSpace I p from u)) x w
    let Q : TangentSpace I (expMap (I := I) g p (show TangentSpace I p from x)) :=
      show E from P 1
    Real.sqrt (g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (D - Q) (D - Q)) ≤
      (κ / (3 - κ)) * Real.sqrt (g.inner p
        (show TangentSpace I p from w) (show TangentSpace I p from w)) := by
  let γ := radialCurve (I := I) g p x
  let J : ∀ t, TangentSpace I (γ t) := radialJacobiField (I := I) g p x w
  let U : Set ℝ := {t | (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p}
  have hU : IsOpen U :=
    (isOpen_expDomain (I := I) g p).preimage
      (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => x)))
  have hdom t (ht : t ∈ Icc (0 : ℝ) 1) := smul_mem_expDomain hx ht
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U := by
    intro t ht
    exact ((contMDiffAt_expMap (I := I) g p ht).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).contMDiffWithinAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have h := jacobi_sub_parallel_initial_derivative_at_one_le g γ J hU
    (fun t ht => hdom t ht) hγ
    (fun t ht => differentiableAt_chartRep_radialJacobiField
      (I := I) g p x w (hdom t ht))
    (fun t ht => differentiableAt_chartRep_covDerivAlong_radialJacobiField
      (I := I) g p x w (hdom t ht))
    (fun t ht => isJacobiAt_radialJacobiField (I := I) g p x w (hdom t ht))
    (radialJacobiField_zero (I := I) g p x w) P hPdiff hPpar
    (hP0.trans (covDerivAlong_radialJacobiField_zero (I := I) g p x w).symm)
    hκ0 hκ hcurv
  let G : M → E → E → ℝ := fun q u v =>
    g.inner q (show TangentSpace I q from u) (show TangentSpace I q from v)
  have h0 : γ 0 = p := by
    simpa only [γ, radialCurve, zero_smul] using! expMap_zero (I := I) g p
  have h1 : γ 1 = expMap (I := I) g p (show TangentSpace I p from x) := by
    simp only [γ, radialCurve, one_smul]
  have hJ1 : (J 1 : E) = mfderiv 𝓘(ℝ, E) I
      (fun u : E => expMap (I := I) g p (show TangentSpace I p from u)) x w :=
    radialJacobiField_one (I := I) g p x w hx
  have hDJ0 : (covDerivAlong (I := I) g γ J 0 : E) = w :=
    covDerivAlong_radialJacobiField_zero (I := I) g p x w
  change Real.sqrt (G (γ 1) (J 1 - P 1) (J 1 - P 1)) ≤
    (κ / (3 - κ)) * Real.sqrt (G (γ 0)
      (covDerivAlong (I := I) g γ J 0) (covDerivAlong (I := I) g γ J 0)) at h
  rw [h0, h1, hJ1, hDJ0] at h
  exact h


end DifferentialGeometry.Geometry.Riemannian.Exponential
end
