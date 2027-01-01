/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ExponentialParallelComparison
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import HarmonicMaps.Geometry.Riemannian.SectionalJacobiBounds


/-! # Exponential directions in the actual initial metric norm

Sectional curvature and the initial speed bound supply the Jacobi coefficient.
This form accepts an already constructed radial parallel field directly.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual sectional bound supplies the two-fifths comparison directly
in the metric tangent norm, for an already prescribed parallel field. -/
theorem mfderiv_expMap_sub_parallel_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (v w : TangentSpace I p) (hv : v ∈ expDomain g p)
    (hvR : Real.sqrt (g.inner p v v) < R)
    (P : ∀ t : ℝ, TangentSpace I (radialCurve (I := I) g p (v : E) t))
    (hPdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) (radialCurve (I := I) g p (v : E)) P t) t)
    (hPpar : ∀ t ∈ Icc (0 : ℝ) 1,
      covDerivAlong (I := I) g (radialCurve (I := I) g p (v : E)) P t = 0)
    (hP0 : (P 0 : E) = w) :
    let D := mfderiv 𝓘(ℝ, E) I
      (fun z : E => expMap g p (show TangentSpace I p from z)) (v : E) (w : E)
    let Q : TangentSpace I (expMap g p v) := show E from P 1
    Real.sqrt (g.inner (expMap g p v) (D - Q) (D - Q)) ≤
      (2 / 5 : ℝ) * K ^ 2 * g.inner p v v * Real.sqrt (g.inner p w w) := by
  let κ := K ^ 2 * g.inner p v v
  have hκ0 : 0 ≤ κ := mul_nonneg (sq_nonneg K) (metric_inner_self_nonneg g p v)
  have hR : 0 < R := (Real.sqrt_nonneg _).trans_lt hvR
  have hlen : g.inner p v v ≤ R ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg (g.inner p v v)) hR.le).mpr hvR.le
    rwa [Real.sq_sqrt (metric_inner_self_nonneg g p v)] at h
  have hκ : κ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hlen (sq_nonneg K)).trans hsmall
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (Z : TangentSpace I (radialCurve (I := I) g p (v : E) t)) :
      |g.inner (radialCurve (I := I) g p (v : E) t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
            (radialCurve (I := I) g p (v : E) t)) Z
          (curveVelocity (I := I) (radialCurve (I := I) g p (v : E)) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p (v : E)) t)) Z| ≤
        κ * g.inner (radialCurve (I := I) g p (v : E) t) Z Z := by
    have htdom := smul_mem_expDomain hv ht
    have hd := riemannianEDistOf_expMap_le g p htdom
    rw [sqrt_inner_smul, abs_of_nonneg ht.1] at hd
    have hb : radialCurve g p (v : E) t ∈ riemannianBallOf g p R := by
      apply hd.trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans_lt hvR
    have ha := abs_riemannOp_inner_le_metric_product g _ (sq_nonneg K) (hsec _ hb) Z
      (curveVelocity (I := I) (radialCurve (I := I) g p (v : E)) t)
    have hs : g.inner (radialCurve (I := I) g p (v : E) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p (v : E)) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p (v : E)) t) = g.inner p v v :=
      inner_curveVelocity_expMap_smul g p (v : E) htdom
    rw [hs] at ha
    convert ha using 1
    ring
  have hb := mfderiv_expMap_sub_parallel_le g p (v : E) (w : E)
    hv P hPdiff hPpar hP0 hκ0 hκ hc
  have hcoef : κ / (3 - κ) ≤ (2 / 5 : ℝ) * κ := by
    apply (div_le_iff₀ (by linarith : 0 < 3 - κ)).2
    nlinarith [mul_nonneg hκ0 (sub_nonneg.mpr hκ)]
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)).trans_eq (by
    dsimp only [κ]
    ring))

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
