/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ProductCoordinateGradient
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # Canonical coordinate compatibility of genuine local product charts -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space M] in
/-- An actual product metric whose vertical vector is the canonical coordinate
normal has the canonical coordinate as its line coordinate, up to a locally
constant additive term. Thus the equality holds as a germ at each center. -/
theorem coordinate_sub_line_isLocallyConstant
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (O : TopologicalSpace.Opens ℝ) (φ : N × O → M)
    (hφ : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ φ)
    (c : C^∞⟮I, M; ℝ⟯)
    (hmetric : localPullMetric g φ hφ =
      h.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (hvertical : ∀ n z, mfderiv (J.prod 𝓘(ℝ, ℝ)) I φ (n, z) (0, 1) =
      gradientFun g c (φ (n, z))) :
    IsLocallyConstant (fun p : N × O => c (φ p) - (p.2 : ℝ)) := by
  let A := J.prod 𝓘(ℝ, ℝ)
  have hc : ContMDiff A 𝓘(ℝ, ℝ) ∞ (fun p : N × O => c (φ p)) :=
    c.contMDiff.comp hφ.contMDiff
  have hz : ContMDiff A 𝓘(ℝ, ℝ) ∞ (fun p : N × O => (p.2 : ℝ)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  apply isLocallyConstant_of_mfderiv_eq_zero ((hc.sub hz).mdifferentiable (by simp))
  intro p
  change mfderiv A 𝓘(ℝ, ℝ)
    ((fun q : N × O => c (φ q)) - fun q => (q.2 : ℝ)) p = 0
  rw [mfderiv_sub (hc.mdifferentiable (by simp) p) (hz.mdifferentiable (by simp) p)]
  apply sub_eq_zero.mpr
  ext v
  have hd := mfderiv_comp_apply p (c.contMDiff.mdifferentiableAt (by simp))
    (hφ.contMDiff.mdifferentiableAt (by simp)) v
  have he := congrArg (fun k : SmoothRiemannianMetric A (N × O) =>
    k.inner p (0, 1) v) hmetric
  have hi : g.inner (φ p) (gradientFun g c (φ p)) (mfderiv A I φ p v) = v.2 := by
    rw [← hvertical p.1 p.2]
    calc
      _ = (localPullMetric g φ hφ).inner p (0, 1) v :=
        (localPullMetric_inner g φ hφ p (0, 1) v).symm
      _ = (h.prod ((euclideanMetric (E := ℝ)).restrictOpen O)).inner p (0, 1) v := he
      _ = h.inner p.1 0 v.1 +
          ((euclideanMetric (E := ℝ)).restrictOpen O).inner p.2 (show ℝ from 1) v.2 :=
        SmoothRiemannianMetric.prod_inner h _ p (0, 1) v
      _ = v.2 := by
        rw [map_zero]
        change 0 + (euclideanMetric (E := ℝ)).inner p.2.val 1 v.2 = v.2
        rw [zero_add]
        exact (euclideanMetric_inner (E := ℝ) p.2.val 1 (show ℝ from v.2)).trans (by
          change v.2 * 1 = v.2
          ring)
  have hcderiv : mfderiv A 𝓘(ℝ, ℝ) (fun q : N × O => c (φ q)) p v = v.2 :=
    hd.trans ((inner_gradientFun g c (φ p) (mfderiv A I φ p v)).symm.trans hi)
  have hzderiv : mfderiv A 𝓘(ℝ, ℝ) (fun q : N × O => (q.2 : ℝ)) p v = v.2 := by
    have hh := mfderiv_comp_apply p
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := O) (n := ∞)).mdifferentiableAt (by simp))
      mdifferentiableAt_snd v
    rw [mfderiv_snd,mfderiv_subtype_val] at hh
    exact hh
  exact hcderiv.trans hzderiv.symm

omit [T2Space M] in
/-- At a center, the canonical coordinate agrees with the product coordinate
plus its center value on a genuine neighborhood. -/
theorem coordinate_eq_line_eventually
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (O : TopologicalSpace.Opens ℝ) (φ : N × O → M)
    (hφ : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ φ) (c : C^∞⟮I, M; ℝ⟯)
    (hmetric : localPullMetric g φ hφ =
      h.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (hvertical : ∀ n z, mfderiv (J.prod 𝓘(ℝ, ℝ)) I φ (n, z) (0, 1) =
      gradientFun g c (φ (n, z))) (p : N × O) :
    ∀ᶠ q in 𝓝 p, c (φ q) = (q.2 : ℝ) + c (φ p) - (p.2 : ℝ) := by
  have hc := coordinate_sub_line_isLocallyConstant g h O φ hφ c hmetric hvertical
  filter_upwards [hc.eventually_eq p]
    with q hq
  linarith
end RicciFlow.VolumeDichotomy
