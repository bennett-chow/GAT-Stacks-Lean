/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ExponentialDistance
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback

/-! # Local smoothness, speed and distance bounds along an actual radial curve -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The natural exponential domain is an open smooth neighborhood of the radial
segment, and metric speed is the initial metric length. -/
theorem radialCurve_local_data
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x)
    (hv : v ∈ expDomain g x) :
    let γ := radialCurve (I := I) g x (v : E)
    let T := {t : ℝ | (show TangentSpace I x from t • (v : E)) ∈ expDomain g x}
    IsOpen T ∧ Icc (0 : ℝ) 1 ⊆ T ∧ ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ T ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t)) = Real.sqrt (g.inner x v v) := by
  refine ⟨(isOpen_expDomain g x).preimage
    (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => (v : E)))),
    fun t ht => smul_mem_expDomain hv ht, ?_, ?_⟩
  · intro t ht
    exact ((contMDiffAt_expMap (I := I) g x ht).comp t
      (contMDiff_id.smul contMDiff_const).contMDiffAt).contMDiffWithinAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  · intro t ht
    exact congrArg Real.sqrt
      (inner_curveVelocity_expMap_smul g x (v : E) (smul_mem_expDomain hv ht))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Finite original distance to the initial point gives a finite distance and
an additive length bound at every point of the radial segment. -/
theorem riemannianEDist_radialCurve_toReal_le
    (g : SmoothRiemannianMetric I M) (x z : M) (v : TangentSpace I x)
    (hv : v ∈ expDomain g x) (hzx : riemannianEDistOf g z x ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let γ := radialCurve (I := I) g x (v : E)
    riemannianEDistOf g z (γ t) ≠ ⊤ ∧
      (riemannianEDistOf g z (γ t)).toReal ≤
        (riemannianEDistOf g z x).toReal + t * Real.sqrt (g.inner x v v) := by
  let γ := radialCurve (I := I) g x (v : E)
  have h := riemannianEDistOf_expMap_le g x (smul_mem_expDomain hv ht)
  rw [sqrt_inner_smul, abs_of_nonneg ht.1] at h
  have hxfin : riemannianEDistOf g x (γ t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hzfin : riemannianEDistOf g z (γ t) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hzx, hxfin⟩)
      (riemannianEDistOf_triangle g z x (γ t))
  have hxbound : (riemannianEDistOf g x (γ t)).toReal ≤
      t * Real.sqrt (g.inner x v v) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg ht.1 (Real.sqrt_nonneg _)))
  refine ⟨hzfin, ?_⟩
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hzx, hxfin⟩)
    (riemannianEDistOf_triangle g z x (γ t))
  rw [ENNReal.toReal_add hzx hxfin] at htri
  exact htri.trans (add_le_add_right hxbound _)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
