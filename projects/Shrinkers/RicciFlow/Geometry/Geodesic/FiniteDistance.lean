/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-!
# Complete unit geodesics realizing finite distance

Compactness produces completeness; disconnected manifolds are permitted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
lemma exists_unit_geodesic_of_finite_edist (g : SmoothRiemannianMetric I M)
    (x y : M) (hxy : x ≠ y) (hfin : riemannianEDistOf g x y ≠ ⊤) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
      γ 0 = x ∧ γ (riemannianEDistOf g x y).toReal = y ∧
      (∀ t, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1) ∧
      ∀ t, riemannianEDistOf g x (γ t) ≤ ENNReal.ofReal |t| := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun p : M => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hc : IsMetricNorm g := fun p v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g p v
  have hfinite : riemannianEDist I x y ≠ ⊤ := hfin
  let r := (riemannianEDistOf g x y).toReal
  have hr : 0 < r := ENNReal.toReal_pos (by
    intro hh
    exact hxy (riemannianEDist_eq_zero_imp_eq (I := I) x y hh)) hfin
  obtain ⟨v, hv, hnorm⟩ := minExp_of_ne_top g hc x y hfinite
  let w : TangentSpace I x := r⁻¹ • v
  have hw : g.inner x w w = 1 := by
    have hsq : g.inner x v v = r ^ 2 := by
      rw [← Real.sq_sqrt (gInner_self_nonneg g x v), hnorm]; rfl
    rw [gInner_smul_self, hsq, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  let γ := intrinsicGeodesic g hc x w
  have hzero : γ 0 = x := intrinsicGeodesic_zero g hc x w
  have hend : γ r = y := by
    have hscale : r • w = v := by simp [w, smul_smul, hr.ne']
    change intrinsicGeodesic g hc x w r = y
    rw [← intrinsicGeodesic_smul, ← expMapIntrinsic_def, hscale, hv]
  refine ⟨γ, intrinsicGeodesic_contMDiff g hc x w,
    intrinsicGeodesic_isGeodesic g hc x w, hzero, hend, ?_, ?_⟩
  · intro t
    exact (intrinsicGeodesic_speedSq_eq g hc x w t).trans hw
  · intro t
    rcases le_total 0 t with ht | ht
    · have hb := intrinsicGeodesic_riemannianEDist_le g hc x w ht
      change riemannianEDistOf g (γ 0) (γ t) ≤ _ at hb
      simpa only [hw, Real.sqrt_one, one_mul, sub_zero, hzero, abs_of_nonneg ht] using hb
    · have hb := intrinsicGeodesic_riemannianEDist_le g hc x w ht
      rw [hw, Real.sqrt_one, one_mul, zero_sub] at hb
      change riemannianEDistOf g (γ t) (γ 0) ≤ _ at hb
      simpa only [hzero, riemannianEDistOf_comm g (γ t) x, abs_of_nonpos ht] using hb

end DifferentialGeometry.Geometry.Riemannian
