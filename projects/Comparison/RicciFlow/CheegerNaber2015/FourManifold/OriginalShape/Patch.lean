/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.Reparameterize
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.SphereShape
import RicciFlow.CheegerNaber2015.FourManifold.RadialDistance.Local

/-! Transporting the sphere shape bound to the original smooth sublevel boundary. -/
noncomputable section
open Set Manifold TopologicalSpace Metric
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- On a true radial chart, the Cartesian estimate for the Gaussian potential is a bound
for the original defining function's second fundamental form on all unit tangent vectors. -/
theorem levelSecondForm_bound_of_radial_chart (G : SmoothRiemannianMetric (𝓡 4) V₄)
    (g : SmoothRiemannianMetric (𝓡 4) M) (U : Opens V₄) (φ : U → M)
    (hφ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) (hG : G.restrictOpen U = localPullMetric g φ hφ)
    (u : M → ℝ) (hu : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u) (hmark : ∀ y : U, u (φ y) = ‖y.val‖)
    (z : U) (hz : 0 < ‖z.val‖) (hr : 0 < normGradSqFun g u (φ z)) {C : ℝ}
    (hII : ∀ a b : V₄, G.inner z.val a a = 1 → G.inner z.val b b = 1 → inner ℝ z.val b = 0 →
      |levelSecondForm G gaussianPotential z.val a b| ≤ C)
    (v w : TangentSpace (𝓡 4) (φ z)) (hv : g.inner (φ z) v v = 1) (hw : g.inner (φ z) w w = 1)
    (ht : mfderiv (𝓡 4) 𝓘(ℝ) u (φ z) w = 0) : |levelSecondForm g u (φ z) v w| ≤ C := by
  let ψ (t : ℝ) := t^2/4
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_id.pow 2).div_const 4
  let f : C^∞⟮𝓡 4, M; ℝ⟯ := ⟨ψ ∘ u,hψ.contMDiff.comp hu⟩
  have heq (y : U) : gaussianPotential y.val = f (φ y) := by
    change ‖y.val‖^2/4 = (u (φ y))^2/4
    rw [hmark]
  have hpos : 0 < deriv ψ (u (φ z)) := by
    have hd : HasDerivAt ψ (2 * (u (φ z)) / 4) (u (φ z)) := by
      simpa [ψ] using (((hasDerivAt_id (u (φ z))).pow 2).div_const 4)
    rw [hd.deriv,hmark]
    positivity
  have hreg : 0 < normGradSqFun g f (φ z) := by
    change 0 < normGradSqFun g (ψ ∘ u) _
    rw [normGradSqFun_scalar_comp g (hψ.differentiable (by simp) _)
      (hu.mdifferentiable (by simp) _)]
    positivity
  let L := mfderiv (𝓡 4) (𝓡 4) φ z
  have hsurj := ((hφ z).isInvertible_mfderiv (by simp)).surjective
  obtain ⟨a,ha⟩ := hsurj v
  obtain ⟨b,hb⟩ := hsurj w
  have hpairs (a b : V₄) : G.inner z.val a b = g.inner (φ z) (L a) (L b) := by
    have hp := congrArg (fun m : SmoothRiemannianMetric (𝓡 4) U => m.inner z a b) hG
    erw [localPullMetric_inner] at hp
    exact hp
  have hfzero : mfderiv (𝓡 4) 𝓘(ℝ) f (φ z) (L b) = 0 := by
    change mfderiv (𝓡 4) 𝓘(ℝ) (ψ ∘ u) (φ z) (L b) = 0
    rw [show L b = w from hb,mfderiv_comp_apply _ (hψ.differentiable (by simp) _).mdifferentiableAt
      (hu.mdifferentiable (by simp) _),ht,map_zero]
  have hg := levelSecondForm_eq_on_metric_patch G g U φ hφ hG gaussianPotential f heq
    z a b hreg hfzero
  have hefun : (gaussianPotential ∘ (Subtype.val : U → V₄)) = f ∘ φ := funext heq
  have hdf := mfderiv_comp_apply z (gaussianPotential.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).mdifferentiableAt (by simp))
    (b : TangentSpace (𝓡 4) z)
  rw [hefun,mfderiv_comp_apply z (f.contMDiff.mdifferentiableAt (by simp))
    (hφ.contMDiff.mdifferentiableAt (by simp)),mfderiv_subtype_val] at hdf
  have hbperp : inner ℝ z.val b = 0 := by
    have hzero : mfderiv (𝓡 4) 𝓘(ℝ) gaussianPotential z.val b = 0 := hdf.symm.trans hfzero
    rw [← inner_gradFun (euclideanMetric (E := V₄)) gaussianPotential z.val b] at hzero
    change @inner ℝ V₄ _ (gradFun (euclideanMetric (E := V₄)) gaussianPotential z.val : V₄)
      (b : V₄) = 0 at hzero
    erw [gaussianPotential_gradFun z.val,real_inner_smul_left] at hzero
    linarith
  have ha' : G.inner z.val a a = 1 := (hpairs a a).trans (by rw [show L a = v from ha,hv])
  have hb' : G.inner z.val b b = 1 := (hpairs b b).trans (by rw [show L b = w from hb,hw])
  have h := hII a b ha' hb' hbperp
  change levelSecondForm G gaussianPotential z.val a b = levelSecondForm g f (φ z) (L a) (L b) at hg
  rw [hg,show L a = v from ha,show L b = w from hb] at h
  exact (levelSecondForm_scalar_comp g hu hψ (φ z) hpos hr v w ht) ▸ h

end DifferentialGeometry.FourManifold
