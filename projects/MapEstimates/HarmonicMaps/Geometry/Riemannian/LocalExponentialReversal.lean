/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.Radial
import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
import DifferentialGeometry.Bundle.VelocityLift
import DifferentialGeometry.Geometry.Geodesic.Reparametrization.Affine

/-! # Reversing an actual local exponential segment

The original exponential domain supplies the whole segment and its velocity.
Reversal uses only local geodesic uniqueness, including in dimension zero.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open Geodesic VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The negative actual terminal velocity lies in the reverse exponential
 domain and returns to the initial point. No completeness or connectedness. -/
theorem expMap_neg_radial_terminal_velocity
    (g : SmoothRiemannianMetric I M) (p : M) {v : TangentSpace I p}
    (hv : v ∈ expDomain g p) :
    let z := velocityLift (I := I) (radialCurve (I := I) g p (v : E)) 1;
    -z.snd ∈ expDomain g z.proj ∧ expMap g z.proj (-z.snd) = p := by
  obtain ⟨γ, J, hJ, hconn, hspan, hγ, hrad⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap (g := g) (p := p) (v := v) (r := 1)
      (by simpa only [one_smul] using hv)
  have h0 : (0 : ℝ) ∈ J := hspan left_mem_uIcc
  have h1 : (1 : ℝ) ∈ J := hspan right_mem_uIcc
  obtain ⟨F, hproj, hF0, hF⟩ := hγ
  let ρ : ℝ → ℝ := fun t => (-1 : ℝ) * t + 1
  have hρ : Continuous ρ := by dsimp only [ρ]; fun_prop
  have hinv (t : ℝ) : ρ (ρ t) = t := by dsimp only [ρ]; ring
  let J' := ρ ⁻¹' J
  have hJ' : IsOpen J' := hJ.preimage hρ
  have heqJ : J' = ρ '' J := by
    ext t
    constructor
    · intro ht
      exact ⟨ρ t, ht, hinv t⟩
    · rintro ⟨s, hs, rfl⟩
      change ρ (ρ s) ∈ J
      rwa [hinv]
  have hconn' : IsPreconnected J' := by
    rw [heqJ]
    exact hconn.image ρ hρ.continuousOn
  have h0' : (0 : ℝ) ∈ J' := by simpa only [J', mem_preimage, ρ, mul_zero, zero_add]
    using h1
  have h1' : (1 : ℝ) ∈ J' := by
    simpa only [J', mem_preimage, ρ, mul_one, neg_add_cancel] using h0
  have hrev : IsGeodesicOnWithInitial g (γ ∘ ρ) J' (F 1).proj (-(F 1).snd) := by
    refine ⟨fun t => (⟨(F (ρ t)).proj, (-1 : ℝ) • (F (ρ t)).snd⟩ :
      TangentBundle I M), fun t => hproj (ρ t), ?_, ?_⟩
    · change (⟨(F (ρ 0)).proj, (-1 : ℝ) • (F (ρ 0)).snd⟩ :
        TangentBundle I M) = _
      rw [show ρ (0 : ℝ) = 1 by dsimp only [ρ]; ring]
      simp only [neg_one_smul]
    · exact isMIntegralCurveOn_geodesicVectorField_comp_affine g hF (-1) 1
  have hback : -(F 1).snd ∈ expDomain g (F 1).proj ∧
      expMap g (F 1).proj (-(F 1).snd) = p := by
    refine ⟨⟨γ ∘ ρ, J', hJ', hconn', h0', h1', hrev⟩, ?_⟩
    change maximalGeodesic g (F 1).proj (-(F 1).snd) 1 = p
    rw [maximalGeodesic_eqOn g hJ' hconn' h0' hrev h1']
    have hγ0 : γ 0 = p := (hproj 0).symm.trans (congrArg TotalSpace.proj hF0)
    simpa only [Function.comp_apply, ρ, mul_one, neg_add_cancel] using hγ0
  have hsrc : (F 1).proj ∈ (chartAt H (γ 1)).source := by
    rw [hproj 1]
    exact mem_chart_source H (γ 1)
  have hchart := (isMIntegralCurveAt_geodesicVectorFieldChart_iff g (γ 1) hsrc).mpr
    (hF.isMIntegralCurveAt (hJ.mem_nhds h1))
  have hvel := IsMIntegralCurveAt.mfderiv_proj_one hchart hsrc
  have hcurve : (fun t => (F t).proj) = γ := funext hproj
  rw [hcurve] at hvel
  have hgerm : γ =ᶠ[𝓝 (1 : ℝ)] radialCurve (I := I) g p (v : E) :=
    eventuallyEq_of_mem (hJ.mem_nhds h1) (fun t ht => hrad ht)
  have hlift : velocityLift (I := I) (radialCurve (I := I) g p (v : E)) 1 = F 1 := by
    apply TotalSpace.ext ((hproj 1).trans hgerm.self_of_nhds).symm
    apply heq_of_eq
    change (mfderiv 𝓘(ℝ, ℝ) I (radialCurve (I := I) g p (v : E)) 1 1 : E) = _
    have hd : (mfderiv 𝓘(ℝ, ℝ) I γ 1 1 : E) =
        mfderiv 𝓘(ℝ, ℝ) I (radialCurve (I := I) g p (v : E)) 1 1 :=
      DFunLike.congr_fun hgerm.mfderiv_eq (1 : ℝ)
    exact hd.symm.trans hvel
  dsimp only
  rw [hlift]
  exact hback

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
