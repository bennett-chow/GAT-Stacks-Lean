/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsPrincipal
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasEigenline
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasPrincipal
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLocality

/-! # Matching oriented representatives of the same physical eigenline -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Two smooth unit fields spanning the same local real line differ by a single
constant sign near any given point. The sign can vary between neighborhoods. -/
theorem signed_unit_line_germ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (n v : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)) (x : M)
    (hs : ∀ᶠ y in 𝓝 x, v y = n y ∨ v y = -n y)
    (hu : ∀ᶠ y in 𝓝 x, g.inner y (n y) (n y) = 1) :
    ((fun y => v y) =ᶠ[𝓝 x] fun y => n y) ∨ ((fun y => v y) =ᶠ[𝓝 x] fun y => -n y) := by
  let s := fun y => g.inner y (v y) (n y)
  have hc : ContinuousAt s x :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g v n).continuous.continuousAt
  rcases hs.self_of_nhds with he | he
  · left
    have hx : 0 < s x := by change 0 < g.inner x (v x) (n x); rw [he,hu.self_of_nhds]; norm_num
    filter_upwards [hs,hu,hc.eventually (lt_mem_nhds hx)] with y hy h1 hpos
    apply hy.resolve_right
    intro hn
    change 0 < g.inner y (v y) (n y) at hpos
    simp only [hn,map_neg,_root_.neg_apply,h1] at hpos
    linarith
  · right
    have hx : s x < 0 := by
      change g.inner x (v x) (n x) < 0
      simp only [he,map_neg,_root_.neg_apply,hu.self_of_nhds]
      norm_num
    filter_upwards [hs,hu,hc.eventually (gt_mem_nhds hx)] with y hy h1 hneg
    exact hy.resolve_left fun hn => by
      change g.inner y (v y) (n y) < 0 at hneg
      rw [hn,h1] at hneg
      linarith

/-- For any principal synchronous frame, its centered top coefficient field
and a given physical atlas field have the same oriented or oppositely oriented
germ. Hence the physical first derivatives may be used in the same energy. -/
theorem signed_principal_field_germ_eq_or_neg
    (hdim : Module.finrank ℝ E = 4) (x : M) (hp : 0 < normGradSqFun g f x)
    (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
    (hprincipal : BianchiActualPrincipalGerm g f x ν n)
    {b : Fin 3 → TangentSpace 𝓘(ℝ, E) x} (G : PotentialSynchronousFrameAt g f x b)
    (u : Fin 3 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hw : (w : M → ℝ) =ᶠ[𝓝 x] fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0)
    (hue : ∀ᶠ y in 𝓝 x,
      let v := topCoefficientsField G.horizontal u y
      let H := horizontalHodgeSectionalMatrix g G.horizontal y
      g.inner y v v = 1 ∧ g.inner y v (G.normal y) = 0 ∧
        H *ᵥ (fun j => u j y) = Matrix.trace (H * topLineProjection H) • (fun j => u j y)) :
    ((fun y => topCoefficientsField G.horizontal u y) =ᶠ[𝓝 x] fun y => n y) ∨
      ((fun y => topCoefficientsField G.horizontal u y) =ᶠ[𝓝 x] fun y => -n y) := by
  let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
  change (∀ᶠ y in 𝓝 x, _) at hprincipal
  obtain ⟨_,_,_,_,_,_,_,hg⟩ := hprincipal.self_of_nhds
  have hspec := synchronous_signed_spectral_germs g f hdim G hp hg
  have heig := signedPlaneTensor_top_field_eigen_germ g f hdim x b G u w (by
    filter_upwards [hue,hw,hspec] with y hy hyw hys
    rw [hyw,← hys.1]
    exact hy.2.2)
  apply signed_unit_line_germ
  · filter_upwards [hprincipal,hue,G.normal_germ,heig,hw] with y hy hyu hyG hyE hyw
    obtain ⟨hyν,e,heo,he0,he1,hed,hel,heg⟩ := hy
    have heG : e 0 = G.normal y := he0.trans (hyν.trans hyG.symm)
    have hc := exterior_signedPlaneTensor_principal_components g G.normal y e (μ y) heo heG hed
    have hh : g.inner y (topCoefficientsField G.horizontal u y) (e 0) = 0 := by
      rw [heG]
      exact hyu.2.1
    have hwy : μ y 2 < w y := by rw [hyw]; exact heg
    obtain ⟨_,hs⟩ := exterior_unit_above_lower_tensor_eigenvector_sign g y e (μ y) heo
      (signedPlaneTensor g G.normal y) hc _ hh hyu.1 hel (w y) hwy hyE
    simpa only [he1] using hs
  · filter_upwards [hprincipal] with y hy
    obtain ⟨_,e,ho,_,he,_,_,_⟩ := hy
    simpa only [← he,ite_true] using ho 1 1

end RicciFlow.VolumeDichotomy
