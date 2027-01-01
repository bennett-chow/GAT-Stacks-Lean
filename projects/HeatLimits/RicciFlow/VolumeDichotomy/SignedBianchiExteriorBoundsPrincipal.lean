/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsLocal
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasEigenline
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasPrincipal
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLocality

/-! # Principal tensor germs do not require an orientation of the top line -/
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

/-- Actual local principal geometry, with an unoriented simple top line. -/
def BianchiActualPrincipalGerm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)) : Prop :=
  ∀ᶠ y in 𝓝 x,
      ν y = potentialUnitNormal g f y ∧
      ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) y),
        (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
        e 0 = ν y ∧ e 1 = n y ∧
        pointwiseHorizontalHodgeMatrix g y (fun i => e i.succ) =
          Matrix.diagonal (signedPrincipalSpectrum g y (potentialUnitNormal g f y)) ∧
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1 ≤
          signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 ∧
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 <
          signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0

/-- A given unoriented principal germ has the same projector germ as a
constructed synchronous coefficient patch. Pointwise signs may vary; their
line tensors agree, so no derivative of a sign is used. -/
theorem exists_bianchi_coefficient_patch_of_principal_germ
    (hdim : Module.finrank ℝ E = 4) (x : M) (hp : 0 < normGradSqFun g f x)
    (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
    (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hw : (w : M → ℝ) =ᶠ[𝓝 x] fun y =>
      signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0)
    (hprincipal : BianchiActualPrincipalGerm g f x ν n)
    (hdom : ∀ (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
      (G : PotentialSynchronousFrameAt g f x (fun i => e i.succ)),
      pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) =
        Matrix.diagonal (signedPrincipalSpectrum g x (potentialUnitNormal g f x)) →
      horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain) :
    ∃ n' : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
      Nonempty (BianchiExteriorPrincipalPatch (g := g) (f := f) x ν n' w) ∧
      (∀ᶠ y in 𝓝 x,
        bianchiLowerPlaneTensor g ν n y = bianchiLowerPlaneTensor g ν n' y) := by
  classical
  let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
  change (∀ᶠ y in 𝓝 x, _) at hprincipal
  obtain ⟨hν,c,ho,h0,h1,hd,hl,hg⟩ := hprincipal.self_of_nhds
  have hcν : c 0 = potentialUnitNormal g f x := h0.trans hν
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun i => c i.succ)
    (fun i => by rw [← hcν,ho]; simp) (fun i j => by simp [ho])
  have hdiag := G.hodge_center.trans hd
  have htop := hdom c G hd
  have hstrict (j : Fin 3) (hj : j ≠ 0) : μ x j < μ x 0 := by
    fin_cases j
    · exact (hj rfl).elim
    · exact hl.trans_lt hg
    · exact hg
  obtain ⟨u,_,hu0,hue⟩ := exists_horizontal_unit_top_field g f x (fun i => c i.succ)
    G (μ x) 0 hdiag hstrict htop
  let n' := topCoefficientsField G.horizontal u
  have hspec := synchronous_signed_spectral_germs g f hdim G hp hg
  have hvalue : (w : M → ℝ) =ᶠ[𝓝 x] fun y =>
      Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
        topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) :=
    by
      filter_upwards [hw,hspec] with y hy hs
      exact hy.trans hs.1.symm
  have hνG : (fun y => ν y) =ᶠ[𝓝 x] fun y => G.normal y :=
    by
      filter_upwards [hprincipal,G.normal_germ] with y hy hG
      exact hy.1.trans hG.symm
  have heig := signedPlaneTensor_top_field_eigen_germ g f hdim x (fun i => c i.succ)
    G u w (by
      filter_upwards [hue,hvalue] with y hy hyv
      rw [hyv]
      exact hy.2.2)
  refine ⟨n',⟨⟨c,G,hd,u,hu0,hue,hνG,Filter.EventuallyEq.rfl,hvalue⟩⟩,?_⟩
  filter_upwards [hprincipal,hue,G.normal_germ,heig,hw] with y hy hyu hyG hyE hyw
  obtain ⟨hyν,e,heo,he0,he1,hed,hel,heg⟩ := hy
  have heG : e 0 = G.normal y := he0.trans (hyν.trans hyG.symm)
  have hcomponents := exterior_signedPlaneTensor_principal_components g G.normal y e (μ y)
    heo heG hed
  have hhorizontal : g.inner y (n' y) (e 0) = 0 := by rw [heG]; exact hyu.2.1
  have hwy : μ y 2 < w y := by rw [hyw]; exact heg
  obtain ⟨_,hs⟩ := exterior_unit_above_lower_tensor_eigenvector_sign g y e (μ y) heo
    (signedPlaneTensor g G.normal y) hcomponents (n' y) hhorizontal hyu.1 hel (w y) hwy hyE
  rw [he1] at hs
  have hline : bianchiLineTensor g n y = bianchiLineTensor g n' y :=
    (bianchiLineTensor_eq_of_pointwise_sign g n' n y hs).symm
  simp only [bianchiLowerPlaneTensor,ContMDiffSection.coe_sub,Pi.sub_apply]
  rw [hline]

end RicciFlow.VolumeDichotomy
