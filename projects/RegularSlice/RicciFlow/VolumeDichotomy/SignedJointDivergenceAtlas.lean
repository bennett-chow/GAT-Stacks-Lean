/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsAtlas
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsPrincipal
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasIntrinsic
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationWeights

/-! # A common unoriented principal atlas for the two signed divergence tests -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Smooth test objects shared by the Yano and weak Bianchi identities. The
derivative of the Yano flux and that of the lower tensor can be evaluated
using the same local top eigenline. All scalar equalities are genuine germs. -/
structure SignedJointDivergenceData (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (K : Set M) (k : ℝ) where
  w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  om : C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  ζ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  rayFlux : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)
  rayRic : C^∞⟮𝓘(ℝ, E), M; ℝ⟯
  lowerTensor : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2
  test : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M)
  top_eq : (w : M → ℝ) =ᶠ[𝓝ˢ K] fun x => signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0
  trace_eq : (b : M → ℝ) =ᶠ[𝓝ˢ K] fun x =>
    signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2
  om_eq : (om : M → ℝ) =ᶠ[𝓝ˢ K] fun x => 4*(w x)^2-k*b x/w x
  coeff_eq : (ζ : M → ℝ) =ᶠ[𝓝ˢ K] fun x => 8*w x/(w x-b x/2)
  local_data : ∀ x ∈ K, ∃ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
    BianchiActualPrincipalGerm g f x ν n ∧
    ((fun y => rayFlux y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y) ∧
    ((rayRic : M → ℝ) =ᶠ[𝓝 x] fun y => ricciTensor g y (n y) (n y)) ∧
    (∀ᶠ y in 𝓝 x, lowerTensor y = bianchiCenteredLowerTensor g ν n w b y) ∧
    ((fun y => test y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g ν n w ζ y)

/-- A strict top gap and positive top value on a compact test set suffice for
both divergences, with no orientation assumption or simplicity of the lower eigenvalues. -/
theorem exists_signed_joint_divergence_data (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (htop : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0)
    (hw₀ : ∀ x ∈ K, 0 < signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) (k : ℝ) :
    Nonempty (SignedJointDivergenceData g f K k) := by
  obtain ⟨A⟩ := exists_exterior_simple_top_atlas g f hdim hΩ hp htop
  obtain ⟨w,hw⟩ := exists_axial_mixed_top_representative g f hdim hK hΩ hKΩ hp htop
  obtain ⟨b,hb⟩ := exists_exterior_lower_trace_representative g f hdim hK hΩ hKΩ hp htop
  have hden (x : M) (hx : x ∈ K) : 0 < w x-b x/2 := by
    let i : Ω := ⟨x,hKΩ hx⟩
    obtain ⟨_,_,_,_,_,h₁,h₂⟩ := A.principal i x (A.center_mem i)
    linarith only [hw.self_of_nhdsSet hx,hb.self_of_nhdsSet hx,h₁,h₂]
  obtain ⟨om,ζ,hom,hζ⟩ := exists_axial_mixed_weights_near_compact w b k hK
    (fun x hx => (hw.self_of_nhdsSet hx).symm ▸ hw₀ x hx) hden
  obtain ⟨_,C,Z,hBZ⟩ := exists_bianchi_global_data_from_principal_atlas g f w b ζ hK hΩ hKΩ A
  have hcover : ∀ x ∈ Ω, ∃ i : Ω, x ∈ A.patch i := fun x hx => ⟨⟨x,hx⟩,A.center_mem _⟩
  have hunit (i : Ω) x (hx : x ∈ A.patch i) : g.inner x (A.axis i x) (A.axis i x) = 1 := by
    obtain ⟨e,he,_,h₁,_⟩ := A.principal i x hx
    rw [← h₁,he]
    simp
  have hline (i j : Ω) x (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) :
      bianchiLineTensor g (A.axis i) x = bianchiLineTensor g (A.axis j) x := by
    obtain ⟨e,ho,h0,h1,hd,hl,hg⟩ := A.principal i x hi
    obtain ⟨e',ho',h0',h1',hd',hl',hg'⟩ := A.principal j x hj
    have hs := signed_top_vectors_eq_or_neg g x (potentialUnitNormal g f x)
      e e' _ _ (h0.trans (A.normal_eq i x hi)) (h0'.trans (A.normal_eq j x hj))
      ho ho' hd hd' hl hg hl' hg'.le
    rw [h1,h1'] at hs
    exact (bianchiLineTensor_eq_of_pointwise_sign g (A.axis j) (A.axis i) x hs).symm
  obtain ⟨X,r,hX⟩ := exists_axial_global_data_near_compact g hK hΩ hKΩ A.patch
    A.isOpen_patch hcover A.axis hline hunit
  refine ⟨⟨w,b,om,ζ,X,r,C,Z,hw,hb,hom,hζ,?_⟩⟩
  intro x hx
  let i : Ω := ⟨x,hKΩ hx⟩
  have hi := A.center_mem i
  obtain ⟨hY,hr⟩ := hX i x hx hi
  obtain ⟨_,hC,hZ⟩ := hBZ i x hx hi
  refine ⟨A.normal i,A.axis i,?_,hY,hr,hC,hZ⟩
  filter_upwards [(A.isOpen_patch i).mem_nhds hi] with y hy
  exact ⟨A.normal_eq i y hy,A.principal i y hy⟩

end RicciFlow.VolumeDichotomy
