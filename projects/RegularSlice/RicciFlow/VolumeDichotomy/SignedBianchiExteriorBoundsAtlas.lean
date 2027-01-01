/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsGlobal
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData

/-! # The actual principal atlas produces global unoriented Bianchi data -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The top axis is only locally oriented. Its actual line tensor, lower
projection, centered lower tensor and canonical test nevertheless agree on
overlaps and have global smooth representatives near the compact support. -/
theorem exists_bianchi_global_data_from_principal_atlas
    (g : SmoothRiemannianMetric I M) (f w b α : C^∞⟮I, M; ℝ⟯)
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (A : ExteriorSimpleTopAtlas g f Ω) :
    ∃ (P C : Tensor0SField (I := I) (M := M) ∞ 2)
      (Z : SmoothTangentField (I := I) (M := M)),
      ∀ i x, x ∈ K → x ∈ A.patch i →
        (∀ᶠ y in 𝓝 x, P y = bianchiLowerPlaneTensor g (A.normal i) (A.axis i) y) ∧
        (∀ᶠ y in 𝓝 x, C y = bianchiCenteredLowerTensor g (A.normal i) (A.axis i) w b y) ∧
        ((fun y => Z y) =ᶠ[𝓝 x] fun y =>
          bianchiHorizontalTestField g (A.normal i) (A.axis i) w α y) := by
  have hcover : ∀ x ∈ Ω, ∃ i : Ω, x ∈ A.patch i := fun x hx =>
    ⟨⟨x,hx⟩,A.center_mem ⟨x,hx⟩⟩
  have hnormal (i j : Ω) (x : M) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) :
      A.normal i x = A.normal j x := (A.normal_eq i x hi).trans (A.normal_eq j x hj).symm
  have hline (i j : Ω) (x : M) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) :
      bianchiLineTensor g (A.axis i) x = bianchiLineTensor g (A.axis j) x := by
    obtain ⟨e,ho,h0,h1,hd,hl,hg⟩ := A.principal i x hi
    obtain ⟨e',ho',h0',h1',hd',hl',hg'⟩ := A.principal j x hj
    have hs := signed_top_vectors_eq_or_neg g x (potentialUnitNormal g f x)
      e e' _ _ (h0.trans (A.normal_eq i x hi)) (h0'.trans (A.normal_eq j x hj))
      ho ho' hd hd' hl hg hl' hg'.le
    rw [h1,h1'] at hs
    exact (bianchiLineTensor_eq_of_pointwise_sign g (A.axis j) (A.axis i) x hs).symm
  have hνline (i j : Ω) (x : M) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) :
      bianchiLineTensor g (A.normal i) x = bianchiLineTensor g (A.normal j) x := by
    ext v
    have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
    rw [hv,bianchiLineTensor_apply,bianchiLineTensor_apply,hnormal i j x hi hj]
  have hP (i j : Ω) (x : M) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) :
      bianchiLowerPlaneTensor g (A.normal i) (A.axis i) x =
        bianchiLowerPlaneTensor g (A.normal j) (A.axis j) x := by
    simp only [bianchiLowerPlaneTensor,ContMDiffSection.coe_sub,Pi.sub_apply]
    rw [hνline i j x hi hj,hline i j x hi hj]
  have hC (i j : Ω) (x : M) (hi : x ∈ A.patch i) (hj : x ∈ A.patch j) :
      bianchiCenteredLowerTensor g (A.normal i) (A.axis i) w b x =
        bianchiCenteredLowerTensor g (A.normal j) (A.axis j) w b x := by
    have hE : signedPlaneTensor g (A.normal i) x = signedPlaneTensor g (A.normal j) x := by
      ext v
      have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
      rw [hv,signedPlaneTensor_apply,signedPlaneTensor_apply,hnormal i j x hi hj]
    simp only [bianchiCenteredLowerTensor,ContMDiffSection.coe_sub,Pi.sub_apply,
      tensor0SField_smulByFun_apply]
    rw [hE,hline i j x hi hj,hP i j x hi hj]
  exact exists_bianchi_global_principal_tensors_near_compact g w b α hK hΩ hKΩ
    A.patch A.isOpen_patch hcover A.normal A.axis hP hC

/-- Regular simple-top geometry produces the global unoriented tensors;
no atlas, orientation or overlap law is a supplied assumption. -/
theorem exists_bianchi_global_data_on_simple_top_compact
    (g : SmoothRiemannianMetric I M) (f w b α : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {K Ω : Set M}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hp : ∀ x ∈ Ω, 0 < normGradSqFun g f x)
    (hgap : ∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ∃ (P C : Tensor0SField (I := I) (M := M) ∞ 2)
      (Z : SmoothTangentField (I := I) (M := M)), ∀ x ∈ K,
      ∃ ν n : SmoothTangentField (I := I) (M := M),
        (∀ᶠ y in 𝓝 x, P y = bianchiLowerPlaneTensor g ν n y) ∧
        (∀ᶠ y in 𝓝 x, C y = bianchiCenteredLowerTensor g ν n w b y) ∧
        ((fun y => Z y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g ν n w α y) ∧
        (∀ᶠ y in 𝓝 x, ν y = potentialUnitNormal g f y ∧
          ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace I y),
            (∀ i j, g.inner y (e i) (e j) = if i = j then 1 else 0) ∧
            e 0 = ν y ∧ e 1 = n y ∧
            pointwiseHorizontalHodgeMatrix g y (fun i => e i.succ) =
              Matrix.diagonal (signedPrincipalSpectrum g y (potentialUnitNormal g f y)) ∧
            signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1 ≤
              signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 ∧
            signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 <
              signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0) := by
  obtain ⟨A⟩ := exists_exterior_simple_top_atlas g f hdim hΩ hp hgap
  obtain ⟨P,C,Z,he⟩ := exists_bianchi_global_data_from_principal_atlas g f w b α hK hΩ hKΩ A
  refine ⟨P,C,Z,?_⟩
  intro x hx
  let i : Ω := ⟨x,hKΩ hx⟩
  have hi : x ∈ A.patch i := A.center_mem i
  obtain ⟨hP,hC,hZ⟩ := he i x hx hi
  refine ⟨A.normal i,A.axis i,hP,hC,hZ,?_⟩
  filter_upwards [(A.isOpen_patch i).mem_nhds hi] with y hy
  exact ⟨A.normal_eq i y hy,A.principal i y hy⟩

end RicciFlow.VolumeDichotomy
