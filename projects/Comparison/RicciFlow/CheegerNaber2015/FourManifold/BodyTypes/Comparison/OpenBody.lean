import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.NeighborhoodControl
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! Restricting a smooth body comparison to the preimage of the desired reference neighborhood. -/
noncomputable section
open Set Filter Function Metric Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A central source set and a fixed target neighborhood determine smoothly diffeomorphic
open bodies whenever an injective local diffeomorphism captures the target. -/
theorem exists_open_body_of_local_comparison {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [TopologicalSpace N] [ChartedSpace (Euc n) N]
    (f : M → N) (U : Opens M) (V : Opens N) {K : Set M} (hKU : K ⊆ U)
    (hloc : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ f U) (hi : InjOn f U)
    (hK : MapsTo f K V) (hV : (V : Set N) ⊆ f '' U) :
    ∃ W : Opens M, K ⊆ W ∧ (W : Set M) ⊆ U ∧ Nonempty (W ≃ₘ⟮𝓡 n, 𝓡 n⟯ V) := by
  let W : Opens M := ⟨(U : Set M) ∩ f ⁻¹' (V : Set N),
    hloc.contMDiffOn.continuousOn.isOpen_inter_preimage U.isOpen V.isOpen⟩
  let T (z : W) : V := ⟨f z.val,z.property.2⟩
  have hres := isLocalDiffeomorph_restrict_open W
    (show IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ f W from fun x => hloc ⟨x.val,x.property.1⟩)
  have ht : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ T := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun y : W => y.property.2) (hres x)
  refine ⟨W,fun x hx => ⟨hKU hx,hK hx⟩,fun _ hx => hx.1,⟨ht.diffeomorphOfBijective ⟨?_,?_⟩⟩⟩
  · intro x y he
    exact Subtype.ext (hi x.property.1 y.property.1 (congrArg Subtype.val he))
  · intro y
    obtain ⟨x,hx,hxy⟩ := hV y.property
    exact ⟨⟨x,hx,show f x ∈ V from hxy.symm ▸ y.property⟩,Subtype.ext hxy⟩

/-- Both directions of a harmonic parameter chart are actual local diffeomorphisms on
the full prescribed source ball and its image. -/
theorem harmonic_chart_local_diffeomorph {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {r : ℝ} {φ : OpenPartialHomeomorph (Euc n) M} (h : IsChart g o r φ)
    {z : Euc n} (hz : z ∈ ball 0 r) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ z ∧
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ.symm (φ z) := by
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) M ∞ :=
    { toFun := φ
      invFun := φ.symm
      source := ball 0 r
      target := φ '' ball 0 r
      map_source' := fun z hz => mem_image_of_mem _ hz
      map_target' := by rintro _ ⟨z,hz,rfl⟩; simpa [φ.left_inv (h.source_subset hz)] using hz
      left_inv' := fun z hz => φ.left_inv (h.source_subset hz)
      right_inv' := by rintro _ ⟨z,hz,rfl⟩; rw [φ.left_inv (h.source_subset hz)]
      open_source := isOpen_ball
      open_target := φ.isOpen_image_of_subset_source isOpen_ball h.source_subset
      contMDiffOn_toFun := h.smooth
      contMDiffOn_invFun := h.smooth_inverse }
  exact ⟨d.isLocalDiffeomorphAt _ _ _ hz,d.symm.isLocalDiffeomorphAt _ _ _ (mem_image_of_mem _ hz)⟩

end DifferentialGeometry.FourManifold
