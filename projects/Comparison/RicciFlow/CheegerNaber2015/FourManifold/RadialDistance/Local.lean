import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.FlatTransfer
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.LocalPullback

/-! Local two-point distances from a differential isometry on an open metric band. -/
noncomputable section
open Set Manifold Filter TopologicalSpace Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] [RegularSpace M] [RegularSpace N]

/-- Local two-point agreement of the original global Riemannian path distances follows from
the metric differential identity on an open neighborhood in equal dimensions. -/
theorem exists_local_distance_of_isometric_differential_on (g : SmoothRiemannianMetric I M)
    (q : SmoothRiemannianMetric J N) (U : Opens M) {φ : M → N} (hφ : ContMDiff I J ∞ φ)
    (hn : Module.finrank ℝ E = Module.finrank ℝ F)
    (hi : ∀ x ∈ U, ∀ v w, q.inner (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) = g.inner x v w)
    (p : M) (hp : p ∈ U) : ∃ A ∈ 𝓝 p, ∀ x ∈ A, ∀ y ∈ A,
      riemannianEDistOf g x y = riemannianEDistOf q (φ x) (φ y) := by
  let f := φ ∘ (Subtype.val : U → M)
  have hf : ContMDiff I J ∞ f := hφ.comp contMDiff_subtype_val
  have hd (x : U) : mfderiv I J f x = mfderiv I J φ x.val :=
    Topology.Manifold.mfderiv_restrict_open I J U φ hφ x
  have hpair (x : U) (v w : TangentSpace I x) :
      q.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = (g.restrictOpen U).inner x v w := by
    rw [hd]
    exact hi x.val x.property v w
  have hl : IsLocalDiffeomorph I J ∞ f := fun x => by
    apply Topology.Manifold.isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hf
      BoundarylessManifold.isInteriorPoint hn
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    have hh := hpair x u u
    change mfderiv I J f x u = 0 at hu
    rw [hu,map_zero] at hh
    exact (ne_of_gt ((g.restrictOpen U).pos x u hne)) hh.symm
  let x : U := ⟨p,hp⟩
  obtain ⟨A,hA,h₁⟩ :=
    exists_local_distance_of_isometric_differential (g.restrictOpen U) q f hl hpair x
  obtain ⟨B,hB,h₂⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g U x
  have hN : Subtype.val '' A ∈ 𝓝 p :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hA
  refine ⟨(Subtype.val '' A) ∩ B,inter_mem hN hB,?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩,hyB⟩ _ ⟨⟨z,hz,rfl⟩,hzB⟩
  exact (h₂ y z hyB hzB).symm.trans (h₁ y hy z hz)

end DifferentialGeometry.FourManifold
