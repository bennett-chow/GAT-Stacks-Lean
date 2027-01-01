/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundMarkingAxis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedLocalDistance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAngularExtension

/-! # The transition between any two local markings of the same round cylinder metric -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.SphericalEnd

private theorem angular_germ_of_pair_neighborhoods {P : Type*} [TopologicalSpace P]
    (X Y : P → RoundLink) (hX : IsOpenMap X)
    (hlocal : ∀ p, ∃ O ∈ 𝓝 p, ∀ x ∈ O, ∀ y ∈ O,
      sphereAngle (Y x) (Y y) = sphereAngle (X x) (X y)) :
    ∃ A : P → Euc 4 →ₗᵢ[ℝ] Euc 4, IsLocallyConstant A ∧ ∀ p, A p (X p) = (Y p : Euc 4) := by
  apply exists_locallyConstant_of_unique_germ
    (fun (A : Euc 4 →ₗᵢ[ℝ] Euc 4) (p : P) => A (X p) = (Y p : Euc 4))
  intro p
  obtain ⟨O,hO,hpair⟩ := hlocal p
  obtain ⟨U,hUO,hU,hp⟩ := mem_nhds_iff.mp hO
  have hu := existsUnique_roundLink_angular_extension X Y U (hX _ hU) ⟨p,hp⟩
    (fun a ha b hb => hpair a (hUO ha) b (hUO hb))
  obtain ⟨A,hA,_⟩ := hu
  refine ⟨A,Filter.mem_of_superset (hU.mem_nhds hp) (fun x hx => hA x hx),?_⟩
  intro B hB
  obtain ⟨W,hWB,hW,hpW⟩ := mem_nhds_iff.mp hB
  have hi := existsUnique_roundLink_angular_extension X Y (U ∩ W) (hX _ (hU.inter hW))
    ⟨p,hp,hpW⟩ (fun a ha b hb => hpair a (hUO ha.1) b (hUO hb.1))
  exact hi.unique (fun _ hx => hWB hx.2) (fun x hx => hA x hx.1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- The angular rotation, axial orientation and axial origin relating two
arbitrary injective local metric isometries of a regular cylinder carrier
are constant on each connected component. -/
theorem exists_locallyConstant_round_marking_transition (t : Iio (0 : ℝ))
    (g : SmoothRiemannianMetric I M) (f k : M → RoundCylinder)
    (hf : IsLocalDiffeomorph I Cyl ∞ f) (hk : IsLocalDiffeomorph I Cyl ∞ k)
    (hfi : Function.Injective f) (hki : Function.Injective k)
    (hm : localPullMetric (cylinderSliceMetric t) f hf = g)
    (hn : localPullMetric (cylinderSliceMetric t) k hk = g) :
    ∃ (A : M → Euc 4 →ₗᵢ[ℝ] Euc 4) (ε c : M → ℝ),
      IsLocallyConstant A ∧ IsLocallyConstant ε ∧ IsLocallyConstant c ∧
      (∀ p, ε p = 1 ∨ ε p = -1) ∧
      ∀ p, A p (f p).1 = ((k p).1 : Euc 4) ∧ (k p).2 = ε p * (f p).2 + c p := by
  obtain ⟨ε,c,hε,hc,hsign,hax⟩ := local_cylinder_marking_axis t g f k hf hk hm hn
  have hlocal (p) : ∃ O ∈ 𝓝 p, ∀ x ∈ O, ∀ y ∈ O,
      sphereAngle (k x).1 (k y).1 = sphereAngle (f x).1 (f y).1 := by
    obtain ⟨U,hU,hfU⟩ := exists_nhds_pair_distance_of_localPullMetric _ f hf hfi p
    obtain ⟨W,hW,hkW⟩ := exists_nhds_pair_distance_of_localPullMetric _ k hk hki p
    refine ⟨(U ∩ W) ∩ {x | ε x = ε p} ∩ {x | c x = c p},
      inter_mem (inter_mem (inter_mem hU hW) (hε.eventually_eq p)) (hc.eventually_eq p),?_⟩
    intro x hx y hy
    have h₁ := hfU x hx.1.1.1 y hy.1.1.1
    have h₂ := hkW x hx.1.1.2 y hy.1.1.2
    rw [hm] at h₁
    rw [hn] at h₂
    have hlen : roundCylinderLength t (k x) (k y) = roundCylinderLength t (f x) (f y) :=
      congrArg ENNReal.toReal (h₂.symm.trans h₁)
    have he : ((k x).2 - (k y).2) ^ 2 = ((f x).2 - (f y).2) ^ 2 := by
      rw [hax x, hax y, hx.1.2, hy.1.2, hx.2, hy.2]
      rcases hsign p with he | he <;> rw [he] <;> ring
    have hsq := congrArg (fun z : ℝ => z ^ 2) hlen
    rw [roundCylinderLength_sq, roundCylinderLength_sq, he] at hsq
    have hmul := (sq_eq_sq₀ (mul_nonneg (sliceRadius_pos t).le (Real.arccos_nonneg _))
      (mul_nonneg (sliceRadius_pos t).le (Real.arccos_nonneg _))).mp (add_right_cancel hsq)
    exact mul_left_cancel₀ (sliceRadius_pos t).ne' hmul
  obtain ⟨A,hA,hrot⟩ := angular_germ_of_pair_neighborhoods (Prod.fst ∘ f) (Prod.fst ∘ k)
    (isOpenMap_fst.comp hf.isOpenMap) hlocal
  exact ⟨A,ε,c,hA,hε,hc,hsign,fun p => ⟨hrot p,hax p⟩⟩

end BryantBlueprint.SphericalEnd
