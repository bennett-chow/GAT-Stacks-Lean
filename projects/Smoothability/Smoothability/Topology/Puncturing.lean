/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.VanKampenInclusion
public import Smoothability.Topology.ComplementInsert
public import TauCeti.Geometry.Manifold.Connected
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Homotopy.PuncturedStarConvex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Puncturing a topological manifold in dimension at least three -/

public section

noncomputable section

open Set Metric Topology

namespace Smoothability

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- A punctured ball is simply connected above real dimension two. -/
theorem isSimplyConnected_ball_sdiff_singleton (hE : 2 < Module.rank ℝ E)
    (p : E) {r : ℝ} (hr : 0 < r) : IsSimplyConnected (ball p r \ {p}) := by
  let : SimplyConnectedSpace (sphere p (r / 2)) :=
    TauCeti.simplyConnectedSpace_sphere hE p (by positivity)
  have hs : sphere p (r / 2) ⊆ ball p r := by
    intro z hz
    rw [mem_ball, mem_sphere.mp hz]
    linarith
  exact ((convex_ball p r).starConvex (mem_ball_self hr)).sphereHomotopyEquiv
    (by positivity : 0 < r / 2) hs |>.symm.simplyConnectedSpace

/-- A topological chart supplies a simply connected neighborhood whose punctured
version is also simply connected. No smooth structure is used. -/
theorem exists_simplyConnected_puncturable_neighborhood
    (hE : 2 < Module.rank ℝ E) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected U ∧
      IsSimplyConnected (U \ {p}) := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let U := e.symm '' ball (e p) r
  have he : ball (e p) r ≃ₜ U := e.symm.homeomorphOfImageSubsetSource hball rfl
  have hU : IsSimplyConnected U := by
    let : ContractibleSpace (ball (e p) r) :=
      (convex_ball (e p) r).contractibleSpace ⟨e p, mem_ball_self hr⟩
    exact he.symm.toHomotopyEquiv.simplyConnectedSpace
  have hset : e.symm '' (ball (e p) r \ {e p}) = U \ {p} := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hyp⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      intro h
      apply hyp
      change e.symm y = p at h
      simpa only [mem_singleton_iff, e.right_inv (hball hy)] using congrArg e h
    · rintro ⟨⟨y, hy, rfl⟩, hyp⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      intro h
      apply hyp
      change y = e p at h
      rw [h, e.left_inv hp]
      rfl
  have hpunc : IsSimplyConnected (U \ {p}) := by
    let : SimplyConnectedSpace ↥(ball (e p) r \ {e p}) :=
      isSimplyConnected_ball_sdiff_singleton hE (e p) hr
    exact (e.symm.homeomorphOfImageSubsetSource (sdiff_subset.trans hball) hset).symm
      |>.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨U, e.isOpen_image_symm_of_subset_target isOpen_ball hball,
    ⟨e p, mem_ball_self hr, e.left_inv hp⟩, hU, hpunc⟩

/-- Removing a finite set leaves a topological manifold path connected in dimension
at least two. The result concerns the actual subspace topology. -/
theorem isPathConnected_compl_of_finite (hE : 1 < Module.rank ℝ E)
    [ConnectedSpace X] {s : Set X} (hs : s.Finite) : IsPathConnected sᶜ := by
  let : T1Space X := ChartedSpace.t1Space E X
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  exact hs.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp
    (TauCeti.isConnected_compl_of_finite_of_one_lt_rank hE hs)

/-- A point deletion preserves the fundamental group in dimension at least three,
through the map induced by the original inclusion, at every remaining base point. -/
theorem fundamentalGroup_map_compl_singleton_bijective
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X] (p : X) (x : ({p}ᶜ : Set X)) :
    Function.Bijective
      (FundamentalGroup.map (ContinuousMap.subtypeVal ({p}ᶜ : Set X)) x) := by
  let : T1Space X := ChartedSpace.t1Space E X
  obtain ⟨U, hUo, hpU, hU, hpunc⟩ := exists_simplyConnected_puncturable_neighborhood hE p
  have hcover : interior ({p}ᶜ : Set X) ∪ interior U = univ := by
    rw [isOpen_compl_singleton.interior_eq, hUo.interior_eq]
    ext y
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hy : y = p
    · exact Or.inr (hy ▸ hpU)
    · exact Or.inl hy
  apply fundamentalGroup_map_subtypeVal_bijective_of_cover hcover
    (isPathConnected_compl_of_finite (Cardinal.one_lt_two.trans hE) (finite_singleton p)) hU
    (x := x)
  simpa only [inter_comm, sdiff_eq] using hpunc

/-- Deleting finitely many points preserves the actual inclusion-induced fundamental-group
map in every real topological manifold of dimension at least three. -/
theorem fundamentalGroup_map_compl_finite_bijective
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X] {s : Set X} (hs : s.Finite)
    (x : ↥(sᶜ)) : Function.Bijective
      (FundamentalGroup.map (ContinuousMap.subtypeVal sᶜ) x) := by
  let : T1Space X := ChartedSpace.t1Space E X
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact (emptyComplementHomeomorph X).toHomotopyEquiv.fundamentalGroup_map_bijective x
  | @insert p s hps hs ih =>
      let : ChartedSpace E ↥(sᶜ) :=
        hs.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.chartedSpaceComap
      let : PathConnectedSpace ↥(sᶜ) := isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_compl_of_finite (Cardinal.one_lt_two.trans hE) hs)
      let pS : ↥(sᶜ) := ⟨p, hps⟩
      let e := complementInsertHomeomorph s p hps
      let f := ContinuousMap.subtypeVal sᶜ
      let g := ContinuousMap.subtypeVal ({pS}ᶜ : Set ↥(sᶜ))
      have he : ContinuousMap.subtypeVal (insert p s)ᶜ =
          f.comp (g.comp (ContinuousMap.ofClass e)) := rfl
      rw [he, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
      exact (ih _).comp ((fundamentalGroup_map_compl_singleton_bijective hE pS (e x)).comp
        (e.toHomotopyEquiv.fundamentalGroup_map_bijective x))

/-- The point-puncturing isomorphism retains the original inclusion as its forward map. -/
@[expose] def fundamentalGroupComplementFiniteEquiv
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X] {s : Set X} (hs : s.Finite) (x : ↥(sᶜ)) :
    FundamentalGroup ↥(sᶜ) x ≃* FundamentalGroup X x :=
  MulEquiv.ofBijective _ (fundamentalGroup_map_compl_finite_bijective hE hs x)

@[simp]
theorem fundamentalGroupComplementFiniteEquiv_apply
    (hE : 2 < Module.rank ℝ E) [ConnectedSpace X] {s : Set X} (hs : s.Finite)
    (x : ↥(sᶜ)) (g : FundamentalGroup ↥(sᶜ) x) :
    fundamentalGroupComplementFiniteEquiv hE hs x g =
      FundamentalGroup.map (ContinuousMap.subtypeVal sᶜ) x g := rfl

/-- Finite point deletion preserves simple connectivity in dimension at least three. -/
theorem isSimplyConnected_compl_finite (hE : 2 < Module.rank ℝ E)
    [SimplyConnectedSpace X] {s : Set X} (hs : s.Finite) : IsSimplyConnected sᶜ := by
  let : PathConnectedSpace ↥(sᶜ) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_of_finite (Cardinal.one_lt_two.trans hE) hs)
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => ?_⟩
  let : Subsingleton (FundamentalGroup ↥(sᶜ) x) :=
    (fundamentalGroup_map_compl_finite_bijective hE hs x).injective.subsingleton
  exact Quotient.eq.mp (congrArg CategoryTheory.End.asHom (Subsingleton.elim
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)))))

end Smoothability
