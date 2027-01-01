/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.Puncturing
public import Smoothability.Topology.CohomologyMap
public import IndexTheory.Donaldson.Model4
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
public import IndexTheory.Donaldson.IntegralEvaluation

/-! # The actual homology and cohomology maps under finite point deletion -/

public section

noncomputable section

open Set DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Two neighboring vanishing relative groups make the original inclusion a homology
isomorphism, by exactness of the actual singular pair sequence. -/
theorem integralHomologyInclusion_bijective_of_relative_subsingleton
    (A : Set X) (k : ℕ) [Subsingleton (integralRelativeHomology k A)]
    [Subsingleton (integralRelativeHomology (k + 1) A)] :
    Function.Bijective (integralSingularHomologyMap k (singularSubspaceInclusion A)) := by
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    have hz : integralSingularHomologyMap k (singularSubspaceInclusion A) (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    obtain ⟨c, hc⟩ := (integralRelative_exact_subspace k A (a - b)).mp hz
    rw [Subsingleton.elim c 0, map_zero] at hc
    exact hc.symm
  · intro a
    exact (integralRelative_exact_absolute k A a).mp (Subsingleton.elim _ _)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]

/-- Deleting a point preserves integral singular homology in degrees strictly below
one less than the manifold dimension, with the original inclusion as map. -/
theorem integralHomologyMap_compl_singleton_bijective (n k : ℕ)
    (hd : Module.finrank ℝ E = n + 2) (hk : k + 1 < n + 2) (p : X) :
    Function.Bijective
      (integralSingularHomologyMap k (singularSubspaceInclusion ({p}ᶜ : Set X))) := by
  let : T1Space X := ChartedSpace.t1Space E X
  let := integralManifoldLocal_subsingleton E n k hd (by omega) X p
  let := integralManifoldLocal_subsingleton E n (k + 1) hd (by omega) X p
  exact integralHomologyInclusion_bijective_of_relative_subsingleton _ k

/-- Finite point deletion preserves the original low-degree integral homology map.
No compactness or simple connectivity is required. -/
theorem integralHomologyMap_compl_finite_bijective (n k : ℕ)
    (hd : Module.finrank ℝ E = n + 2) (hk : k + 1 < n + 2)
    {s : Set X} (hs : s.Finite) :
    Function.Bijective (integralSingularHomologyMap k (singularSubspaceInclusion sᶜ)) := by
  let : T1Space X := ChartedSpace.t1Space E X
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (integralSingularHomologyHomotopyEquiv k
      (emptyComplementHomeomorph X).toHomotopyEquiv).bijective
  | @insert p s hps hs ih =>
      let : ChartedSpace E ↥(sᶜ) :=
        hs.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.chartedSpaceComap
      let pS : ↥(sᶜ) := ⟨p, hps⟩
      let e := complementInsertHomeomorph s p hps
      let f := singularSubspaceInclusion sᶜ
      let g := singularSubspaceInclusion ({pS}ᶜ : Set ↥(sᶜ))
      have he : singularSubspaceInclusion (insert p s)ᶜ =
          f.comp (g.comp (ContinuousMap.ofClass e)) := rfl
      rw [he, integralSingularHomologyMap_comp, integralSingularHomologyMap_comp]
      exact ih.comp ((integralHomologyMap_compl_singleton_bijective n k hd hk pS).comp
        (integralSingularHomologyHomotopyEquiv k e.toHomotopyEquiv).bijective)

/-- The low-degree homology isomorphism keeps its forward inclusion equation. -/
@[expose] def integralHomologyComplementFiniteEquiv (n k : ℕ)
    (hd : Module.finrank ℝ E = n + 2) (hk : k + 1 < n + 2)
    {s : Set X} (hs : s.Finite) :
    integralSingularHomology k ↥(sᶜ) ≃ₗ[ℤ] integralSingularHomology k X :=
  LinearEquiv.ofBijective _ (integralHomologyMap_compl_finite_bijective n k hd hk hs)

@[simp]
theorem integralHomologyComplementFiniteEquiv_apply (n k : ℕ)
    (hd : Module.finrank ℝ E = n + 2) (hk : k + 1 < n + 2)
    {s : Set X} (hs : s.Finite) (a : integralSingularHomology k ↥(sᶜ)) :
    integralHomologyComplementFiniteEquiv n k hd hk hs a =
      integralSingularHomologyMap k (singularSubspaceInclusion sᶜ) a := rfl

end Smoothability

namespace Smoothability

variable {M : Type} [TopologicalSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The actual H² pullback is bijective after finitely many point deletions from a
simply connected topological four-manifold. -/
theorem integralH2Map_compl_finite_bijective {s : Set M} (hs : s.Finite) :
    Function.Bijective (integralSingularCohomologyMap 2 (singularSubspaceInclusion sᶜ)) := by
  have hd : Module.finrank ℝ Model4 = 2 + 2 := by simp
  have hdim : 2 < Module.rank ℝ Model4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Model4]
  let : SimplyConnectedSpace ↥(sᶜ) := isSimplyConnected_compl_finite hdim hs
  exact integralH2Map_bijective_of_homologyMap _
    (integralHomologyMap_compl_finite_bijective 2 2 hd (by omega) hs)

/-- The actual degree-two cohomology equivalence under finite point deletion. -/
@[expose] def integralH2ComplementFiniteEquiv {s : Set M} (hs : s.Finite) :
    IntegralH2 M ≃ₗ[ℤ] IntegralH2 ↥(sᶜ) :=
  LinearEquiv.ofBijective _ (integralH2Map_compl_finite_bijective hs)

@[simp]
theorem integralH2ComplementFiniteEquiv_apply {s : Set M} (hs : s.Finite)
    (a : IntegralH2 M) :
    integralH2ComplementFiniteEquiv hs a =
      integralSingularCohomologyMap 2 (singularSubspaceInclusion sᶜ) a := rfl

end Smoothability
