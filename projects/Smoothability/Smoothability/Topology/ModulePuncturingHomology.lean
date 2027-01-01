/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import Smoothability.Topology.Puncturing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-! # Finite point deletion on actual homology with arbitrary ring coefficients -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology Set

namespace Smoothability

variable (k : Type) [CommRing k]
variable {X : Type} [TopologicalSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]

/-- The original inclusion after deleting one point is an isomorphism below dimension minus one. -/
theorem moduleHomologyMap_compl_singleton_bijective (n d : ℕ)
    (hd : Module.finrank ℝ E = d) (hn : n + 1 < d) (p : X) :
    Function.Bijective (singularModuleHomologyMap k n
      (ContinuousMap.subtypeVal ({p}ᶜ : Set X))) := by
  let : T1Space X := ChartedSpace.t1Space E X
  have h₀ := TauCeti.isZero_singularHomology_complSingleton_of_ne
    (ModuleCat.of k k) (chartAt E p) (mem_chart_source E p) hd (by omega : n ≠ d)
  have h₁ := TauCeti.isZero_singularHomology_complSingleton_of_ne
    (ModuleCat.of k k) (chartAt E p) (mem_chart_source E p) hd (by omega : n + 1 ≠ d)
  let f := ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom (ContinuousMap.subtypeVal ({p}ᶜ : Set X)))
  have : IsIso f := (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of X))).isIso_homologyMap_map_of_isZero
    (ModuleCat.of k k) h₁ h₀
  exact (asIso f).toLinearEquiv.bijective

/-- Finite deletion preserves low-degree homology without any simple-connectivity hypothesis. -/
theorem moduleHomologyMap_compl_finite_bijective (n d : ℕ)
    (hd : Module.finrank ℝ E = d) (hn : n + 1 < d) {s : Set X} (hs : s.Finite) :
    Function.Bijective (singularModuleHomologyMap k n (ContinuousMap.subtypeVal sᶜ)) := by
  let : T1Space X := ChartedSpace.t1Space E X
  have homeo_bij {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
      Function.Bijective (singularModuleHomologyMap k n (ContinuousMap.ofClass e)) := by
    have h : (singularModuleHomologyMap k n (ContinuousMap.ofClass e) : _ → _) =
        singularModuleHomologyHomeomorph k n e := by
      funext a
      exact (singularModuleHomologyHomeomorph_apply k n e a).symm
    rw [h]
    exact (singularModuleHomologyHomeomorph k n e).bijective
  induction s, hs using Set.Finite.induction_on with
  | empty => exact homeo_bij (emptyComplementHomeomorph X)
  | @insert p s hps hs ih =>
      let : ChartedSpace E ↥(sᶜ) :=
        hs.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.chartedSpaceComap
      let pS : ↥(sᶜ) := ⟨p, hps⟩
      let e := complementInsertHomeomorph s p hps
      let f := ContinuousMap.subtypeVal sᶜ
      let g := ContinuousMap.subtypeVal ({pS}ᶜ : Set ↥(sᶜ))
      have he : ContinuousMap.subtypeVal (insert p s)ᶜ =
          f.comp (g.comp (ContinuousMap.ofClass e)) := rfl
      rw [he, singularModuleHomologyMap_comp, singularModuleHomologyMap_comp]
      exact ih.comp ((moduleHomologyMap_compl_singleton_bijective k n d hd hn pS).comp
        (homeo_bij e))

/-- The isomorphism retains the original inclusion on homology as its forward map. -/
@[expose] def moduleHomologyComplementFiniteEquiv (n d : ℕ)
    (hd : Module.finrank ℝ E = d) (hn : n + 1 < d) {s : Set X} (hs : s.Finite) :
    singularModuleHomology k n ↥(sᶜ) ≃ₗ[k] singularModuleHomology k n X :=
  LinearEquiv.ofBijective _ (moduleHomologyMap_compl_finite_bijective k n d hd hn hs)

end Smoothability
