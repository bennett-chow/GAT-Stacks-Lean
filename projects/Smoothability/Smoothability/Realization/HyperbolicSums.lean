/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Intersection
public import Smoothability.ConnectedSum.Smooth
public import Smoothability.Realization.SphereProduct
public import Smoothability.LinearAlgebra.BilinearForm.IntegralNormalForms
public import Smoothability.Topology.IntersectionInvariants

/-! # Actual smooth simply connected realizations of every hyperbolic sum -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- Every finite hyperbolic sum is realized on actual integral singular H² of a
closed smooth simply connected four-manifold. The zero case is the actual S⁴;
the successor step uses the chosen sum with S² × S². The assertion holds for
either fundamental class of each constructed manifold. -/
theorem exists_closed_smooth_hyperbolic (n : ℕ) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        CompactSpace M ∧ T2Space M ∧ SimplyConnectedSpace M ∧ IsManifold (𝓡 4) ∞ M ∧
        ∀ (u : integralSingularHomology 4 M), IsFundamentalClass4 u →
          Nonempty ((intersectionForm u).IsometryEquiv (integralHyperbolic n)) := by
  induction n with
  | zero =>
    refine ⟨Sphere4, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, ?_⟩
    intro u _
    refine ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _, map_app' := ?_ }⟩
    intro a b
    rw [show a = 0 from Subsingleton.elim _ _]
    simp
  | succ n ih =>
    obtain ⟨M, t, cs, hC, hT, hSC, hS, hForm⟩ := ih
    let := t
    let := cs
    let := hC
    let := hT
    let := hSC
    let := hS
    obtain ⟨f, hf, g, hg, _, _, hSum⟩ := ChartConnectedSum.exists_isManifold_at
      (E := Model4) (Classical.arbitrary SphereProduct) (Classical.arbitrary M)
    let := hSum
    refine ⟨ChartConnectedSum f hf g hg, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_⟩
    intro u hu
    obtain ⟨uH, uM, hH, hM, ⟨e⟩⟩ :=
      ChartConnectedSum.exists_intersectionForm_isometry f hf g hg u hu
    obtain ⟨eH⟩ := sphereProduct_intersectionForm_hyperbolic uH hH
    obtain ⟨eM⟩ := hForm uM hM
    let : Module ℤ (IntegralH2 SphereProduct × IntegralH2 M) := Prod.instModule
    let : Module ℤ ((ℤ × ℤ) × (Fin n → ℤ × ℤ)) := Prod.instModule
    exact ⟨(e.trans (eH.prodCongr eM)).trans (piConsIsometry EvenCore.hyperbolicPlane n)⟩

/-- These actual smooth realizations have rank `2n`, zero absolute signature, and
an explicit local-generator fundamental class with an even hyperbolic pairing. -/
theorem exists_closed_smooth_hyperbolic_invariants (n : ℕ) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        ∃ hC : CompactSpace M, letI := hC;
          ∃ hT : T2Space M, letI := hT;
            ∃ hSC : SimplyConnectedSpace M, letI := hSC;
              IsManifold (𝓡 4) ∞ M ∧ Module.finrank ℤ (IntegralH2 M) = 2 * n ∧
                absoluteIntersectionSignature M = 0 ∧
                ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u ∧
                  Nonempty ((intersectionForm u).IsometryEquiv (integralHyperbolic n)) ∧
                  ∀ a : IntegralH2 M, Even (intersectionForm u a a) := by
  obtain ⟨M, t, cs, hC, hT, hSC, hS, hForm⟩ := exists_closed_smooth_hyperbolic n
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 M
  obtain ⟨e⟩ := hForm u hu
  obtain ⟨e'⟩ := hForm (-u) (isFundamentalClass4_neg u hu)
  have hs := intersectionSignature_eq_of_isometry u hu (-u)
    (isFundamentalClass4_neg u hu) (e.trans e'.symm)
  rw [intersectionSignature_neg u hu] at hs
  have hz : intersectionSignature u hu = 0 := by omega
  refine ⟨M, t, cs, hC, hT, hSC, hS,
    e.toLinearEquiv.finrank_eq.trans (finrank_integralHyperbolic n), ?_, u, hu, ⟨e⟩, ?_⟩
  · rw [absoluteIntersectionSignature_eq u hu, hz]
    rfl
  · intro a
    rw [← e.map_app a a]
    exact integralHyperbolic_even n (e a)

end Smoothability.Realization
