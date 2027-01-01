/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import IndexTheory.Donaldson.IntersectionForm

/-!
# Actual cap evaluation on relative connecting classes

This proves the topological evaluation step on the upstream singular complexes.
It does not construct a relative manifold fundamental class or a moduli space.
-/

@[expose] public section

namespace IndexTheory.Donaldson
noncomputable section
open DifferentialGeometry.Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Normalized actual integral evaluation, expressed using the cap product. -/
def capEvaluation (n : ℕ) (a : integralSingularCohomology n X)
    (c : integralSingularHomology n X) : ℤ :=
  integralZeroAugmentation (integralSingularCohomologyCapProduct n 0 a c)

@[simp] theorem capEvaluation_zero (n : ℕ) (a : integralSingularCohomology n X) :
    capEvaluation n a 0 = 0 := by simp [capEvaluation]

/-- Naturality uses the actual induced homology and cohomology maps. -/
theorem capEvaluation_natural (n : ℕ) (f : ContinuousMap X Y)
    (a : integralSingularCohomology n Y) (c : integralSingularHomology n X) :
    capEvaluation n (integralSingularCohomologyMap n f a) c =
      capEvaluation n a (integralSingularHomologyMap n f c) := by
  unfold capEvaluation
  erw [← integralSingularCohomologyCapProduct_natural n 0 f a c]
  exact (LinearMap.congr_fun (integralZeroAugmentation_natural f) _).symm

/-- A class killed by inclusion evaluates to zero against every extending class. -/
theorem capEvaluation_eq_zero_of_map_eq_zero (n : ℕ) (f : ContinuousMap X Y)
    (a : integralSingularCohomology n Y) (c : integralSingularHomology n X)
    (hc : integralSingularHomologyMap n f c = 0) :
    capEvaluation n (integralSingularCohomologyMap n f a) c = 0 := by
  rw [capEvaluation_natural, hc, capEvaluation_zero]

/-- Relative exactness kills the connecting class under the actual inclusion. -/
theorem inclusion_connecting_eq_zero (n : ℕ) (A : Set X)
    (w : integralRelativeHomology (n + 1) A) :
    integralSingularHomologyMap n (singularSubspaceInclusion A)
      (integralRelativeConnecting n A w) = 0 := by
  exact (integralRelative_exact_subspace n A).apply_apply_eq_zero w

/-- Every extending class vanishes on an actual relative connecting class.
This includes degree zero. Geometric boundary-class identification stays open. -/
theorem capEvaluation_connecting_eq_zero (n : ℕ) (A : Set X)
    (a : integralSingularCohomology n X) (w : integralRelativeHomology (n + 1) A) :
    capEvaluation n (integralSingularCohomologyMap n (singularSubspaceInclusion A) a)
      (integralRelativeConnecting n A w) = 0 := by
  exact capEvaluation_eq_zero_of_map_eq_zero n (singularSubspaceInclusion A) a _
    (inclusion_connecting_eq_zero n A w)

/-- Exact algebraic contradiction used after a geometric boundary-class and
Hopf-bundle calculation have been supplied. Neither geometric producer is assumed
silently: the extension and normalized nonzero evaluation are explicit inputs. -/
theorem no_extension_of_nonzero_capEvaluation (n : ℕ) (A : Set X)
    (a : integralSingularCohomology n X) (c : integralSingularHomology n A)
    (hboundary : ∃ w : integralRelativeHomology (n + 1) A,
      integralRelativeConnecting n A w = c)
    (hne : capEvaluation n
      (integralSingularCohomologyMap n (singularSubspaceInclusion A) a) c ≠ 0) : False := by
  obtain ⟨w, rfl⟩ := hboundary
  exact hne (capEvaluation_connecting_eq_zero n A a w)

end
end IndexTheory.Donaldson
