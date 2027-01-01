/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MayerVietorisSplitting

/-! # Actual Mayer--Vietoris boundary isomorphisms -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X] {U V : Set X}
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- The original singular Mayer--Vietoris connecting map, on integral homology. -/
@[expose] def homologyCoverBoundary (n : ℕ) :
    integralSingularHomology (n + 1) X →ₗ[ℤ] integralSingularHomology n ↥(U ∩ V) :=
  (TopCat.mayerVietorisδ integralSingularCoefficients.{u}
    (X := TopCat.of X) hU hV hUV (n + 1) n).hom

/-- Vanishing of both adjacent homology degrees on each open piece makes the
actual connecting homomorphism an isomorphism. -/
theorem homologyCoverBoundary_bijective (n : ℕ)
    [Subsingleton (integralSingularHomology n U)]
    [Subsingleton (integralSingularHomology n V)]
    [Subsingleton (integralSingularHomology (n + 1) U)]
    [Subsingleton (integralSingularHomology (n + 1) V)] :
    Function.Bijective (homologyCoverBoundary hU hV hUV n) := by
  let δ := TopCat.mayerVietorisδ integralSingularCoefficients.{u}
    (X := TopCat.of X) hU hV hUV (n + 1) n
  have hmono : Mono δ :=
    (TopCat.mayerVietoris_exact₃ integralSingularCoefficients.{u}
      (X := TopCat.of X) hU hV hUV (n + 1) n).mono_g (by
        apply biprod.hom_ext'
        · rw [SSet.inl_mayerVietorisFromBiprod, comp_zero]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          change integralSingularHomology (n + 1) U at a
          rw [Subsingleton.elim a 0]
          exact map_zero _
        · rw [SSet.inr_mayerVietorisFromBiprod, comp_zero]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          change integralSingularHomology (n + 1) V at a
          rw [Subsingleton.elim a 0]
          exact map_zero _)
  have hepi : Epi δ :=
    (TopCat.mayerVietoris_exact₁ integralSingularCoefficients.{u}
      (X := TopCat.of X) hU hV hUV (n + 1) n).epi_f (by
        apply biprod.hom_ext
        · rw [SSet.mayerVietorisToBiprod_fst, zero_comp]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          change (_ : integralSingularHomology n U) = _
          exact Subsingleton.elim _ _
        · rw [SSet.mayerVietorisToBiprod_snd, zero_comp]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          change (_ : integralSingularHomology n V) = _
          exact Subsingleton.elim _ _)
  exact ⟨(ModuleCat.mono_iff_injective δ).mp hmono,
    (ModuleCat.epi_iff_surjective δ).mp hepi⟩

/-- The boundary equivalence retains the actual connecting homomorphism as its map. -/
@[expose] def homologyCoverBoundaryEquiv (n : ℕ)
    [Subsingleton (integralSingularHomology n U)]
    [Subsingleton (integralSingularHomology n V)]
    [Subsingleton (integralSingularHomology (n + 1) U)]
    [Subsingleton (integralSingularHomology (n + 1) V)] :
    integralSingularHomology (n + 1) X ≃ₗ[ℤ] integralSingularHomology n ↥(U ∩ V) :=
  LinearEquiv.ofBijective _ (homologyCoverBoundary_bijective hU hV hUV n)

@[simp]
theorem homologyCoverBoundaryEquiv_apply (n : ℕ)
    [Subsingleton (integralSingularHomology n U)]
    [Subsingleton (integralSingularHomology n V)]
    [Subsingleton (integralSingularHomology (n + 1) U)]
    [Subsingleton (integralSingularHomology (n + 1) V)]
    (a : integralSingularHomology (n + 1) X) :
    homologyCoverBoundaryEquiv hU hV hUV n a = homologyCoverBoundary hU hV hUV n a := rfl

end Smoothability
