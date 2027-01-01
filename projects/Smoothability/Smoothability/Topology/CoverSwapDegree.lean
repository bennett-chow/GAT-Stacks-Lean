/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MayerVietorisBoundary
public import Smoothability.Topology.SingularMayerVietorisSign
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

/-! # Detecting a negative degree through an exchanged open cover -/

public section
noncomputable section

open Set CategoryTheory DifferentialGeometry.Topology

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X] {U V : Set X}

/-- A map exchanging two cover pieces acts by minus the identity in degree
`n + 1` when the boundary is bijective and its overlap action is the canonical
identity on points in degree `n`. -/
theorem homologyMap_eq_neg_of_cover_swap
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (f : C(X, X)) (hfU : MapsTo f U V) (hfV : MapsTo f V U) (n : ℕ)
    (hδ : Function.Bijective (homologyCoverBoundary hU hV hUV n))
    (hO : integralSingularHomologyMap n
      (⟨(hfU.inter_inter hfV).restrict, f.continuous.restrict (hfU.inter_inter hfV)⟩ :
        C(↥(U ∩ V), ↥(V ∩ U))) =
      integralSingularHomologyMap n
        (ContinuousMap.ofClass (Homeomorph.setCongr (Set.inter_comm U V))))
    (a : integralSingularHomology (n + 1) X) :
    integralSingularHomologyMap (n + 1) f a = -a := by
  let J := integralSingularHomologyMap n
    (ContinuousMap.ofClass (Homeomorph.setCongr (Set.inter_comm U V)))
  have hJ : Function.Injective J :=
    (integralSingularHomologyHomotopyEquiv n
      (Homeomorph.setCongr (Set.inter_comm U V)).toHomotopyEquiv).injective
  have hnat := TopCat.mayerVietorisδ_naturality integralSingularCoefficients.{u}
    hU hV hUV hV hU ((Set.union_comm V U).trans hUV)
    (TopCat.ofHom f) hfU hfV (n + 1) n rfl
  rw [TopCat.mayerVietorisδ_swap (X := TopCat.of X) (U := U) (V := V)
    integralSingularCoefficients.{u}
    hU hV hUV (n + 1) n rfl] at hnat
  have hn := congrArg (fun F => F.hom a) hnat
  change integralSingularHomologyMap n
      (⟨(hfU.inter_inter hfV).restrict, f.continuous.restrict (hfU.inter_inter hfV)⟩ :
        C(↥(U ∩ V), ↥(V ∩ U))) (homologyCoverBoundary hU hV hUV n a) =
    -J (homologyCoverBoundary hU hV hUV n
      (integralSingularHomologyMap (n + 1) f a)) at hn
  rw [hO] at hn
  apply hδ.injective
  apply hJ
  simpa only [map_neg, neg_neg] using (congrArg Neg.neg hn).symm

end Smoothability
