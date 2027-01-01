/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalPairing
public import Smoothability.Topology.RelativeSigmaLocality

/-! # Each exceptional component inherits its original integral local orientation -/

public section
noncomputable section

open CategoryTheory Topology
open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- Core points of an original resolution component avoid the actual attachment domain. -/
theorem resolutionPieces_core_not_mem (i : TorusFixedIndex) (x : resolutionBall)
    (hx : x ∉ resolutionBallRegular) :
    (⟨i, x⟩ : ResolutionPieces) ∉ piecesAttachmentOpen := by
  rintro ⟨⟨j, a⟩, h⟩
  change (⟨j, a.val⟩ : ResolutionPieces) = ⟨i, x⟩ at h
  have hv : (a.val : resolutionBall) = x := congrArg (fun y : ResolutionPieces => y.2) h
  exact hx (hv ▸ a.property)

/-- The original global fundamental class induces an integral local generator in each
exceptional component. No separately chosen component orientation is assumed. -/
theorem exceptionalRelativeClass_integer_local_generator
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) (x : resolutionBall) (hx : x ∉ resolutionBallRegular) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap
        (relativeLocalPairMap resolutionLocalPair x
          (by rintro ⟨a, ha⟩; exact hx (ha ▸ a.property))) (ModuleCat.of ℤ ℤ) 4
        (exceptionalRelativeClass ℤ (integralSingularHomologyModuleEquiv 4 Surface u) i)) := by
  have hx' : x ∉ Set.range resolutionLocalPair.map := by
    rintro ⟨a, ha⟩
    exact hx (ha ▸ a.property)
  let P := fun _ : TorusFixedIndex => resolutionLocalPair
  let : T1Space (Σ j, (P j).fst) := inferInstanceAs (T1Space ResolutionPieces)
  have hy := resolutionPieces_core_not_mem i x hx
  have hs := sigmaPair_point_not_mem_range P i x hx'
  have hm : resolutionPiecesPairIso.hom ≫ OpenGluing.rightRelativeLocalMap ⟨i, x⟩ hy =
      relativeLocalPairMap (TopPair.sigma P) ⟨i, x⟩ hs :=
    TopPair.hom_ext_of_fst _ rfl
  have hmap := congrArg (fun f => TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) 4) hm
  rw [TopPair.singularHomologyMap_comp resolutionPiecesPairIso.hom _ _ 4] at hmap
  have he := ConcreteCategory.congr_hom hmap
    (resolutionSigmaRelativeClass ℤ (integralSingularHomologyModuleEquiv 4 Surface u))
  change TopPair.singularHomologyMap (OpenGluing.rightRelativeLocalMap ⟨i, x⟩ hy)
      (ModuleCat.of ℤ ℤ) 4
      (TopPair.singularHomologyMap resolutionPiecesPairIso.hom (ModuleCat.of ℤ ℤ) 4
        (resolutionSigmaRelativeClass ℤ
          (integralSingularHomologyModuleEquiv 4 Surface u))) = _ at he
  rw [resolutionSigmaRelativeClass_pushforward] at he
  apply relativeModuleHomologySigmaProjection_integer_local_generator P i x 4 hx'
  erw [← he]
  exact resolutionIntegralRelativeClass_local_generator u hu ⟨i, x⟩ hy

end Smoothability.Kummer
