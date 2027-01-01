/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Topology
public import Smoothability.Topology.PuncturedTopHomology
public import Smoothability.Topology.MayerVietorisBoundary

/-! # The actual top-dimensional boundary map of the chosen connected sum -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- The chosen sum's actual Mayer--Vietoris boundary is an integral isomorphism
from top homology to the third homology of its geometric overlap. -/
theorem topBoundary_bijective :
    Function.Bijective (homologyCoverBoundary
      (isOpenEmbedding_left f hf g hg).isOpen_range
      (isOpenEmbedding_right f hf g hg).isOpen_range
      (range_left_union_range_right f hf g hg) 3) := by
  let := integralHomologyThree_punctured_subsingleton (f 0)
  let := integralHomologyThree_punctured_subsingleton (g 0)
  let := integralHomologyFour_punctured_subsingleton (f 0)
  let := integralHomologyFour_punctured_subsingleton (g 0)
  let eL := OpenGluing.leftHomeomorph (inversionGluingHomeomorph f hf g hg)
  let eR := OpenGluing.rightHomeomorph (inversionGluingHomeomorph f hf g hg)
  let : Subsingleton (integralSingularHomology 3 ↥(range (left f hf g hg))) :=
    (integralSingularHomologyHomotopyEquiv 3 eL.toHomotopyEquiv).symm.injective.subsingleton
  let : Subsingleton (integralSingularHomology 3 ↥(range (right f hf g hg))) :=
    (integralSingularHomologyHomotopyEquiv 3 eR.toHomotopyEquiv).symm.injective.subsingleton
  let : Subsingleton (integralSingularHomology 4 ↥(range (left f hf g hg))) :=
    (integralSingularHomologyHomotopyEquiv 4 eL.toHomotopyEquiv).symm.injective.subsingleton
  let : Subsingleton (integralSingularHomology 4 ↥(range (right f hf g hg))) :=
    (integralSingularHomologyHomotopyEquiv 4 eR.toHomotopyEquiv).symm.injective.subsingleton
  exact homologyCoverBoundary_bijective _ _ _ 3

/-- Top homology identified with the actual overlap homology by the original boundary map. -/
@[expose] def topBoundaryEquiv :
    integralSingularHomology 4 (ChartConnectedSum f hf g hg) ≃ₗ[ℤ]
      integralSingularHomology 3 ↥(range (left f hf g hg) ∩ range (right f hf g hg)) :=
  LinearEquiv.ofBijective _ (topBoundary_bijective f hf g hg)

@[simp]
theorem topBoundaryEquiv_apply (a : integralSingularHomology 4 (ChartConnectedSum f hf g hg)) :
    topBoundaryEquiv f hf g hg a = homologyCoverBoundary
      (isOpenEmbedding_left f hf g hg).isOpen_range
      (isOpenEmbedding_right f hf g hg).isOpen_range
      (range_left_union_range_right f hf g hg) 3 a := rfl

/-- An actual fundamental class maps to a generator of the overlap's third homology. -/
theorem topBoundary_fundamentalClass_generator
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg))
    (hu : IsFundamentalClass4 u) :
    Function.Bijective (fun z : ℤ => z • topBoundaryEquiv f hf g hg u) := by
  have hgen := absolute_generator_of_local_generators (E := Model4) 4
    (by simp [Model4]) u hu (Classical.arbitrary (ChartConnectedSum f hf g hg))
  have h := (topBoundaryEquiv f hf g hg).bijective.comp hgen
  simpa only [Function.comp_def, map_zsmul] using h

end Smoothability.ChartConnectedSum
