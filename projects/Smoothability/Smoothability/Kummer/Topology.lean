/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Compact
public import Smoothability.Kummer.ExceptionalProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.Sigma

/-! # The compact topological four-manifold and its sixteen exceptional fibres -/

public section
noncomputable section

open Set Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The actual gluing has local complex two-space charts, as a topological manifold. -/
instance surface_complex_chartedSpace : ChartedSpace (ℂ × ℂ) Surface := inferInstance

/-- The same actual gluing has local charts in the common real four-space model. -/
instance surface_real_chartedSpace : ChartedSpace Model4 Surface :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph resolutionModelEquiv.toHomeomorph

instance surface_secondCountableTopology : SecondCountableTopology Surface := inferInstance

/-- The entire local exceptional fibre lies inside the bounded resolution. -/
@[expose] def exceptionalBallInclusion : C(ExceptionalFibre, resolutionBall) where
  toFun x := ⟨x.1, by
    change antipodalNorm (antipodalResolutionMap x.1) < 1 / 4
    rw [(antipodalResolutionMap_eq_vertex_iff x.1).mpr x.property, antipodalNorm_vertex]
    norm_num⟩
  continuous_toFun := by fun_prop

/-- Inclusion of the `i`th actual exceptional sphere in the global replacement. -/
@[expose] def exceptionalInclusion (i : TorusFixedIndex) : C(ExceptionalFibre, Surface) where
  toFun x := OpenGluing.right kummerGluing ⟨i, exceptionalBallInclusion x⟩
  continuous_toFun := (OpenGluing.right kummerGluing).continuous.comp
    (continuous_sigmaMk.comp exceptionalBallInclusion.continuous)

theorem exceptionalInclusion_injective (i : TorusFixedIndex) :
    Function.Injective (exceptionalInclusion i) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun p : ResolutionPieces => p.2.1)
    ((OpenGluing.isOpenEmbedding_right kummerGluing).injective h)

theorem isClosedEmbedding_exceptionalInclusion (i : TorusFixedIndex) :
    IsClosedEmbedding (exceptionalInclusion i) :=
  (exceptionalInclusion i).continuous.isClosedEmbedding (exceptionalInclusion_injective i)

@[simp]
theorem blowdown_exceptionalInclusion (i : TorusFixedIndex) (x : ExceptionalFibre) :
    blowdown (exceptionalInclusion i x) = torusSingularPoint i := by
  rw [show exceptionalInclusion i x =
    OpenGluing.right kummerGluing ⟨i, exceptionalBallInclusion x⟩ from rfl, blowdown_right]
  change localTorusQuotientMap i (antipodalResolutionMap x.1) = _
  rw [(antipodalResolutionMap_eq_vertex_iff x.1).mpr x.property, localTorusQuotientMap_vertex]

/-- The included exceptional sphere is the entire fibre of the global blowdown. -/
theorem range_exceptionalInclusion (i : TorusFixedIndex) :
    range (exceptionalInclusion i) = blowdown ⁻¹' {torusSingularPoint i} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact blowdown_exceptionalInclusion i y
  · intro hx
    have hcover : x ∈ range (OpenGluing.left kummerGluing) ∪
        range (OpenGluing.right kummerGluing) := by
      rw [OpenGluing.range_left_union_range_right]
      trivial
    rcases hcover with ⟨y, rfl⟩ | ⟨⟨j, p⟩, rfl⟩
    · have he : freeTorusQuotientInclusion y = torusSingularPoint i := by
        simpa only [mem_preimage, mem_singleton_iff, blowdown_left] using hx
      exact (freeTorusQuotientInclusion_not_singular y ⟨i, he.symm⟩).elim
    · have he : localTorusQuotientMap j (antipodalResolutionMap p.1) =
          localTorusQuotientMap i antipodalVertex := by
        rw [localTorusQuotientMap_vertex]
        simpa only [mem_preimage, mem_singleton_iff, blowdown_right,
          resolutionPiecesMap, ContinuousMap.coe_mk] using hx
      obtain ⟨hij, hp⟩ := (localTorusQuotientMap_eq_iff j i p.property
        antipodalVertex_mem_singularModelBall).mp he
      subst j
      exact ⟨⟨p.1, (antipodalResolutionMap_eq_vertex_iff p.1).mp hp⟩, rfl⟩

/-- Each global exceptional fibre has the actual topology of the local projective line. -/
@[expose] def exceptionalFibreHomeomorph (i : TorusFixedIndex) :
    ProjectiveLine ≃ₜ ↥(blowdown ⁻¹' {torusSingularPoint i}) :=
  exceptionalProjectiveLineHomeomorph.symm.trans
    ((isClosedEmbedding_exceptionalInclusion i).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_exceptionalInclusion i)))

/-- There is an actual point on the resolved compact carrier. -/
instance surface_nonempty : Nonempty Surface := by
  let x : ExceptionalFibre := ⟨OpenGluing.left resolutionTransition (0, 0), by simp⟩
  exact ⟨exceptionalInclusion ((0, 0), (0, 0)) x⟩

/-- The global blowdown is proper, including all sixteen exceptional fibres. -/
theorem isProperMap_blowdown : IsProperMap blowdown := blowdown.continuous.isProperMap

end Smoothability.Kummer
