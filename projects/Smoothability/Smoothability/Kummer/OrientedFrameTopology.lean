/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.OrientedFrame
public import Smoothability.Kummer.Compact
public import Smoothability.Topology.CompactFiberBundleEquiv
public import Smoothability.Topology.OrientedMetricFrame
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
public import TauCeti.Topology.FiberBundle.Separation

/-! # The actual Kummer orthogonal bundle is its intrinsic oriented metric frame space -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "SOFour" => TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

/-- All oriented metric frames of the original tangent bundle, with its intrinsic topology. -/
abbrev SurfaceOrientedMetricFrame :=
  OrientedMetricFrame (ℂ × ℂ) (TangentSpace IC (M := Surface)) (realCliffordForm 4 0)
    (fun x => (surfaceTangentComplexInvariantMetric.inner x).toBilinForm.toQuadraticMap)
    (Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))) surfaceTangentFrameOrientation

/-- The constructed SO(4) bundle parametrizes exactly all intrinsic oriented metric frames. -/
@[expose] def surfaceOrientedFrameEquiv :
    surfaceSpecialOrthogonalBundleCore.TotalSpace ≃ SurfaceOrientedMetricFrame where
  toFun p := ⟨p.proj, surfaceOrthogonalBundleFrame p,
    surfaceOrthogonalBundleFrame_orientation p⟩
  invFun f := ⟨f.proj, (surfaceOrientedFrameFiberEquiv f.proj).symm
    ⟨f.frame, f.map_orientation⟩⟩
  left_inv p := by
    cases p with
    | mk x g =>
      apply congrArg (TotalSpace.mk x)
      apply (surfaceOrientedFrameFiberEquiv x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (surfaceOrientedFrameFiberEquiv_apply x g).symm
  right_inv f := by
    cases f with
    | mk x f hf =>
      have he := congrArg Subtype.val
        ((surfaceOrientedFrameFiberEquiv x).apply_symm_apply ⟨f, hf⟩)
      rw [surfaceOrientedFrameFiberEquiv_apply] at he
      exact OrientedMetricFrame.ext rfl (heq_of_eq he)

/-- The identification retains the original surface point. -/
theorem surfaceOrientedFrameEquiv_proj (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    (surfaceOrientedFrameEquiv p).proj = p.proj := rfl

/-- The identification retains the actual isometric tangent frame. -/
theorem surfaceOrientedFrameEquiv_frame (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    (surfaceOrientedFrameEquiv p).frame = surfaceOrthogonalBundleFrame p := rfl

/-- The identification is continuous for evaluations in the original tangent total space. -/
theorem surfaceOrientedFrameEquiv_continuous : Continuous surfaceOrientedFrameEquiv := by
  apply (OrientedMetricFrame.continuous_iff _).mpr
  refine ⟨surfaceSpecialOrthogonalBundleCore.continuous_proj, ?_⟩
  intro v
  exact surfaceOrthogonalBundleFrame_continuous.comp
    (continuous_id.prodMk (continuous_const (y := v)))

/-- The constructed orthogonal bundle is compact over the actual compact Kummer surface. -/
instance surfaceSpecialOrthogonalBundleCore_compactSpace :
    CompactSpace surfaceSpecialOrthogonalBundleCore.TotalSpace :=
  compactSpace_bundle_totalSpace

/-- The constructed bundle and all intrinsic oriented metric tangent frames are homeomorphic. -/
@[expose] def surfaceOrientedFrameHomeomorph :
    surfaceSpecialOrthogonalBundleCore.TotalSpace ≃ₜ SurfaceOrientedMetricFrame :=
  homeomorphOfCompactFiberBundleEquiv surfaceOrientedFrameEquiv
    surfaceOrientedFrameEquiv_continuous
    ⟨fun f => f.proj, OrientedMetricFrame.continuous_proj⟩ surfaceOrientedFrameEquiv_proj

/-- The intrinsic frame-space homeomorphism has the original base point and tangent action. -/
theorem surfaceOrientedFrameHomeomorph_apply
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    surfaceOrientedFrameHomeomorph p = surfaceOrientedFrameEquiv p := rfl

/-- Joint evaluation is continuous on the entire intrinsic oriented frame space. -/
theorem surfaceOrientedMetricFrame_continuous_eval :
    Continuous (fun p : SurfaceOrientedMetricFrame × (Fin 4 → ℝ) =>
      (⟨p.1.proj, p.1.frame p.2⟩ : TangentBundle IC Surface)) := by
  have hc := surfaceOrthogonalBundleFrame_continuous.comp
    (surfaceOrientedFrameHomeomorph.symm.continuous.prodMap continuous_id)
  apply hc.congr
  intro p
  have he := surfaceOrientedFrameHomeomorph.apply_symm_apply p.1
  exact congrArg (fun f : SurfaceOrientedMetricFrame =>
    (⟨f.proj, f.frame p.2⟩ : TangentBundle IC Surface)) he

end Smoothability.Kummer
