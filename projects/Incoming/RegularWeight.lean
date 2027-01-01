/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import RegularInputs
import ModelOnOpen
import AmpleStalks
import AmpleChange
import CommonWeight

/-! # The determinant comparison from the original regular-locus measures -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory DifferentialGeometry.Integral.Measure
open private canonical_pullback from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
open private generic_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField

set_option maxHeartbeats 3200000 in
-- Keep the separate dependent Cartier presentations through both changes of reference.
/-- Derive the two pulled densities and the lower bound for every
positive continuous pair representing those same measures. -/
theorem regular_weight : RegularWeight := by
  intro X Z Y _ _ _ _ _ _ _ _ p r s t u _ _ _ hp hr i j l iX iZ iY _ _ _ hi hj hl
    small hy hx hz
  let := ordinaryTopology s
  let := ordinaryTopology t
  let : Algebra ℂ X.functionField := modelScalars s
  let : Algebra ℂ Z.functionField := modelScalars t
  let : Algebra ℂ Y.functionField := modelScalars u
  intro O hO hX hZ F _ _ _ U V N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let : MeasurableSpace U := borel U
  let : MeasurableSpace V := borel V
  let : MeasurableSpace N := borel N
  let : BorelSpace U := ⟨rfl⟩
  let : BorelSpace V := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  intro a b E μ ν κ ι A B ample j₁ j₂ h₁ h₂ labels inside hU hV h
  obtain ⟨e, he⟩ := canonical_pullback p O hO hX
  obtain ⟨f, hf⟩ := canonical_pullback r O hO hZ
  have onto : Function.Surjective p := fun y =>
    (genericPoint_specializes y).mem_closed p.isClosedMap.isClosed_range
      ⟨_, (generic_transport p O).1⟩
  have ec (z : ℂ) : e (algebraMap ℂ Y.functionField z) = algebraMap ℂ X.functionField z := by
    have h₀ := field_pullback_constants p u e he z
    rw [hp] at h₀
    exact h₀
  have fc (z : ℂ) : f (algebraMap ℂ Y.functionField z) = algebraMap ℂ Z.functionField z := by
    have h₀ := field_pullback_constants r u f hf z
    rw [hr] at h₀
    exact h₀
  have back (z : ℂ) : e.symm (algebraMap ℂ X.functionField z) = algebraMap ℂ Y.functionField z :=
    e.symm_apply_eq.mpr (ec z).symm
  obtain ⟨Q, _⟩ := frame_pullback e.symm back A.B
  obtain ⟨m, I, cm, mvol, shift⟩ :=
    model_on_open iX e Q a E μ hU hx ec A j₁ h₁ h
  obtain ⟨q, J, cq, qvol, _⟩ :=
    model_on_open iZ f Q b E ν hV hz fc B j₂ h₂ h
  have pm (x) := (I.ratio x).1
  have pq (x) := (J.ratio x).1
  refine ⟨⟨m, q, cm, pm, mvol, cq, pq, qvol⟩, ?_⟩
  intro R cr pr mr
  have ha := relative_ample_change (A.B.isUnit_det I.B).ne_zero shift ample
  have gen := ample_to_stalks p _ _ hx (fun _ _ => rfl) ha I.ℓ I.pos
  have eq := unique_weight h R m cr cm pr pm (mr.symm.trans mvol)
  rw [eq]
  exact common_adapted_weight p r s t u hp hr iX iZ iY hi hj hl e f he hf onto
    small hy hx hz O Q (a ∘ j₁) (b ∘ j₂) E h m q I J (A.labels.comp h₁.1.continuous)
    labels inside (fun x => gen (x.val pt)) cq (ν.comap j₂) qvol

end MMPCheck.Projective
end
