/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import PresentedInputs
import MeasureToModel
import AmpleStalks
import AmpleChange
import CommonWeight

/-! # Common-open volume comparison for a negative contraction

Recover both field maps from the same isomorphism open. Descend the
incoming rational frame to select a single frame on the target field.
The two original divisors may be unrelated as chosen representatives.
-/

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
-- The two canonical measures use different ambient spaces and Cartier covers.
/-- The logarithmic lower bound on every smooth comparison label.
No auxiliary generators, target divisor, Jacobian identity or volume
bounds are supplied by the caller. -/
theorem presented_weight : PresentedWeight := by
  intro X Z Y _ _ _ _ _ _ _ _ p r s t u _ _ _ hp hr i j l iX iZ iY _ _ _ hi hj hl
    small hy hx hz
  let := ordinaryTopology s
  let := ordinaryTopology t
  let : Algebra ℂ X.functionField := modelScalars s
  let : Algebra ℂ Z.functionField := modelScalars t
  let : Algebra ℂ Y.functionField := modelScalars u
  intro O hO hX hZ F V _ _ _ _ _ _ _ _
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro a b E h R μ κ ι A B labels inside ample cr pr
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
  obtain ⟨m, I, cm, mvol, _, _, _, _, shift⟩ :=
    measure_to_model s e Q A.B A.D A.ℓ A.U A.d A.cover A.H A.norm a E A.C
      (adaptedVolume h R) h iX hx ec A.canonical A.pos A.nz A.ord A.squares A.cont
      A.labels A.reg A.dim A.compat A.jets A.scale A.volume
  obtain ⟨q, J, cq, qvol, _⟩ :=
    measure_to_model t f Q B.B B.D B.ℓ B.U B.d B.cover B.H B.norm b E B.C μ h iZ hz fc
      B.canonical B.pos B.nz B.ord B.squares B.cont B.labels B.reg B.dim B.compat B.jets
      B.scale B.volume
  have ha := relative_ample_change (A.B.isUnit_det I.B).ne_zero shift ample
  have gen := ample_to_stalks p _ _ hx (fun _ _ => rfl) ha I.ℓ I.pos
  have eq := unique_weight h R m cr cm pr (fun v => (I.ratio v).1) mvol
  have bound := common_adapted_weight p r s t u hp hr iX iZ iY hi hj hl e f he hf onto
    small hy hx hz O Q a b E h m q I J A.labels labels inside (fun x => gen (x.val pt))
    cq μ qvol
  rw [eq]
  exact bound

end MMPCheck.Projective
end
