/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import MeasureInputs
import TransportedFrame

/-! # Identify the given measure before changing the rational frame

Apply the original ratio theorem to the original canonical divisor.
Use the regular test for the measure in its own Cartier cover. Only
then change the rational basis for comparison with another model.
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

set_option maxHeartbeats 2200000 in
-- Both the canonical divisor and the prescribed norm depend on the initial field action.
/-- This construction uses the actual norm and measure on the supplied
labels. The only correction in the Cartier equations is the determinant
of the change of basis raised to the given Cartier index. -/
theorem measure_to_model : MeasureToModel := by
  intro X Y _ _ _ _ _ s _ _ F V _ _ _ _ _ _ _ _
  let : Algebra ℂ X.functionField := modelScalars s
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro e Q B D ℓ κ U d cover H norm a E C μ h n i
    hn he hD hℓ hd ho hnrm cH ca reg dim hc jets hC hμ
  let r := fun v => (a v).val
  let k := fun x => (cover x).choose
  have hk (x) : x ∈ (U ∘ k) x := (cover x).choose_spec
  let M := fun x : X => (ℓ : ℤ) * D x
  have ht := principal_units hn U d hd M ho
  obtain ⟨hw, hp⟩ := weights_of_norms hn M Subtype.val U d hd ho H norm hnrm
  have tr : WeightTransitions r U d H := fun j l v => hw j l (a v)
  have pos (j v) (hj : r v pt ∈ U j) : 0 < H j (r v) := hp j (a v) hj
  let z := fun v => r v pt
  obtain ⟨R, hR⟩ := klt_ratio i s hn r (fun v => (a v).property) reg dim hc jets E ℓ
    (U ∘ k) (d ∘ k) (H ∘ k) hC h (fun x => ⟨hk x, hd _⟩)
    (fun j x hj => ht (k j) (k x) x hj (hk x)) (fun v => pos _ v (hk _)) B
    (fun j v hj => tr (k j) (k (z v)) v hj (hk _)) (by
      intro x hx A δ
      obtain ⟨g, hg, gen, val⟩ := hD.2 x hx
      refine ⟨g, hg, ?_, ?_⟩
      · exact (top_differential_image s (RingEquiv.refl X.functionField)
          (fun _ => rfl) B x).symm.trans gen
      rw [← val, Function.comp_apply, ho (k x) x (hk x) hx]
      simp)
  have pp (j v) (hj : r v pt ∈ (U ∘ k) j) : 0 < (H ∘ k) j (r v) := pos _ v hj
  have hden : HasAdaptedChartDensity r B E ℓ (U ∘ k) (d ∘ k) (H ∘ k) C
      (adaptedDensity E h R) :=
    density_from_ratio (fun x : X => x) (U ∘ k) (fun x => ⟨hk x, le_rfl⟩) hc.1 hℓ pp hR
  have cR : Continuous R := by
    apply continuous_ratio hden
    intro j v hj
    have hv := mem_chart_source F v
    let b := chartAt F v
    refine ⟨pp j v hj, ContinuousAt.comp ?_ (b.continuousAt_symm (b.map_source hv))⟩
    rw [b.left_inv hv]
    exact (cH (k j) (a v) hj).comp ca.continuousAt
  have hcan : IsCanonicalVolume r B E ℓ (U ∘ k) (d ∘ k) (H ∘ k) C μ := by
    rw [← hermitian_volume_eq r B E ℓ C hc.1.1.1 tr k hk (S := H) (fun _ _ _ => rfl)]
    exact hμ
  have same := (canonical_measure_iff hc.1 hR cR hℓ hk pp μ).mp hcan
  obtain ⟨B', hB⟩ := frame_pullback e he Q
  let t := B.det B'
  have hne : t ≠ 0 := (B.isUnit_det B').ne_zero
  let b := RingEquiv.refl X.functionField
  have hord := ((frame_order_iff s b (fun _ => rfl) B hn D).mp hD).2
  have shift (x : X) (hx : Order.coheight x = 1) :
      frameOrder b B' x = Scheme.ord t x + D x := by
    rw [frame_order_change_at s b (fun _ => rfl) B B' x hx (hn x), ← hord x hx]
    rfl
  have hloc (x : X) : LocalEquation (fun y => (ℓ : ℤ) * frameOrder b B' y)
      x (t ^ ℓ * d (k x)) := by
    refine ⟨mul_ne_zero (pow_ne_zero ℓ hne) (hd _), U (k x), hk x, ?_⟩
    intro y hy hy'
    rw [ord_principal_multiple y hy' hne (hd _) ℓ, ho _ _ hy hy']
    simp only [shift y hy', mul_add]
  let A : AdaptedModel e Q a E h R := {
    B := B'
    frame := hB
    ℓ := ℓ
    pos := hℓ
    U := U ∘ k
    mem := hk
    d := fun x => t ^ ℓ * d (k x)
    eqn := hloc
    S := H ∘ k
    C := C
    scale := hC
    weight := fun x => hp _ x (hk _)
    cont := fun x => cH _ x (hk _)
    ratio := (klt_ratio_change r B B' E ℓ (U ∘ k) (d ∘ k) (H ∘ k) C h R).mpr hR
  }
  refine ⟨R, A, cR, same, rfl, rfl, rfl, fun _ => rfl, fun x hx => ?_⟩
  rw [← hB.order]
  exact shift x hx

end MMPCheck.Projective
end
