/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import FrameInputs
import PrimeCycle

/-! # The same frame norm supplies both the volume and its curvature -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem continuous_weight {Y β : Type*} [TopologicalSpace Y]
    [Fintype β] [DecidableEq β] {w : Y → β → ℂ} {y : Y} {p : Y → ℝ}
    (hw : RatioPatches w) (hp : AmbientSmoothGerm w y p) : ContinuousAt p y := by
  obtain ⟨m, C, P, hC, hP, he⟩ := hp
  have hc : ContinuousAt C y := by
    refine continuousAt_pi.mpr fun k => ?_
    obtain ⟨b, hb, G, hG, hg⟩ := hC.1 k
    exact (hG.continuousAt.comp (f := fun t => affineRatios b (w t))
      (ratio_continuousAt hw hb)).congr (EventuallyEq.symm hg)
  exact (hP.self_of_nhds.continuousAt.comp hc).congr he

/-- Use the given ambient germs for curvature. A measure identity at a
single time is never differentiated. In particular the scale is unchanged. -/
theorem cartier_realization : CartierRealization := by
  intro X _ _ s hn n i _ hi
  let := ordinaryTopology s
  let : Algebra ℂ X.functionField := modelScalars s
  intro f hf hl F V _ _ _ _ _ _ _ _ hd a hg hreg E κ L
  let : MeasurableSpace V := borel V
  intro H r volume
  have : IsProper (projectiveBase n) := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hi]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace s
  let v := fun x => (L.ℓ : ℤ) * L.D x
  have hs := metric_weights_eq s v L.U L.d L.norm
  obtain ⟨ht, hp⟩ := weights_of_norms hn v (Subtype.val : OverPoint s → _)
    L.U L.d L.nz L.ord H L.norm hs
  have hu := principal_units hn L.U L.d L.nz v L.ord
  have ho (j) (x : X) (hx : x ∈ L.U j) : Scheme.ord (L.d j) x = (L.ℓ : ℤ) * L.D x := by
    by_cases hc : Order.coheight x = 1
    · exact L.ord j x hx hc
    rw [Scheme.ord_eq_zero_of_coheight_neq_one hc, weil_off_prime L.canonical.1 hc, mul_zero]
  have he (j) : H j ∘ Subtype.val = fun y : OverPoint s => cartierNormValue (L.norm y) (L.d j) := by
    funext y
    change metricWeights s v L.d L.norm j y.val = _
    unfold metricWeights
    rw [dite_eq_left y.property]
  have hsm (j) (y : OverPoint s) (hy : y.val pt ∈ L.U j) :
      AmbientSmoothGerm (fun t => (f t).rep) y (H j ∘ Subtype.val) := by
    rw [he]
    exact L.smooth j y hy
  have hr (x : V) : r x ≫ s = 𝟙 _ := (a x).property
  have hc := native_disc_marking_pointcompatible n i F r
    (analytic_immersion s i hi f hf hl a hg)
  have hj := native_disc_marking_pointstalkjets s F r hr hc.1
  refine ⟨ht, regular_volume_unique s hn i hi r hr hreg hd hc hj f hf hl
    L.U L.d L.cover L.nz hu H ht hp hsm L.ℓ L.pos L.D ho L.B L.canonical E L.C L.scale, ?_⟩
  intro μ hμ
  refine ⟨?_, analytic_volume_slope s hn i hi r hr hreg hd hc f hf hl L.U L.d L.cover L.nz
    hu H ht hp hsm L.ℓ L.pos L.D ho L.B L.canonical E L.C L.scale μ hμ⟩
  have hcont (j) (y : OverPoint s) (hy : y.val pt ∈ L.U j) : ContinuousAt (H j ∘ Subtype.val) y :=
    continuous_weight (ratio_patches_of_embedding f hf) (hsm j y hy)
  exact ⟨⟨L.B, L.D, L.canonical, L.ℓ, L.pos, L.U, L.d, L.cover, L.nz, L.ord, H, L.norm, hs,
      hcont, analytic_label_continuous (fun y => (f y).rep_nonzero) hg, hreg,
      (rational_frame s (Module.finrank ℂ F) hd).1, hc, hj, L.C, L.scale, hμ⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl⟩

end MMPCheck.Projective
end
