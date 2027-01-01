/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import CoordinateDensity
import NormAtlasData
import PrimeCycle

/-! # Compare a prescribed physical volume with the original frame measure

The tensor is constructed before the flow and measure are supplied. Use
the scalar equation at only one interior time to obtain a continuous
density over the same metric as the independent canonical ratio.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open MeasureTheory TensorProduct
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.LocalFrame
open MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

set_option maxHeartbeats 2600000 in
-- The chart and measure identities involve two ratios over one manifold and the actual fibers.
/-- The unit vector and both directions of the original frame law, without
a dense-set comparison or a prior identification of the adapted volume. -/
theorem physical_volume : PhysicalVolume := by
  intro X _ _ s hn n i _ hi
  let := ordinaryTopology s
  let : Algebra ℂ X.functionField := modelScalars s
  intro f hf hl F V _ _ _ _ _ _ _ _ hd a hg hreg E κ L
  let : MeasurableSpace V := borel V
  intro w N H r volume
  have : IsProper (projectiveBase n) := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hi]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace s
  have hr (x : V) : r x ≫ s = 𝟙 _ := (a x).property
  have hc := native_disc_marking_pointcompatible n i F r
    (analytic_immersion s i hi f hf hl a hg)
  have hj := native_disc_marking_pointstalkjets s F r hr hc.1
  obtain ⟨ht, hs⟩ := norm_atlas_data s f hn w L.U L.d L.nz L.ord L.norm L.smooth
  have tw : WeightTransitions r L.U L.d H := fun j k v => ht j k (a v)
  have hp (j) (v : V) (hv : r v pt ∈ L.U j) : 0 < H j (r v) := (hs j (a v) hv).1
  have sq : FrameSquares w r L.U L.d H N := fun j v => metric_weights_eq s w L.U L.d L.norm j (a v)
  have ho (j) (x : X) (hx : x ∈ L.U j) : Scheme.ord (L.d j) x = (L.ℓ : ℤ) * L.D x := by
    by_cases h : Order.coheight x = 1
    · exact L.ord j x hx h
    rw [Scheme.ord_eq_zero_of_coheight_neq_one h, weil_off_prime L.canonical.1 h, mul_zero]
  have hu := principal_units hn L.U L.d L.nz w L.ord
  have dim := (rational_frame s (Module.finrank ℂ F) hd).1
  have ratio (h : SmoothRiemannianMetric 𝓘(ℝ, F) V) :=
    canonical_ratio s hn i hi f hl hf L.U L.d L.cover L.nz hu H hs
      L.ℓ L.pos L.D ho r hr hreg dim hc hj E L.scale h L.B L.canonical tw
  have center {D : V → ℝ} := coordinate_density (E := E) s hn hr hreg dim hj N L.pos
    L.nz L.ord sq hp (Q := L.B) (C := L.C) (D := D)
  constructor
  · have hex : Nonempty (SmoothRiemannianMetric 𝓘(ℝ, F) V) := by
      let := InnerProductSpace.rclikeToReal ℂ F
      exact Geometry.nonempty_smoothRiemannianMetric (I := 𝓘(ℝ, F)) (M := V)
    obtain ⟨h⟩ := hex
    obtain ⟨_, _, _, hD, _⟩ := ratio h
    exact fun v => (center (adapted_chart_center hD) v).1
  intro ν g φ T τ hτ hφ he
  obtain ⟨R, pos, cr, hD, hiff⟩ := ratio (g τ)
  have test := center (adapted_chart_center hD)
  have hpos (v : V) : 0 < adaptedDensity E (g τ) R v (chartAt F v v) := by
    rw [adapted_density_center]
    exact mul_pos (pos v) (klt_coefficient_pos E (g τ) v)
  constructor
  · intro law
    obtain ⟨S, cs, ps, hν⟩ := curve_measure_ratio g ν φ hτ hφ he
    apply (hiff ν).mpr
    have equal : S = R := by
      funext v
      obtain ⟨ξ, hξ, _⟩ := (test v).1
      obtain ⟨P, hP, germ, hval⟩ := law v ξ hξ
      rw [hν] at germ
      have heq := (log_density_germ E (g τ) cs v P hP germ).self_of_nhds
      change P (chartAt F v v) = Real.log (adaptedDensity E (g τ) S v (chartAt F v v)) at heq
      have hcen := (hval 1 one_ne_zero).trans ((test v).2 ξ hξ 1 one_ne_zero).symm
      rw [heq, adapted_density_center,
        Real.exp_log (mul_pos (ps v) (klt_coefficient_pos E (g τ) v)),
        adapted_density_center] at hcen
      exact mul_right_cancel₀ (klt_coefficient_pos E (g τ) v).ne' hcen
    exact equal ▸ hν
  intro hν v ξ hξ
  have smooth (j) (y : V) (hy : r y pt ∈ L.U j) :=
    class_weight s i hi f hl (ratio_patches_of_embedding f hf) r hr hc (H j) y
      (hs j (a y) hy).2
  refine ⟨Real.log ∘ adaptedDensity E (g τ) R v,
    (class_density hD L.scale hp smooth hpos v).1, ?_, ?_⟩
  · rw [(hiff ν).mp hν]
    exact class_log_germ E (g τ) cr pos v
  intro σ hσ
  rw [Function.comp_apply, Real.exp_log (hpos v)]
  exact (test v).2 ξ hξ σ hσ

end MMPCheck.LocalFrame
end
