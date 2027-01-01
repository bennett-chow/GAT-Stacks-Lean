/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import CenterMeasures
import CartierRealization
import CoordinateDensity
import NormAtlasData
import PrimeCycle

/-! # The physical scalar equation on every proper slice

The same measure works before the scalar family is supplied. At each
proper clock, take that clock's metric as the reference and cancel the
strictly positive chart coefficient with its full factorial.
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

set_option maxHeartbeats 3000000 in
-- The canonical ratio, chosen tuple and pointwise speed share dependent stalk fibers.
/-- The local frame rule characterizes the measure without a PDE.
The original pointwise logarithmic equation supplies the measure identity
without any prior assumption on the regularity of the speed. -/
theorem scalar_frames : ScalarFrames := by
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
  obtain ⟨_, unique, slope⟩ := cartier_realization s hn i hi f hf hl hd a hg hreg E L
  have hex : Nonempty (SmoothRiemannianMetric 𝓘(ℝ, F) V) := by
    let := InnerProductSpace.rclikeToReal ℂ F
    exact Geometry.nonempty_smoothRiemannianMetric (I := 𝓘(ℝ, F)) (M := V)
  obtain ⟨h⟩ := hex
  obtain ⟨R, pos, cr, hD, hiff⟩ := ratio h
  have test := center (adapted_chart_center hD)
  have law (μ : Measure V) (hμ : volume μ) : FrameLaw r L.B E L.ℓ N L.C μ := by
    intro v ξ hξ
    have hpos (v : V) : 0 < adaptedDensity E h R v (chartAt F v v) := by
      rw [adapted_density_center]
      exact mul_pos (pos v) (klt_coefficient_pos E h v)
    have smooth (j) (y : V) (hy : r y pt ∈ L.U j) :=
      class_weight s i hi f hl (ratio_patches_of_embedding f hf) r hr hc (H j) y
        (hs j (a y) hy).2
    refine ⟨Real.log ∘ adaptedDensity E h R v,
      (class_density hD L.scale hp smooth hpos v).1, ?_, ?_⟩
    · rw [(hiff μ).mp hμ]
      exact class_log_germ E h cr pos v
    intro σ hσ
    rw [Function.comp_apply, Real.exp_log (hpos v)]
    exact (test v).2 ξ hξ σ hσ
  have compare (μ ν : Measure V) (hm : FrameLaw r L.B E L.ℓ N L.C μ)
      (hn : FrameLaw r L.B E L.ℓ N L.C ν) : μ ≤ ν := by
    apply center_measure_le μ ν E
    intro v
    obtain ⟨ξ, hξ, _⟩ := (test v).1
    obtain ⟨P, cp, pm, ep⟩ := hm v ξ hξ
    obtain ⟨Q, cq, qm, eq⟩ := hn v ξ hξ
    exact ⟨_, _, Real.continuous_exp.continuousAt.comp cp.continuousAt,
      Real.continuous_exp.continuousAt.comp cq.continuousAt, pm, qm, Real.exp_pos _,
      ((ep 1 one_ne_zero).trans (eq 1 one_ne_zero).symm).le⟩
  refine ⟨fun v => (test v).1, unique, fun ν => ⟨⟨?_, law ν⟩, ?_⟩⟩
  · intro hν
    obtain ⟨μ, hμ, _⟩ := unique
    have heq := le_antisymm (compare ν μ hν (law μ hμ)) (compare μ ν (law μ hμ) hν)
    exact heq.symm ▸ hμ
  intro hv
  refine ⟨(slope ν hv).2, ?_⟩
  intro g u measureEq
  obtain ⟨S, ps, cs, hS, iffS⟩ := ratio g
  have cen := center (adapted_chart_center hS)
  have value (v : V) (ξ : PointFiber w (r v)) (hξ : UnitCoordinate r L.B E L.ℓ w v ξ) :
      kltCoefficient E g v / (L.C * (1 / (N v).val ξ) ^ (1 / (L.ℓ : ℝ))) =
        riemannianVolumeDensity g g v / S v := by
    let : Algebra (X.presheaf.stalk (r v pt)) ℂ := (nativeDiscPointEvaluation (r v)).toAlgebra
    have e := (cen v).2 ξ hξ 1 one_ne_zero
    rw [adapted_density_center, norm_one, one_pow, one_smul] at e
    rw [← e, riemannianVolumeDensity_self]
    have hk := klt_coefficient_pos E g v
    have hs' := ps v
    field_simp
  unfold measureEq
  rw [(iffS ν).mp hv]
  constructor
  · intro hu
    apply measure_of_speed g g S u cs ps
    intro v
    obtain ⟨ξ, hξ, _⟩ := (cen v).1
    rw [hu v ξ hξ, value v ξ hξ]
  intro cu hμ v ξ hξ
  rw [value v ξ hξ]
  exact speed_of_measure g g S u cs ps cu hμ v

end MMPCheck.LocalFrame
end
