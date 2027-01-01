/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineSolves
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedHeatBarrier

/-! # A genuine global heat presentation of the physical shrinking cylinder -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler
open Bamler.MetricFlow RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology NNReal Manifold ContDiff ENNReal
universe u
namespace BryantBlueprint.RoundWorldlineChart
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

/-- Comparison also permits a larger nonnegative datum, including unbounded
competitors. Only the original compact-data evolution needs an upper bound. -/
theorem heat_le_of_initial_le {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (a b : Iio (0 : ℝ)) (hab : a < b) {f ψ : RoundCylinder → ℝ}
    (hf : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ f) (hK : HasCompactSupport f)
    {v : ℝ → RoundCylinder → ℝ}
    (hv : HeatSolutionOn (fun g => ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ g) cylinderHeatOperator a b ψ v)
    (hn : ∀ t ∈ Icc (a : ℝ) b, ∀ x, 0 ≤ v t x) (hin : ∀ x, f x ≤ ψ x) :
    ∀ t ∈ Icc (a : ℝ) b, ∀ x, kernelEvolutionIn C.coordinates a f t x ≤ v t x := by
  let u := kernelEvolutionIn C.coordinates a f
  have hu := C.solves hV hI hl a b hab hf hK
  let w := fun t x => u t x - v t x
  let dw := fun t x => cylinderHeatOperator t (u t) x - cylinderHeatOperator t (v t) x
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuous hf.continuous
  have hcmp := SphericalEnd.parabolic_nonpos_of_proper_contact roundHeatBarrier
    roundHeatBarrier_smooth.continuous (fun x => by
      dsimp [roundHeatBarrier]; nlinarith [sq_nonneg x.2])
    roundHeatBarrier_proper 2 (by norm_num) w dw (hu.1.sub hv.1) (by
      refine ⟨A, ?_⟩
      intro t ht x
      apply (sub_le_self _ (hn t ht x)).trans
      apply (le_abs_self _).trans
      change |kernelEvolutionIn C.coordinates a f t x| ≤ A
      unfold kernelEvolutionIn
      rw [dite_eq_left (show t ∈ Iio (0 : ℝ) ∧ (a : ℝ) ≤ t from ⟨ht.2.trans_lt b.2, ht.1⟩)]
      rw [← Real.norm_eq_abs]
      have := ((V.flow.restrict C.negative_subset).kernelProbability a ⟨t, ht.2.trans_lt b.2⟩
        ht.1 (C.coordinates ⟨t, ht.2.trans_lt b.2⟩ x)).property
      simpa using norm_integral_le_of_norm_le_const
        (μ := ((V.flow.restrict C.negative_subset).kernel
        a ⟨t, ht.2.trans_lt b.2⟩ ht.1) (C.coordinates ⟨t, ht.2.trans_lt b.2⟩ x))
        (Eventually.of_forall fun y => hA ((C.coordinates a).symm y)))
    (fun t ht x => ((hu.2.2 t ht).2 x).sub ((hv.2.2 t ht).2 x))
    (fun x => by simpa only [w, u, hu.2.1 x, hv.2.1 x] using sub_nonpos.mpr (hin x)) (by
      intro t ht x c hc hmax
      let G := cylinderSliceMetric ⟨t, ht.2.trans_lt b.2⟩
      have hs : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ (w t) := (hu.2.2 t ht).1.sub (hv.2.2 t ht).1
      have hχ := roundHeatBarrier_smooth
      have hχc : ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ (fun y => c * roundHeatBarrier y) :=
        contMDiff_const.mul hχ
      have hmax' := RicciFlow.Analysis.Elliptic.laplacian_nonpos_of_max_at G
        ((hs.sub hχc) x) hmax
      rw [laplacian_sub_at_of_contMDiffAt (LeviCivita G) G (hs x) (hχc x)] at hmax'
      have hsm := laplacian_smul_at (LeviCivita G) G c
        (Eventually.of_forall (hχ.mdifferentiable (by simp)))
        ((gradientFun_contMDiffAt G (hχ x)).mdifferentiableAt (by simp))
      change laplacian (LeviCivita G) G (fun y => c * roundHeatBarrier y) x =
        c * laplacian (LeviCivita G) G roundHeatBarrier x at hsm
      have hΔ := cylinderHeatOperator_barrier (ht.2.trans_lt b.2) x
      rw [cylinderHeatOperator, dite_eq_left (ht.2.trans_lt b.2)] at hΔ
      change laplacian (LeviCivita G) G roundHeatBarrier x = 2 at hΔ
      rw [hsm, hΔ] at hmax'
      have hsub := laplacian_sub_at_of_contMDiffAt (LeviCivita G) G
        ((hu.2.2 t ht).1 x) ((hv.2.2 t ht).1 x)
      change laplacian (LeviCivita G) G (w t) x = _ at hsub
      rw [hsub] at hmax'
      simp only [dw, cylinderHeatOperator, dite_eq_left (ht.2.trans_lt b.2)]
      exact (sub_nonpos.mp hmax').trans (le_mul_of_one_le_right (by positivity)
        (by dsimp [roundHeatBarrier]; nlinarith only [sq_nonneg x.2])))
  exact fun t ht x => sub_nonpos.mp (hcmp t ht x)

/-- The original kernels in the synchronized marking give the minimal nonnegative
heat evolution on each compact negative-time slab of the complete cylinder. -/
theorem geometricPresentation {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (hi : V.flow.IsIntrinsic) : IsGeometricPresentation C.coordinates cylinderSliceEDist
      (fun f => ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ f) cylinderHeatOperator := by
  refine ⟨C.coordinate_distance hi, fun a b hab _ _ hf hK _ => C.solves hV hI hl a b hab hf hK, ?_⟩
  intro a b hab _ f hf hK _ v hv hn
  exact C.heat_le_of_initial_le hV hI hl a b hab hf hK hv hn (fun _ => le_rfl)

end BryantBlueprint.RoundWorldlineChart
