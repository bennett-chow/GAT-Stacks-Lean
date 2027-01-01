/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/-
Chapter 16. Ricci Flow Stacks Project. Lean 4.35.0-rc3.
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusBallVolumeRHB
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace RicciFlow.Geometrization.StationaryTorus
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, E3)
private local instance (Λ : TorusPeriods_FXC1) : MeasurableSpace (Tor_FXC1 Λ) := borel _
private local instance (Λ : TorusPeriods_FXC1) : BorelSpace (Tor_FXC1 Λ) := ⟨rfl⟩

/-- The Ricci tensor of the actual lattice quotient vanishes because the
covering pulls its metric back to the Euclidean one. -/
theorem ricci_flat_lattice_torus (Λ : TorusPeriods_FXC1) (y : Tor_FXC1 Λ)
    (v w : TangentSpace I3 y) : ricciTensor (torMetric_FXC1 Λ) y v w = 0 := by
  obtain ⟨x, rfl⟩ := torPi_surjective_FXC1 Λ y
  let e := (torPi_isLocalDiffeomorph_FXC1 Λ).mfderivToContinuousLinearEquiv (n := ∞)
    (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have lift (u : TangentSpace I3 (torPi_FXC1 Λ x)) :
      mfderiv I3 I3 (torPi_FXC1 Λ) x (e.symm u) = u := by
    have hcoe : (e : TangentSpace I3 x →L[ℝ] TangentSpace I3 (torPi_FXC1 Λ x)) =
        mfderiv I3 I3 (torPi_FXC1 Λ) x :=
      (torPi_isLocalDiffeomorph_FXC1 Λ).mfderivToContinuousLinearEquiv_coe
        (n := ∞) (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
    rw [← hcoe]
    exact e.apply_symm_apply u
  have h := ricciTensor_localPull (torMetric_FXC1 Λ) (torPi_FXC1 Λ)
    (torPi_isLocalDiffeomorph_FXC1 Λ) x (e.symm v) (e.symm w)
  rw [lift, lift, torMetric_localPull_FXC1] at h
  exact h.symm.trans (euclideanMetric_ricciTensor x _ _)

/-- Smaller embedded coordinate boxes exhaust the volume of a fundamental
cell. A ball covering the compact quotient supplies the matching upper
bound. This computes its actual Riemannian volume measure. -/
theorem volume_lattice_torus (Λ : TorusPeriods_FXC1) :
    (riemannianVolumeMeasure I3 (Tor_FXC1 Λ) (torMetric_FXC1 Λ) univ).toReal =
      Λ.L 0 * Λ.L 1 * Λ.L 2 := by
  let _ := torMS_FXC1 Λ
  let μ := riemannianVolumeMeasure I3 (Tor_FXC1 Λ) (torMetric_FXC1 Λ)
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let p := torPi_FXC1 Λ (0 : E3)
  apply le_antisymm
  · obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball p).mp
      (isCompact_univ.isBounded : Bornology.IsBounded (Set.univ : Set (Tor_FXC1 Λ)))
    have hrpos : 0 < r := by simpa using hr (mem_univ p)
    have hball : riemannianBallOf (torMetric_FXC1 Λ) p r = univ := by
      apply Set.eq_univ_of_forall
      intro y
      change riemannianEDistOf (torMetric_FXC1 Λ) p y < ENNReal.ofReal r
      rw [torMS_hmetric_FXC1 Λ]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (Metric.mem_ball'.mp (hr (mem_univ y)))
    have h := ballVolume_torMetric_toReal_le_total_RHB Λ p r
    change (μ (riemannianBallOf (torMetric_FXC1 Λ) p r)).toReal ≤ _ at h
    rwa [hball] at h
  · have hconv : Tendsto (fun a : ℝ => (a * Λ.L 0) * (a * Λ.L 1) * (a * Λ.L 2))
        (𝓝[<] 1) (𝓝 (Λ.L 0 * Λ.L 1 * Λ.L 2)) := by
      have h : Continuous (fun a : ℝ => (a * Λ.L 0) * (a * Λ.L 1) * (a * Λ.L 2)) := by
        fun_prop
      simpa using (h.continuousAt (x := (1 : ℝ))).continuousWithinAt.tendsto
    apply le_of_tendsto hconv
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with a ha
    let sides := fun i : Fin 3 => a * Λ.L i
    let b := sides 0 ^ 2 + sides 1 ^ 2 + sides 2 ^ 2
    have hb : 0 ≤ b := by dsimp [b]; positivity
    let r := Real.sqrt b + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hsize : b < 4 * r ^ 2 := by dsimp [r]; nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]
    have hs (i : Fin 3) : 0 ≤ sides i := mul_nonneg ha.1.le (Λ.pos i).le
    have hside := ballVolume_torMetric_ge_box_RHB Λ (0 : E3) sides hs
      (fun i => mul_lt_of_lt_one_left (Λ.pos i) ha.2) hr hsize
    have hbound : ENNReal.ofReal (sides 0 * sides 1 * sides 2) ≤ μ univ :=
      hside.trans (measure_mono (subset_univ _))
    have hreal := ENNReal.toReal_mono (measure_ne_top μ univ) hbound
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hs 0) (hs 1)) (hs 2))] at hreal

/-- Actual volume of the torus in the rescaled metric at positive time. -/
def rescaledTorusVolume (Λ : TorusPeriods_FXC1) (t : Ioi (0 : ℝ)) : ℝ :=
  (riemannianVolumeMeasure I3 (Tor_FXC1 Λ)
    (scaleMetric ((t : ℝ)⁻¹) (inv_pos.mpr t.2) (torMetric_FXC1 Λ)) univ).toReal

/-- The positive-time rescaling changes the actual Riemannian volume by
exactly the inverse three-halves power of the time. -/
theorem rescaled_volume_lattice_torus (Λ : TorusPeriods_FXC1) (t : Ioi (0 : ℝ)) :
    rescaledTorusVolume Λ t = (t : ℝ) ^ (-(3 / 2) : ℝ) * (Λ.L 0 * Λ.L 1 * Λ.L 2) := by
  have hpower : (Real.sqrt (t : ℝ)⁻¹) ^ (3 : ℕ) = (t : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ (inv_nonneg.mpr t.2.le),
      ← Real.rpow_neg_eq_inv_rpow]
    norm_num
  rw [rescaledTorusVolume, volume_scale_apply, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), finrank_euclideanSpace_fin,
    hpower, volume_lattice_torus]

/-- The torus survives on every time interval. Every rescaled slice has
positive volume, whereas their volumes tend to zero as time goes to infinity. -/
theorem flat_torus_survives_with_zero_volume_limit (Λ : TorusPeriods_FXC1) :
    Nonempty (Tor_FXC1 Λ) ∧
      (∀ D : RealTimeInterval, IsSolutionOn (SolutionOn.const (torMetric_FXC1 Λ) D)) ∧
      (∀ t : Ioi (0 : ℝ), 0 < rescaledTorusVolume Λ t) ∧
      Tendsto (rescaledTorusVolume Λ) atTop (𝓝 0) := by
  refine ⟨⟨torPi_FXC1 Λ 0⟩, fun D =>
    isSolutionOn_const_of_ricciTensor_eq_zero _ (ricci_flat_lattice_torus Λ) D, ?_, ?_⟩
  · intro t
    rw [rescaled_volume_lattice_torus]
    exact mul_pos (Real.rpow_pos_of_pos t.2 _) (mul_pos (mul_pos (Λ.pos 0) (Λ.pos 1)) (Λ.pos 2))
  · have ht : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop atTop := by
      refine tendsto_atTop.2 fun a => ?_
      let b : Ioi (0 : ℝ) := ⟨max a 1, (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right a 1)⟩
      filter_upwards [eventually_ge_atTop b] with y hy
      exact (le_max_left a 1).trans hy
    have h := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).comp ht).mul_const
      (Λ.L 0 * Λ.L 1 * Λ.L 2)
    change Tendsto (fun t => rescaledTorusVolume Λ t) atTop (𝓝 0)
    simpa only [Function.comp_apply, zero_mul, rescaled_volume_lattice_torus] using h

end RicciFlow.Geometrization.StationaryTorus

open RicciFlow.Geometrization.StationaryTorus
#print axioms ricci_flat_lattice_torus
#print axioms volume_lattice_torus
#print axioms rescaled_volume_lattice_torus
#print axioms flat_torus_survives_with_zero_volume_limit
