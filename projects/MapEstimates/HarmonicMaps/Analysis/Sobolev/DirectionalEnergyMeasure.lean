/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureDilation
import HarmonicMaps.MeasureTheory.RadialDirectionalScaling
import HarmonicMaps.Analysis.Sobolev.RadialDirectionalEnergyLimits
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Actual directional energy measures and their radial-test limits

The directional measure is constructed from the actual weak
differential, with no factor `1/2`. Its domination is a measure inequality, and
the balance uses weak limits of the actual total and directional finite measures.
The target dimension may vary. Uniform total energy is derived from weak finite
measure convergence, rather than assumed again.

Source: Chow--Jiang--Naber, corrected working Chapter4,
`p:stationary:radial_directional_limit`, working revision 2026-10-25-v52.
The open-ball application derives its Euler and virial inputs. It does not
assert existence of a directional weak limit or homogeneity on arbitrary tests.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction CompactlySupported ContDiff
  RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The finite energy measure of the actual weak derivative in a fixed direction. -/
def weakDirectionalEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (v : E) : FiniteMeasure E :=
  ⟨(volume.restrict Ω).withDensity
      (fun x => ENNReal.ofReal (‖weakDifferential hu x v‖ ^ 2)),
    isFiniteMeasure_withDensity_ofReal
      (memLp_weakDifferential_apply hu v).norm.integrable_sq.2⟩

/-- Testing the directional measure is integration against its actual squared density. -/
theorem integral_weakDirectionalEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (v : E) (f : E → ℝ) :
    (∫ x, f x ∂(weakDirectionalEnergyMeasure hu v : Measure E)) =
      ∫ x in Ω, ‖weakDifferential hu x v‖ ^ 2 * f x := by
  have hi : IntegrableOn (fun x => ‖weakDifferential hu x v‖ ^ 2) Ω :=
    (memLp_weakDifferential_apply hu v).norm.integrable_sq
  rw [weakDirectionalEnergyMeasure, FiniteMeasure.toMeasure_mk,
    integral_withDensity_eq_integral_toReal_smul₀
      hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- The total directional mass is the actual directional energy. -/
theorem weakDirectionalEnergyMeasure_real_univ
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (v : E) :
    (weakDirectionalEnergyMeasure hu v : Measure E).real univ =
      ∫ x in Ω, ‖weakDifferential hu x v‖ ^ 2 := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    integral_weakDirectionalEnergyMeasure hu v (fun _ => 1)

/-- Directional energy is dominated by the total energy times the squared direction norm. -/
theorem weakDirectionalEnergyMeasure_le_smul_weakEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (v : E) :
    (weakDirectionalEnergyMeasure hu v : Measure E) ≤
      ENNReal.ofReal (‖v‖ ^ 2) • (weakEnergyMeasure hu : Measure E) := by
  change (volume.restrict Ω).withDensity
      (fun x => ENNReal.ofReal (‖weakDifferential hu x v‖ ^ 2)) ≤
    ENNReal.ofReal (‖v‖ ^ 2) • (volume.restrict Ω).withDensity
      (fun x => ENNReal.ofReal (weakEnergyDensity hu x))
  calc
    _ ≤ (volume.restrict Ω).withDensity
        (ENNReal.ofReal (‖v‖ ^ 2) •
          fun x => ENNReal.ofReal (weakEnergyDensity hu x)) := by
      apply withDensity_mono
      apply Eventually.of_forall
      intro x
      change ENNReal.ofReal (‖weakDifferential hu x v‖ ^ 2) ≤
        ENNReal.ofReal (‖v‖ ^ 2) * ENNReal.ofReal (weakEnergyDensity hu x)
      rw [← ENNReal.ofReal_mul (sq_nonneg ‖v‖)]
      exact ENNReal.ofReal_le_ofReal
        (by simpa only [mul_comm] using norm_weakDifferential_apply_sq_le hu x v)
    _ = _ := withDensity_smul' _ _ ENNReal.ofReal_ne_top

/-- Changing representatives or weak-gradient witnesses preserves the directional measure. -/
theorem weakDirectionalEnergyMeasure_eq_of_ae_eq (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hw : ∀ a, MemW1pWitness 2 (fun x => w x a) Ω)
    (huw : u =ᵐ[volume.restrict Ω] w) (v : E) :
    weakDirectionalEnergyMeasure hu v = weakDirectionalEnergyMeasure hw v := by
  apply Subtype.ext
  apply withDensity_congr_ae
  filter_upwards [weakDifferential_ae_eq hΩ hu hw huw] with x hx
  rw [hx]

private theorem directional_limit_uniform_energy_bound
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ)) :
    ∃ Λ : ℝ, ∀ i, (∫ x in Ω, weakEnergyDensity (hus i) x) ≤ Λ := by
  have ht : Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x) atTop
      (𝓝 ((μ : Measure E).real univ)) := by
    simpa only [integral_weakEnergyMeasure, BoundedContinuousFunction.coe_one,
      Pi.one_apply, mul_one, integral_const, smul_eq_mul, weakEnergyMeasure_real_univ] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (1 : E →ᵇ ℝ)
  obtain ⟨Λ, hΛ⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  refine ⟨Λ, fun i => ?_⟩
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using hΛ _ ⟨i, rfl⟩)

private theorem directional_limit_radial_fderiv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x v : E) :
    fderiv ℝ (fun y : E => φ (‖y‖ ^ 2)) x v =
      2 * deriv φ (‖x‖ ^ 2) * inner ℝ x v := by
  have hh := ((hφ.differentiable (by simp)) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hh.fderiv
  simpa only [Function.comp_def, smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc] using he

/-- Actual total and directional weak limits satisfy the radial-test virial balance.
The targets may vary in dimension, and weak total-measure convergence already
supplies the uniform energy bound. No directional homogeneity is assumed. -/
theorem integral_radial_profile_directional_limit_eq
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ)) (v : E)
    (hν : Tendsto (fun i => weakDirectionalEnergyMeasure (hus i) v) atTop (𝓝 ν))
    (hrad : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x x‖ ^ 2)
      atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hηc : HasCompactSupport (fun x : E => φ (‖x‖ ^ 2)))
    (hηs : tsupport (fun x : E => φ (‖x‖ ^ 2)) ⊆ Ω) :
    2 * (∫ x, φ (‖x‖ ^ 2) ∂(ν : Measure E)) =
      ∫ x, φ (‖x‖ ^ 2) * ‖v‖ ^ 2 +
        inner ℝ x v * fderiv ℝ (fun y : E => φ (‖y‖ ^ 2)) x v ∂(μ : Measure E) := by
  obtain ⟨Λ, hΛ⟩ := directional_limit_uniform_energy_bound hus hμ
  have hlim : ∀ f : C_c(E, ℝ), tsupport f ⊆ Ω →
      Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * f x) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    intro f _
    simpa only [integral_weakEnergyMeasure,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
        f.toBoundedContinuousFunction
  have ht := tendsto_integral_radial_profile_directional_energy hΩ hΩb
    hus hs hΛ hlim hrad hφ hηc hηs v
  let ηc : C_c(E, ℝ) :=
    ⟨⟨fun x => φ (‖x‖ ^ 2), (hφ.comp (contDiff_norm_sq ℝ)).continuous⟩, hηc⟩
  have hηc_apply (x : E) : ηc x = φ (‖x‖ ^ 2) := rfl
  have hνt : Tendsto (fun i => 2 * ∫ x in Ω,
      φ (‖x‖ ^ 2) * ‖weakDifferential (hus i) x v‖ ^ 2) atTop
      (𝓝 (2 * ∫ x, φ (‖x‖ ^ 2) ∂(ν : Measure E))) := by
    simpa only [integral_weakDirectionalEnergyMeasure,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, hηc_apply, mul_comm] using
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν
        ηc.toBoundedContinuousFunction).const_mul 2
  calc
    _ = ∫ x, φ (‖x‖ ^ 2) * ‖v‖ ^ 2 +
        2 * deriv φ (‖x‖ ^ 2) * (inner ℝ x v) ^ 2 ∂(μ : Measure E) :=
      tendsto_nhds_unique hνt ht
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [directional_limit_radial_fderiv hφ]
      ring

end DeGiorgi

open MeasureTheory Filter Set Metric
open scoped Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace DeGiorgi

variable {d : ℕ} {R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Directional weak limits of actual stationary maps with vanishing radial
energy have the centered open-ball power law. The source is exactly B_R and
the open endpoint t=R is included; no source-boundary nullity or full directional
measure homogeneity is asserted. -/
theorem measureReal_ball_directional_energy_limit_eq
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (ball 0 R))
    (hstationary : ∀ i, IsDomainStationary (hus i))
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) atTop (𝓝 μ)) (v : E)
    (hν : Tendsto (fun i => weakDirectionalEnergyMeasure (hus i) v) atTop (𝓝 ν))
    (hrad : Tendsto (fun i => ∫ x in ball (0 : E) R,
      ‖weakDifferential (hus i) x x‖ ^ 2) atTop (𝓝 0))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htR : t ≤ R) :
    (ν : Measure E).real (ball 0 s) =
      (s / t) ^ ((d : ℝ) - 2) * (ν : Measure E).real (ball 0 t) := by
  obtain ⟨Λ, hΛ⟩ := directional_limit_uniform_energy_bound hus hμ
  have hlim : ∀ f : C_c(E, ℝ), tsupport f ⊆ ball 0 R →
      Tendsto (fun i => ∫ x in ball (0 : E) R,
        weakEnergyDensity (hus i) x * f x) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    intro f _
    simpa only [integral_weakEnergyMeasure,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
        f.toBoundedContinuousFunction
  refine MeasureTheory.measureReal_ball_eq_mul_rpow_of_local_virial
    (μ := (μ : Measure E)) (ν := (ν : Measure E))
    (α := (d : ℝ) - 2) (R := R) (v := v) ?_ ?_ hs hst htR
  · intro ψ hψ hψc hψs
    exact integral_dilation_generator_energy_limit_eq_zero_varying_target
      measurableSet_ball isBounded_ball hus hstationary hΛ hlim hrad hψ hψc hψs
  · intro φ hφ hφc hφs
    exact integral_radial_profile_directional_limit_eq
      measurableSet_ball isBounded_ball hus hstationary hμ v hν hrad hφ hφc hφs

end DeGiorgi
