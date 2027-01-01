/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import HarmonicMaps.MeasureTheory.CompatibleLocalMeasures

import HarmonicMaps.Analysis.Sobolev.BlowupBounds

/-!
# Interior compatibility of actual local energy measures

Weak energy-measure limits on nested domains agree on compact continuous tests
supported in the smaller open domain. This avoids any boundary-null assumption.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Energy measures from different local witnesses agree on tests supported
in the smaller open domain. -/
theorem integral_weakEnergyMeasure_eq_of_ae_eq
    {U V : Set E} (hU : IsOpen U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) U)
    {v : E → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) V)
    (huv : u =ᵐ[volume.restrict U] v)
    (φ : E → ℝ) (hφ : tsupport φ ⊆ U) :
    (∫ x, φ x ∂(weakEnergyMeasure hu : Measure E)) =
      ∫ x, φ x ∂(weakEnergyMeasure hv : Measure E) := by
  have he := weakEnergyDensity_ae_eq hU hu
    (fun a => (hv a).restrict hU hUV) huv
  rw [weakEnergyDensity_restrict] at he
  rw [integral_weakEnergyMeasure, integral_weakEnergyMeasure]
  calc
    _ = ∫ x in U, weakEnergyDensity hv x * φ x := by
      apply integral_congr_ae
      exact he.mono fun x hx => by dsimp only; rw [hx]
    _ = ∫ x in V, weakEnergyDensity hv x * φ x := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hUV
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hφ h)), mul_zero]

/-- Energy measures from different local witnesses agree on tests supported
in the smaller open domain. -/
theorem integral_weakEnergyMeasure_eq_of_tsupport_subset
    {U V : Set E} (hU : IsOpen U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) U)
    (hv : ∀ a, MemW1pWitness 2 (fun x => u x a) V)
    (φ : E → ℝ) (hφ : tsupport φ ⊆ U) :
    (∫ x, φ x ∂(weakEnergyMeasure hu : Measure E)) =
      ∫ x, φ x ∂(weakEnergyMeasure hv : Measure E) := by
  exact integral_weakEnergyMeasure_eq_of_ae_eq hU hV hUV hu hv
    (Filter.EventuallyEq.refl _ _) φ hφ

/-- Actual weak energy-measure limits on nested domains agree on interior compact tests. -/
theorem integral_energyMeasure_limits_eq_of_eventually_ae_eq
    {U V : Set E} (hU : IsOpen U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i a, MemW1pWitness 2 (fun x => us i x a) U)
    {vs : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i a, MemW1pWitness 2 (fun x => vs i x a) V)
    (huv : ∀ᶠ i in atTop, us i =ᵐ[volume.restrict U] vs i)
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hu i)) atTop (𝓝 μ))
    (hν : Tendsto (fun i => weakEnergyMeasure (hv i)) atTop (𝓝 ν))
    (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ U) :
    (∫ x, φ x ∂(μ : Measure E)) = ∫ x, φ x ∂(ν : Measure E) := by
  have hleft := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    φ.toBoundedContinuousFunction
  have hright := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν
    φ.toBoundedContinuousFunction
  have heq : ∀ᶠ i in atTop,
      (∫ x, φ x ∂(weakEnergyMeasure (hu i) : Measure E)) =
        ∫ x, φ x ∂(weakEnergyMeasure (hv i) : Measure E) := by
    filter_upwards [huv] with i hi
    exact integral_weakEnergyMeasure_eq_of_ae_eq hU hV hUV (hu i) (hv i) hi φ hφ
  exact tendsto_nhds_unique (hleft.congr' heq) hright

/-- Actual weak energy-measure limits on nested domains agree on interior compact tests. -/
theorem integral_energyMeasure_limits_eq_of_tsupport_subset
    {U V : Set E} (hU : IsOpen U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i a, MemW1pWitness 2 (fun x => us i x a) U)
    (hv : ∀ i a, MemW1pWitness 2 (fun x => us i x a) V)
    {μ ν : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hu i)) atTop (𝓝 μ))
    (hν : Tendsto (fun i => weakEnergyMeasure (hv i)) atTop (𝓝 ν))
    (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ U) :
    (∫ x, φ x ∂(μ : Measure E)) = ∫ x, φ x ∂(ν : Measure E) := by
  exact integral_energyMeasure_limits_eq_of_eventually_ae_eq hU hV hUV hu hv
    (Eventually.of_forall fun _ => Filter.EventuallyEq.refl _ _) hμ hν φ hφ

/-- Joint local weak energy-measure limits determine a genuine global Radon measure. -/
theorem exists_regular_energyMeasure_limit
    (U : ℕ → Set E) (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U)
    (hcover : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ U j)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us i x a) (U j))
    (μs : ℕ → FiniteMeasure E)
    (hμs : ∀ j, Tendsto (fun i => weakEnergyMeasure (hus j i)) atTop (𝓝 (μs j))) :
    ∃ μ : Measure E, μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ j (φ : C_c(E, ℝ)), tsupport φ ⊆ U j →
        Tendsto (fun i => ∫ x in U j, weakEnergyDensity (hus j i) x * φ x) atTop
          (𝓝 (∫ x, φ x ∂μ)) := by
  obtain ⟨μ, hreg, hfin, heq⟩ := exists_regular_measure_of_compatible_local_tests
    U hmono hcover μs (fun i j hij φ hφ =>
      integral_energyMeasure_limits_eq_of_tsupport_subset (hU i) (hU j).measurableSet
        (hmono hij) (hus i) (hus j) (hμs i) (hμs j) φ hφ)
  refine ⟨μ, hreg, hfin, ?_⟩
  intro j φ hφ
  rw [heq j φ hφ]
  exact tendsto_integral_weakEnergyDensity_mul (hus j) (hμs j) φ.toBoundedContinuousFunction
/-- Compatible actual local defects give a global nonnegative Radon defect,
with the energy decomposition on every compactly supported interior test. -/
theorem exists_regular_energy_defect_of_compatible_local_limits
    (U : ℕ → Set E) (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U)
    (hcover : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ U j)
    {us : ℕ → ℕ → E → EuclideanSpace ℝ (Fin n)}
    {v : E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us j i x a) (U j))
    (hv : ∀ j a, MemW1pWitness 2 (fun x => v x a) (U j))
    (hagree : ∀ i j, i ≤ j → ∀ᶠ k in atTop, us i k =ᵐ[volume.restrict (U i)] us j k)
    (μs νs : ℕ → FiniteMeasure E)
    (hμs : ∀ j, Tendsto (fun i => weakEnergyMeasure (hus j i)) atTop (𝓝 (μs j)))
    (hdefect : ∀ j, μs j = weakEnergyMeasure (hv j) + νs j) :
    ∃ μ ν : Measure E, μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧
      ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j (φ : C_c(E, ℝ)), tsupport φ ⊆ U j →
        Tendsto (fun i => ∫ x in U j, weakEnergyDensity (hus j i) x * φ x) atTop
          (𝓝 (∫ x, φ x ∂μ)) ∧
        (∫ x, φ x ∂μ) = (∫ x in U j, weakEnergyDensity (hv j) x * φ x) +
          ∫ x, φ x ∂ν := by
  have hcompat (i j : ℕ) (hij : i ≤ j) (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ U i) :
      (∫ x, φ x ∂(μs i : Measure E)) = ∫ x, φ x ∂(μs j : Measure E) :=
    integral_energyMeasure_limits_eq_of_eventually_ae_eq (hU i) (hU j).measurableSet
      (hmono hij) (hus i) (hus j) (hagree i j hij) (hμs i) (hμs j) φ hφ
  have hsplit (j : ℕ) (φ : C_c(E, ℝ)) :
      (∫ x, φ x ∂(μs j : Measure E)) =
        (∫ x, φ x ∂(weakEnergyMeasure (hv j) : Measure E)) +
          ∫ x, φ x ∂(νs j : Measure E) := by
    rw [hdefect, FiniteMeasure.toMeasure_add]
    exact integral_add_measure φ.integrable φ.integrable
  have hνcompat (i j : ℕ) (hij : i ≤ j) (φ : C_c(E, ℝ))
      (hφ : tsupport φ ⊆ U i) :
      (∫ x, φ x ∂(νs i : Measure E)) = ∫ x, φ x ∂(νs j : Measure E) := by
    have hm := hcompat i j hij φ hφ
    have he := integral_weakEnergyMeasure_eq_of_tsupport_subset
      (hU i) (hU j).measurableSet (hmono hij) (hv i) (hv j) φ hφ
    rw [hsplit i φ, hsplit j φ, he] at hm
    exact add_left_cancel hm
  obtain ⟨μ, hmreg, hmfin, hmtest⟩ := exists_regular_measure_of_compatible_local_tests
    U hmono hcover μs hcompat
  obtain ⟨ν, hnreg, hnfin, hntest⟩ := exists_regular_measure_of_compatible_local_tests
    U hmono hcover νs hνcompat
  refine ⟨μ, ν, hmreg, hmfin, hnreg, hnfin, ?_⟩
  intro j φ hφ
  rw [hmtest j φ hφ, hntest j φ hφ]
  refine ⟨tendsto_integral_weakEnergyDensity_mul (hus j) (hμs j)
    φ.toBoundedContinuousFunction, ?_⟩
  simpa only [integral_weakEnergyMeasure] using hsplit j φ

/-- Compatible actual local defects give a global nonnegative Radon defect,
with the energy decomposition on every compactly supported interior test. -/
theorem exists_regular_energy_defect_of_local_limits
    (U : ℕ → Set E) (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U)
    (hcover : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ U j)
    {us : ℕ → E → EuclideanSpace ℝ (Fin n)}
    {v : E → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ j i a, MemW1pWitness 2 (fun x => us i x a) (U j))
    (hv : ∀ j a, MemW1pWitness 2 (fun x => v x a) (U j))
    (μs νs : ℕ → FiniteMeasure E)
    (hμs : ∀ j, Tendsto (fun i => weakEnergyMeasure (hus j i)) atTop (𝓝 (μs j)))
    (hdefect : ∀ j, μs j = weakEnergyMeasure (hv j) + νs j) :
    ∃ μ ν : Measure E, μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧
      ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j (φ : C_c(E, ℝ)), tsupport φ ⊆ U j →
        Tendsto (fun i => ∫ x in U j, weakEnergyDensity (hus j i) x * φ x) atTop
          (𝓝 (∫ x, φ x ∂μ)) ∧
        (∫ x, φ x ∂μ) = (∫ x in U j, weakEnergyDensity (hv j) x * φ x) +
          ∫ x, φ x ∂ν := by
  exact exists_regular_energy_defect_of_compatible_local_limits U hU hmono hcover
    (us := fun _ => us) hus hv
    (fun _ _ _ => Eventually.of_forall fun _ => Filter.EventuallyEq.refl _ _)
    μs νs hμs hdefect

end DeGiorgi

open MeasureTheory Filter Set Metric
open scoped Topology CompactlySupported
noncomputable section
namespace DeGiorgi

/-- Local integer-ball energy tests for a specified tangent measure imply the
same compact-test limit for the actual canonical affine pullback witnesses.
Different balls may have different finite tails and weak-gradient witnesses. -/
theorem tendsto_canonical_blowup_energy_tests_of_local_tangent_tests
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : ball x ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hlocal : ∀ j : ℕ, ∃ (N : ℕ)
      (hus : ∀ i a, MemW1pWitness 2
        (fun y => u (x + r (i + N) • y) a)
        (ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1))),
      ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
        tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1) →
        Tendsto (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) ((j : ℝ) + 1),
          weakEnergyDensity (hus i) y * φ y) atTop (𝓝 (∫ y, φ y ∂μ)))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Tendsto (fun i => ∫ y in (fun z => x + r i • z) ⁻¹' Ω,
      weakEnergyDensity (fun a => (hu a).compAddSmul x (hr i).ne') y * φ y)
      atTop (𝓝 (∫ y, φ y ∂μ)) := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt C
  let R : ℝ := (j : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hφ : tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro y hy
    simpa only [mem_ball, dist_zero_right, R] using
      (hC y hy).trans_lt (hj.trans (lt_add_one _))
  obtain ⟨N, hus, htests⟩ := hlocal j
  have hrR : Tendsto (fun i => r (i + N) * R) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (hlim.comp (tendsto_add_atTop_nat N)).mul_const R
  have hsmall : ∀ᶠ i in atTop, r (i + N) * R ≤ ρ :=
    ((tendsto_order.mp hrR).2 ρ hρ).mono fun _ hi => hi.le
  have heq : ∀ᶠ i in atTop,
      (∫ y in (fun z => x + r (i + N) • z) ⁻¹' Ω,
        weakEnergyDensity (fun a => (hu a).compAddSmul x (hr (i + N)).ne') y * φ y) =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        weakEnergyDensity (hus i) y * φ y := by
    filter_upwards [hsmall] with i hi
    have hpre : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        (fun z => x + r (i + N) • z) ⁻¹' Ω :=
      ball_subset_blowup_domain x hball (hr (i + N)) hi
    simpa only [integral_weakEnergyMeasure] using
      (integral_weakEnergyMeasure_eq_of_tsupport_subset isOpen_ball
        (hΩ.preimage (by fun_prop)) hpre (hus i)
        (fun a => (hu a).compAddSmul x (hr (i + N)).ne') φ hφ).symm
  apply (tendsto_add_atTop_iff_nat N).mp
  exact (htests φ hφ).congr' (heq.mono fun _ hi => hi.symm)

end DeGiorgi
