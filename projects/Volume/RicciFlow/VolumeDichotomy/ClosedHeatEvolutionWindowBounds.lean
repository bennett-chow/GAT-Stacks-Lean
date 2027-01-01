/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance

/-! # Caloricity and square mass of evolved seeds on the original closed sequence -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlowPair RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Smooth source tests bounded by a single constant have an ordinary heat
evolution on every later interior slab. The square mass against the actual
distinguished kernel is bounded by the square of that same constant. -/
theorem evolved_seed_caloric_and_square_mass {s l r : ℝ} (hsl : s ≤ l) (hlr : l ≤ r)
    (hrh : r < h) (ψ : ℕ → N → ℝ) (C : ℝ)
    (hψ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i) ∧ ∀ x, |ψ i x| ≤ C) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let U i := kernelEvolution (P.metric i) (K i) s (ψ i)
    ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l r hlr)
        (leviCivitaFamily (P.metric i)) (U i) ∧
      ∀ t ∈ Icc l r, (∫⁻ x, ENNReal.ofReal (U i t x ^ 2 * P.sliceKernelDensity t i x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric i t)) ≤ ENNReal.ofReal (C ^ 2) := by
  intro K U
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hψ, depth.eventually (eventually_ge_atTop (-s))] with i hi hdepth
  let a := -((P.depth i : ℝ) + 1)
  have has : a ≤ s := by dsimp [a]; linarith
  have hsh := hsl.trans_lt (hlr.trans_lt hrh)
  have hah := has.trans_lt hsh
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth a (left_mem_Icc.mpr hah.le) h
    (right_mem_Icc.mpr hah.le) hah.le
  have hsm := hK.smoothInitial s ⟨has,hsh⟩ (ψ i) hi.1
  have incl : Icc l r ⊆ Icc s h := Icc_subset_Icc hsl hrh.le
  constructor
  · constructor
    · exact hsm.mono (prod_mono (Ioo_subset_Icc_self.trans incl) subset_rfl)
    · exact hsm.continuousOn.mono (prod_mono incl subset_rfl)
    · intro t ht
      exact contMDiffOn_univ.mp (hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun x _ => ⟨incl ht, mem_univ x⟩))
    · intro t ht x
      have H := (hK.solvesContinuousData s ⟨has,hsh⟩ (ψ i) hi.1.continuous).equation t
        ⟨hsl.trans_lt ht.1, ht.2.trans hrh⟩ x
      simpa only [laplacianAt_leviCivitaFamily, zero_mul, add_zero] using H
  · intro t ht
    have hst := hsl.trans ht.1
    have hth := ht.2.trans_lt hrh
    have hb := kernelEvolution_abs_le hK has hst hth.le hi.1.continuous hi.2
    let ν := P.sliceKernel t i
    let : IsProbabilityMeasure ν :=
      hK.isProbabilityMeasure_conjugate (has.trans hst) hth.le le_rfl (P.pole i)
    have hmass : ∫⁻ x, ENNReal.ofReal (P.sliceKernelDensity t i x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric i t) = 1 := by
      have H := measure_univ (μ := ν)
      simpa only [ν, P.sliceKernel_eq_withDensity hth, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] using H
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (P.sliceKernelDensity t i x)
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric i t) := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (U i t x ^ 2 * P.sliceKernelDensity t i x) ≤
          ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (P.sliceKernelDensity t i x)
        rw [ENNReal.ofReal_mul (sq_nonneg (U i t x))]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal
          (sq_le_sq.mpr ((hb x).trans (le_abs_self C)))) le_rfl
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
