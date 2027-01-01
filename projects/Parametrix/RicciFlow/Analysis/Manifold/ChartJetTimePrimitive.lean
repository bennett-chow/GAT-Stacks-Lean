/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetIntegral
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity
import RicciFlow.Analysis.Manifold.ChartJetSub
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise time equations in actual finite spatial observation spaces

Continuous actual Cm observations of a function and its pointwise time
derivative imply the same genuine derivative in the Cm observation space.
The proof integrates the actual derivative, commutes actual spatial jets with
the integral, and uses the pointwise fundamental theorem of calculus.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
open RicciFlow.Analysis.Calculus
namespace ChartedSpace
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private instance (a b : ℝ) : IsFiniteMeasure (volume : Measure (Icc a b)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- A pointwise time equation with continuous actual Cm observations lifts
to the genuine Banach derivative in those same observations, including both
one-sided endpoints. No joint spacetime differentiability is assumed. -/
theorem finiteChartJetFamily_C1_of_pointwise_derivative
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) {a b : ℝ} (hab : a < b) (u v : ℝ → M → ℝ)
    (hu : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) m (u t))
    (hv : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) m (v t))
    (hcu : ContinuousOn (finiteChartJetFamily K m (Icc a b) u hu) (Icc a b))
    (hcv : ContinuousOn (finiteChartJetFamily K m (Icc a b) v hv) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (v t x) t) :
    ContDiffOn ℝ 1 (finiteChartJetFamily K m (Icc a b) u hu) (Icc a b) ∧
      ∀ t, ∀ ht : t ∈ Icc a b,
        HasDerivWithinAt (finiteChartJetFamily K m (Icc a b) u hu)
          (finiteChartJetObservation K m (v t) (hv t ht)) (Icc a b) t := by
  let : CompleteSpace (FiniteChartJetSpace K m) := finiteChartJetSpace_complete K m
  let U := finiteChartJetFamily K m (Icc a b) u hu
  let V := finiteChartJetFamily K m (Icc a b) v hv
  have huj := continuousOn_uncurry_of_finiteChartJetFamily K hcover m (Icc a b) u hu hcu
  have hvj := continuousOn_uncurry_of_finiteChartJetFamily K hcover m (Icc a b) v hv hcv
  have he (t : ℝ) (ht : t ∈ Icc a b) : U t = U a + ∫ r in a..t, V r := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hvc : Continuous (fun r : Icc a t =>
        finiteChartJetObservation K m (v r.val) (hv r.val (hsub r.property))) := by
      have hh := hcv.comp_continuous (f := fun r : Icc a t => r.val)
        continuous_subtype_val (fun r => hsub r.property)
      exact hh.congr (fun r => finiteChartJetFamily_eq K m (Icc a b) v hv
        (hsub r.property) (hv r.val (hsub r.property)))
    obtain ⟨_, _, hW, hj⟩ := finiteChartJetObservation_integral K hcover m volume
      (fun r : Icc a t => v r.val) (fun r => hv r.val (hsub r.property)) hvc
    have hw : (fun x => ∫ r : Icc a t, v r.val x) = u t - u a := by
      funext x
      rw [integral_subtype measurableSet_Icc (fun r => v r x),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      have hcux := huj.comp (f := fun r : ℝ => (r, x))
        (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hsub hr, mem_univ x⟩)
      have hcvx := hvj.comp (f := fun r : ℝ => (r, x))
        (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hsub hr, mem_univ x⟩)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcux
        (fun r hr => hd r ⟨hr.1, hr.2.trans_le ht.2⟩ x)
        (hcvx.intervalIntegrable_of_Icc ht.1)
    have hobs : (∫ r in a..t, V r) = U t - U a := by
      have hj' : (fun r : Icc a t =>
          finiteChartJetObservation K m (v r.val) (hv r.val (hsub r.property))) =
          fun r : Icc a t => V r.val := by
        funext r
        exact (finiteChartJetFamily_eq K m (Icc a b) v hv (hsub r.property)
          (hv r.val (hsub r.property))).symm
      rw [hj', integral_subtype measurableSet_Icc V, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.1] at hj
      rw [← hj, finiteChartJetObservation_congr K m hW
        ((hu t ht).sub (hu a ⟨le_rfl, hab.le⟩)) hw]
      change finiteChartJetObservation K m (u t - u a) _ = U t - U a
      rw [finiteChartJetObservation_sub K m (u t) (u a) (hu t ht) (hu a ⟨le_rfl, hab.le⟩)]
      dsimp only [U]
      rw [finiteChartJetFamily_eq K m (Icc a b) u hu ht (hu t ht),
        finiteChartJetFamily_eq K m (Icc a b) u hu ⟨le_rfl, hab.le⟩ (hu a ⟨le_rfl, hab.le⟩)]
    rw [hobs, add_sub_cancel]
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt U (V t) t := by
    have hi : IntervalIntegrable V volume a t :=
      (hcv.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hcV : ContinuousAt V t := hcv.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hh := (intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hcv.mono Ioo_subset_Icc_self) t ht) hcV).const_add (U a)
    apply hh.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact he r hr
  refine ⟨contDiffOn_one_Icc_of_continuous_derivative hab hcu hcv hder, ?_⟩
  intro t ht
  have hh := hasDerivWithinAt_Icc_of_continuous_derivative hab hcu hcv hder t ht
  simpa only [V, finiteChartJetFamily_eq K m (Icc a b) v hv ht (hv t ht)] using hh

end ChartedSpace
