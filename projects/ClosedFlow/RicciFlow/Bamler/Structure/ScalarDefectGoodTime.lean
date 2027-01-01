/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.GoodTimeEnergy
import RicciFlow.Bamler.Structure.ScalarDefectSquare
import RicciFlow.Bamler.Structure.WeightedCurvatureIntegral

/-! # A good time for the scalar soliton defect square -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The dimension/entropy part of the scalar defect square bound at a good time. -/
def scalarDefectSquareTimeConstant (n : ℕ) (Y : ℝ) : ℝ :=
  10 * (weightedPotentialLowerConstant n Y) ^ 2 + 50 * (n : ℝ) ^ 2 +
    800 * ((n : ℝ) + 2) * (weightedCurvatureTimeConstant n Y * Real.log 2)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single actual time in the half-scale band has uniformly bounded
scalar defect square. No entropy near-constancy is needed for this selection. -/
theorem exists_time_integral_scalar_defect_sq_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b) (p : M) (W : ℝ)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    ∃ t ∈ Icc (T - r ^ 2) (T - r ^ 2 / 2),
      (∫ x, (perelmanDifferentialBracket (S.base.metric t) (T - t)
        (kernelPotential S.base.metric K t T p) x - W) ^ 2
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤
          scalarDefectSquareTimeConstant (Module.finrank ℝ E) Y + 2 * W ^ 2 := by
  let n : ℝ := Module.finrank ℝ E
  let l := T - (11 / 10 : ℝ) * r ^ 2
  let s := T - r ^ 2
  let d := T - r ^ 2 / 2
  let G := fun t => ∫ x,
    normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x) +
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
  let C := weightedCurvatureTimeConstant (Module.finrank ℝ E) Y * Real.log 2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hal : a ≤ l := by dsimp only [l]; linarith only [ha, hr2]
  have hls : l ≤ s := by dsimp only [l, s]; linarith only [hr2]
  have hsd : s < d := by dsimp only [s, d]; linarith only [hr2]
  have hdT : d < T := by dsimp only [d]; linarith only [hr2]
  have hGc : ContinuousOn G (Icc l d) := by
    have hh := integral_exp_kernelPotential_curvature_continuousOn S hS hK hg
      hal (hls.trans_lt hsd) hdT hTb
      (fun t ht => hcarrier ⟨hal.trans ht.1, ht.2.trans hdT.le⟩) p 0
    simpa only [zero_mul, Real.exp_zero, one_mul] using hh
  have hGpos (t : ℝ) : 0 ≤ G t := integral_nonneg (fun x =>
    add_nonneg (normSq0S_nonneg _ _ _ _) (normSq0S_nonneg _ _ _ _))
  have hF : ContinuousOn (fun t => (T - t) * G t) (Icc l d) :=
    (continuousOn_const.sub continuousOn_id).mul hGc
  have hlog : |Real.log (1 / 2 : ℝ)| = Real.log 2 := by
    rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have hbig : (∫ t in l..d, (T - t) * G t) ≤ C := by
    have hh := integral_exp_kernelPotential_curvature_le_log S hS hflow hcarrier hg hK
      ha hr hTb (θ := 1 / 2) (by constructor <;> norm_num) p
      (α := 0) ⟨le_rfl, by positivity⟩ hN
    simpa only [zero_mul, Real.exp_zero, one_mul, hlog, one_div_mul_eq_div] using hh
  have hp : 0 ≤ᵐ[volume.restrict (Ioc l d)] (fun t => (T - t) * G t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (sub_nonneg.mpr (ht.2.trans hdT.le)) (hGpos t)
  have hbound : (∫ t in s..d, (T - t) * G t) ≤ C :=
    (intervalIntegral.integral_mono_interval (μ := volume) hls hsd.le le_rfl hp
      (hF.intervalIntegrable_of_Icc (hls.trans hsd.le))).trans hbig
  obtain ⟨t, ht, henergy⟩ := exists_time_sq_mul_le_of_integral_time_mul_le hsd hdT
    (hGc.mono (Icc_subset_Icc hls le_rfl)) (fun t _ => hGpos t) hbound
  have hratio : (T - s) * C / (d - s) = 2 * C := by
    dsimp only [s, d]
    ring_nf
    field_simp [hr.ne']
  rw [hratio] at henergy
  have hinner : t ∈ Ico (T - (19 / 10) * r ^ 2) T := by
    refine ⟨?_, ht.2.trans_lt hdT⟩
    have hh := ht.1
    dsimp only [s] at hh
    linarith only [hh, hr2]
  have hsquare := integral_scalar_defect_sq_le_curvature_on_inner_slab
    S hS hflow hcarrier hg hK ha hr hTb hinner p W hN
  have henergy' := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 400 * (n + 2) by
    have hn : 0 ≤ n := Nat.cast_nonneg _
    positivity)
  refine ⟨t, ht, ?_⟩
  change _ ≤ 10 * (weightedPotentialLowerConstant (Module.finrank ℝ E) Y) ^ 2 +
    50 * n ^ 2 + 800 * (n + 2) * C + 2 * W ^ 2
  dsimp only at hsquare
  change _ ≤ _ + 400 * (n + 2) * (T - t) ^ 2 * G t at hsquare
  nlinarith only [hsquare, henergy']

end RicciFlow.Bamler.Structure
