/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import RicciFlow.Analysis.Sobolev.CovariantHeatCore

/-! A smooth Sobolev solution of the actual connection heat equation supplies
both representatives of the corresponding strong solution. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The same smooth Sobolev evolution is represented by a strong pair,
with its original initial datum, pointwise time trace, and spatial field. -/
theorem exists_strong_pair_of_smooth_sobolev_covariant_heat
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (q : SmoothRiemannianMetric I M) (F : ℝ → SmoothCcTensor q 0 rank)
    (hs : ∀ n : ℕ, ContDiffOn ℝ ∞
      (fun r => ccTensorToHs q rank (n : ℝ) (F r)) (Icc 0 b))
    (hd : ∀ (n : ℕ) r, r ∈ Icc 0 b →
      HasDerivWithinAt (fun a => ccTensorToHs q rank (n : ℝ) (F a))
        (covariantHeatHs q (g r) rank n (V r)
          (ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F r))) (Icc 0 b) r)
    (n : ℕ) :
    ∃ p : timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b,
      IsStrongCovariantHeatSolution q g rank V n b
        (ccTensorToHs q rank ((n + 1 : ℕ) : ℝ) (F 0)) p ∧
      (∀ r ∈ Icc 0 b, p.1.toFun r = ccTensorToHs q rank (n : ℝ) (F r)) ∧
      (p.2 =ᵐ[timeMeasure b] fun r => ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F r)) := by
  let f := fun r => ccTensorToHs q rank (n : ℝ) (F r)
  let z := fun r => ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F r)
  have hf : ContDiffOn ℝ 1 f (Icc 0 b) := (hs n).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hz : ContinuousOn z (Icc 0 b) := (hs (n + 2)).continuousOn
  let u := timeH1.ofContDiffOn hb.le f hf
  let U := ofContinuousOn hz
  have hu : EqOn u.toFun f (Icc 0 b) := timeH1.toFun_ofContDiffOn hb.le f hf
  have hU : U =ᵐ[timeMeasure b] z := coeFn_ofContinuousOn hz
  refine ⟨(u, U), ?_, hu, hU⟩
  constructor
  · change f 0 = _
    exact (tensorHsInclusion_ccTensorToHs _ _ _ _).symm
  · let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
      (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := timeMeasure b) U,
      coeFn_ofContinuousOn u.continuousOn_toFun, hU,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with r hJ hv hUr hr
    change (J.compLpL 2 (timeMeasure b) U) r = u.toFunL2 r
    change u.toFunL2 r = u.toFun r at hv
    rw [hJ, hv, hUr, hu hr]
    exact tensorHsInclusion_ccTensorToHs _ _ _ _
  · have hmem : ∀ᵐ r ∂timeMeasure b, r ∈ Ioo 0 b := by
      rw [timeMeasure, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [timeH1.deriv_ofContDiffOn hb.le f hf, hU, hmem]
      with r hur hUr hr
    rw [hur, hUr]
    exact ((hd n r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv

end RicciFlow.Analysis.Heat
