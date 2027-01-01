/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgePropagatorSobolev
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeSolution

/-! The actual classical Hodge evolution supplies a strong pair on each
integer Sobolev scale, with the same initial datum and both representatives. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The selected classical evolution is represented by an actual strong
Hodge pair, at every point of the closed time interval and almost everywhere
in the higher spatial representative. -/
theorem exists_strong_pair_of_oneFormHeatEvolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (q : SmoothRiemannianMetric I M) (n : ℕ)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ p : timeH1 (TensorHs q 0 1 (n : ℝ)) b ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b,
      IsStrongHodgeSolution q g n b
        (ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) (compactCovariantTensor q η)) p ∧
      (∀ r ∈ Icc 0 b, p.1.toFun r = ccTensorToHs q 1 (n : ℝ)
        (compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r))) ∧
      (p.2 =ᵐ[timeMeasure b] fun r => ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ)
        (compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r))) := by
  let F := fun r => compactCovariantTensor q (oneFormHeatEvolution g hb hg hflow η r)
  let f := fun r => ccTensorToHs q 1 (n : ℝ) (F r)
  let z := fun r => ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F r)
  obtain ⟨hs, hd⟩ := oneFormHeatEvolution_sobolev g hb hg hflow q η
  have hf : ContDiffOn ℝ 1 f (Icc 0 b) := (hs n).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hz : ContinuousOn z (Icc 0 b) := (hs (n + 2)).continuousOn
  let u := timeH1.ofContDiffOn hb.le f hf
  let U := ofContinuousOn hz
  have hu : EqOn u.toFun f (Icc 0 b) := timeH1.toFun_ofContDiffOn hb.le f hf
  have hU : U =ᵐ[timeMeasure b] z := coeFn_ofContinuousOn hz
  refine ⟨(u, U), ?_, hu, hU⟩
  constructor
  · change f 0 = _
    dsimp only [f, F]
    rw [oneFormHeatEvolution_initial, tensorHsInclusion_ccTensorToHs]
  · let J := tensorHsInclusion (g := q) (r := 0) (s := 1)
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

end RicciFlow.Analysis.Heat.Evolving
