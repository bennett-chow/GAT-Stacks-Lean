/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitCommonField

/-! # Passing the extracted terminal gradient through any limiting connection -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- Actual gradient coordinate representations are smooth on any open chart patch. -/
theorem centeredLimit_gradient_rep_smooth
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (p : M)
    {W : Set E} (hWt : W ⊆ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartESectionRepr (I := I) p (gradFun g u) ∘ (extChartAt I p).symm) W := by
  apply (contDiffOn_chartE_pullback_of_contMDiff_section I p (gradFun g u)
    (gradFun_contMDiff_total g u.contMDiff)).mono
  intro z hz
  have hs := (extChartAt I p).map_target (hWt hz)
  have hsc : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    simpa only [extChartAt_source_eq_chartAt_source (I := I)] using hs
  have hb : (extChartAt I p).symm z ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source (I := I)] using hsc
  exact ⟨⟨(extChartAt I p).symm z, ⟨hsc,hb⟩, (extChartAt I p).right_inv (hWt hz)⟩, hWt hz⟩

/-- Terminal actual scalar and metric jets determine a gradient which is parallel
for any limiting connection whose actual Hessian pairings tend to zero. -/
theorem centeredLimit_extracted_gradient_parallel
    (g k : ℕ → SmoothRiemannianMetric I M) (gLim kLim : SmoothRiemannianMetric I M)
    (u : ℕ → C^∞⟮I, M; ℝ⟯) (F : C^∞⟮I, M; ℝ⟯) (p x : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hx : x ∈ (extChartAt I p).source) (hxW : extChartAt I p x ∈ W)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (I := I) (g n) p i j) (chartGramOnE (I := I) gLim p i j))
    (hu : MapCInfConvergenceOnCompacts W
      (fun n => scalarOnE (I := I) p (u n)) (scalarOnE (I := I) p F))
    (hΓ : ∀ i j l, Tendsto (fun n => chartChristoffel (k n) p i j l (extChartAt I p x)) atTop
      (𝓝 (chartChristoffel kLim p i j l (extChartAt I p x))))
    (hG : ∀ i j, Tendsto (fun n => chartGramMatrix (k n) p x i j) atTop
      (𝓝 (chartGramMatrix kLim p x i j)))
    (hzero : ∀ v w : TangentSpace I x, Tendsto
      (fun n => (k n).inner x ((LeviCivita (k n)) (gradFun (g n) (u n)) x v) w)
        atTop (𝓝 0))
    (v : TangentSpace I x) : (LeviCivita kLim) (gradFun gLim F) x v = 0 := by
  have hc := centeredLimit_actual_gradient_coordinate_jets g gLim u F p hW hWt hgram hu
  have hcs := fun n => centeredLimit_gradient_rep_smooth (g n) (u n) p hWt
  have hcF := centeredLimit_gradient_rep_smooth gLim F p hWt
  have hval : Tendsto (fun n => chartESectionRepr (I := I) p (gradFun (g n) (u n)) x) atTop
      (𝓝 (chartESectionRepr (I := I) p (gradFun gLim F) x)) := by
    simpa only [Function.comp_apply, (extChartAt I p).left_inv hx] using
      tendsto_of_cInf hc hxW
  apply centeredLimit_parallel_of_field_jets k kLim (fun n => gradFun (g n) (u n))
    (gradFun gLim F) p x
    ((mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source p x).mpr hx)
    (fun n => (gradFun_contMDiff_total (g n) (u n).contMDiff).mdifferentiableAt (by simp))
    ((gradFun_contMDiff_total gLim F.contMDiff).mdifferentiableAt (by simp)) hΓ hG
  · intro j
    exact (((chartModelBasis E).coord j).toContinuousLinearMap.continuous.tendsto _).comp hval
  · intro w
    exact ((continuous_eval_const (trivToE (I := I) p x w)).tendsto _).comp
      (tendsto_of_cInf (hc.fderivOn hW hcs hcF) hxW)
  · exact hzero

end RicciFlow.VolumeDichotomy
