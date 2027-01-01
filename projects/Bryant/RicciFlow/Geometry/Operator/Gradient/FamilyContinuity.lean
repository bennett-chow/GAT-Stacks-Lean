/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import Mathlib.Topology.Instances.Matrix
/-!
# Gradient energy on arbitrary time sets

Joint smoothness relative to a time set gives continuity of the actual squared
spatial gradient there, including closed endpoints. Spatial partial derivatives
are taken on open chart domains; no time derivative or extension outside the
parameter set is used. The model is any finite-dimensional real normed space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem partial_joint_continuous
    (f : ℝ → E → ℝ) {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × E => partialDeriv i (f p.1) p.2) (J ×ˢ U) := by
  intro p hp
  have hh : ContDiffWithinAt ℝ ∞
      (Function.uncurry (fun (q : ℝ × E) (y : E) => f q.1 y))
      ((J ×ˢ U) ×ˢ U) (p, p.2) :=
    (hf p hp).comp (p, p.2)
      (f := fun z : (ℝ × E) × E => (z.1.1, z.2))
      (s := (J ×ˢ U) ×ˢ U)
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffWithinAt)
      (fun z hz => ⟨hz.1.1, hz.2⟩)
  have hd := hh.fderivWithin_apply (m := ∞) contDiffWithinAt_snd
    (contDiffWithinAt_const (c := chartModelBasis E i))
    hU.uniqueDiffOn (by simp) hp (fun z hz => hz.2)
  apply hd.continuousWithinAt.congr
  · intro z hz
    simp only [partialDeriv, fderivWithin_of_isOpen hU hz.2]
  · simp only [partialDeriv, fderivWithin_of_isOpen hU hp.2]

/-- Actual gradient energy is jointly continuous on any parameter set, including
closed endpoints. No time derivative outside that set is required. -/
theorem gradient_norm_sq_continuousOn_family
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2
      (gradientFun (g p.1) (f p.1) p.2) (gradientFun (g p.1) (f p.1) p.2))
      (J ×ˢ univ) := by
  classical
  have hf_slice (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
    rw [← contMDiffOn_univ]
    exact hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨ht, mem_univ y⟩)
  have hchart (α : M) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => scalarOnE (I := I) α (f p.1) p.2)
      (J ×ˢ (extChartAt I α).target) := by
    have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
        (J ×ˢ (extChartAt I α).target) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm α).comp
        contMDiffOn_snd (fun z hz => hz.2))
    have hh := hf.comp harg (fun z hz => ⟨hz.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have hpart (α : M) (i : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun p : ℝ × E => partialDeriv i (scalarOnE (I := I) α (f p.1)) p.2)
      (J ×ˢ (extChartAt I α).target) :=
    partial_joint_continuous (fun t => scalarOnE (I := I) α (f t))
      (isOpen_extChartAt_target (I := I) α) (hchart α) i
  have hinv (α : M) (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun p : ℝ × E => chartInvGramMatrix (g p.1) α ((extChartAt I α).symm p.2) i j)
      (J ×ˢ (extChartAt I α).target) := by
    intro p hp
    have hA : ContinuousWithinAt
        (fun z : ℝ × E => chartGramMatrix (g z.1) α ((extChartAt I α).symm z.2))
        (J ×ˢ (extChartAt I α).target) p :=
      continuousWithinAt_pi.mpr fun k => continuousWithinAt_pi.mpr fun l =>
        (chartGramOnE_joint_contDiffOn g J hg α k l p hp).continuousWithinAt
    have hn : (chartGramMatrix (g p.1) α ((extChartAt I α).symm p.2)).det ≠ 0 :=
      ne_of_gt (chartGramMatrix_det_pos (g p.1) α
        (extChartAt_symm_mem_trivializationAt_baseSet α hp.2))
    have hc : ContinuousAt (fun r : ℝ => Ring.inverse r)
        (chartGramMatrix (g p.1) α ((extChartAt I α).symm p.2)).det := by
      simpa only [Ring.inverse_eq_inv] using (continuousAt_inv₀ hn)
    have hi := (continuousAt_matrix_inv _ hc).comp_continuousWithinAt
      (f := fun z : ℝ × E => chartGramMatrix (g z.1) α ((extChartAt I α).symm z.2))
      (x := p) hA
    exact continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hi i) j
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (ℝ × M) := univ ×ˢ (extChartAt I α).source
  refine ⟨U, isOpen_univ.prod (isOpen_extChartAt_source α),
    ⟨mem_univ _, mem_extChartAt_source α⟩, ?_⟩
  let T : Set (ℝ × M) := J ×ˢ (extChartAt I α).source
  have hψ : ContinuousOn (fun q : ℝ × M => (q.1, extChartAt I α q.2)) T :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt α).comp continuous_snd.continuousOn (fun q hq => hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) T
      (J ×ˢ (extChartAt I α).target) := fun q hq =>
    ⟨hq.1, (extChartAt I α).map_source hq.2⟩
  have hlocal : ContinuousOn (fun q : ℝ × M =>
      ∑ i, ∑ j, chartInvGramMatrix (g q.1) α q.2 i j *
        partialDeriv j (scalarOnE (I := I) α (f q.1)) (extChartAt I α q.2) *
        partialDeriv i (scalarOnE (I := I) α (f q.1)) (extChartAt I α q.2)) T := by
    have hc := continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ =>
        ((hinv α i j).mul (hpart α j)).mul (hpart α i)))
    have hh := hc.comp hψ hmaps
    apply hh.congr
    intro q hq
    simp only [Function.comp_apply, Pi.mul_apply, (extChartAt I α).left_inv hq.2]
  refine (hlocal.congr ?_).mono (fun q hq => ⟨hq.1.1, hq.2.2⟩)
  intro q hq
  exact grad_norm_sq_chart (g q.1) α
    ((hf_slice q.1 hq.1).mdifferentiable (by simp) q.2)
    (by simpa only [extChartAt_source_eq_chartAt_source] using hq.2)
end DifferentialGeometry.Geometry.Operator
