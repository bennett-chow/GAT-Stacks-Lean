/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChartJet
import RicciFlow.Geometry.Metric.Family.CompactTestLaplacianBound

/-! # Uniform Laplacians of compactly parametrized test families -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivatives in the spatial variable retain joint smoothness in
an arbitrary normed parameter. This is the parameter-space version of the
time-jet lemma in Qin's differential geometry library. -/
private theorem paramSpatialFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E → F} {V : Set E} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ V)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun p x => fderiv ℝ (f p) x) (univ ×ˢ V) := by
  let S : Set (P × E) := univ ×ˢ V
  have hS : IsOpen S := isOpen_univ.prod hV
  have hfd := hf.fderivWithin hS.uniqueDiffOn (m := ∞) (by simp)
  apply (((ContinuousLinearMap.compL ℝ E (P × E) F).flip
    (ContinuousLinearMap.inr ℝ P E)).contDiff.comp_contDiffOn hfd).congr
  rintro ⟨p,x⟩ hx
  have hpair : HasFDerivAt (fun y : E => (p,y)) (ContinuousLinearMap.inr ℝ P E) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  exact (((hf.differentiableOn (by simp) _ hx).hasFDerivWithinAt.hasFDerivAt
    (hS.mem_nhds hx)).comp x hpair).fderiv

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

set_option maxHeartbeats 800000 in
-- The joint chart two-jet contains three nested continuous linear map spaces.
/-- Joint continuity in metric time, an independent parameter, and space.
The generator is evaluated on the true spatial two-jet in a preferred chart. -/
theorem continuousAt_laplacian_parametric_test (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) (hg : LocallySmoothOn g J) (f : P → M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)) (q : ℝ × P × M)
    (hq : q.1 ∈ J) :
    ContinuousAt (fun u : ℝ × P × M => laplacian (LeviCivita (g u.1)) (g u.1)
      (f u.2.1) u.2.2) q := by
  let e := extChartAt I q.2.2
  let D := fun p z => f p (e.symm z)
  let V := e.target
  have hV : IsOpen V := isOpen_extChartAt_target _
  have hy : e q.2.2 ∈ V := mem_extChartAt_target _
  have hD : ContDiffOn ℝ ∞ (Function.uncurry D) (univ ×ˢ V) := by
    have hp : ContMDiffOn 𝓘(ℝ, P × E) 𝓘(ℝ, P) ∞ Prod.fst (univ ×ˢ V) :=
      contDiff_fst.contMDiff.contMDiffOn
    have hz : ContMDiffOn 𝓘(ℝ, P × E) 𝓘(ℝ, E) ∞ Prod.snd (univ ×ˢ V) :=
      contDiff_snd.contMDiff.contMDiffOn
    exact (hf.comp_contMDiffOn (hp.prodMk ((contMDiffOn_extChartAt_symm _).comp hz
      (fun _ h => h.2)))).contDiffOn
  have h₁ := paramSpatialFDeriv hV hD
  have h₂ := paramSpatialFDeriv (f := fun p => fderiv ℝ (D p)) hV h₁
  have hj : ContinuousOn (fun z : P × E => jet2 (D z.1) z.2) (univ ×ˢ V) :=
    hD.continuousOn.prodMk (h₁.continuousOn.prodMk h₂.continuousOn)
  have he : ContinuousAt e q.2.2 := continuousAt_extChartAt _
  have hpos : ContinuousAt (fun u : ℝ × P × M => e u.2.2) q :=
    he.comp (f := fun u : ℝ × P × M => u.2.2) (by fun_prop)
  have hjet := (hj.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _,hy⟩)).comp
    ((continuous_fst.comp continuous_snd).continuousAt.prodMk hpos)
  let Q := fun (_ : ℝ) (_ : M) => (0 : ℝ)
  have hgen := (contDiffOn_chartGeneratorJet g Q hJ hg.contMDiffOn
    contMDiffOn_const q.2.2).continuousOn
  have hcomp := (hgen.continuousAt (((hJ.prod hV).prod isOpen_univ).mem_nhds
    ⟨⟨hq,hy⟩,mem_univ _⟩)).comp ((continuous_fst.continuousAt.prodMk hpos).prodMk hjet)
  apply hcomp.congr_of_eventuallyEq
  have hsrc : ∀ᶠ u : ℝ × P × M in 𝓝 q, u.2.2 ∈ e.source :=
    (continuous_snd.comp continuous_snd).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  filter_upwards [hsrc] with u hu
  have hfu : ContMDiff I 𝓘(ℝ) ∞ (f u.2.1) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have h := chartGeneratorJet_actual g Q q.2.2 u.1 hfu (e.map_source hu)
  dsimp only [laplacianSubPotential,Q] at h
  change laplacian (LeviCivita (g u.1)) (g u.1) (f u.2.1) u.2.2 = _
  rw [show (extChartAt I q.2.2).symm (e u.2.2) = u.2.2 from e.left_inv hu,zero_mul,sub_zero] at h
  exact h.symm

/-- A compact parameter set and a common compact spatial support give one
Laplacian bound simultaneously for all parameter values and all metric times
in a compact interior subslab. -/
theorem exists_uniform_abs_laplacian_bound_parametric_test (g : ℝ → SmoothRiemannianMetric I M)
    {J T : Set ℝ} (hJ : IsOpen J) (hg : LocallySmoothOn g J) (hT : IsCompact T) (hTJ : T ⊆ J)
    (f : P → M → ℝ) (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Function.uncurry f))
    {K : Set P} (hK : IsCompact K) {C : Set M} (hC : IsCompact C)
    (hsup : ∀ p ∈ K, tsupport (f p) ⊆ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ T, ∀ p ∈ K, ∀ x,
      |laplacian (LeviCivita (g t)) (g t) (f p) x| ≤ A := by
  let L := fun u : ℝ × P × M => laplacian (LeviCivita (g u.1)) (g u.1) (f u.2.1) u.2.2
  have hc : ContinuousOn L (T ×ˢ (K ×ˢ C)) :=
    fun u hu =>
      (continuousAt_laplacian_parametric_test g hJ hg f hf u (hTJ hu.1)).continuousWithinAt
  obtain ⟨B,hB⟩ := (hT.prod (hK.prod hC)).exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,fun t ht p hp x => ?_⟩
  by_cases hx : x ∈ C
  · exact (hB (t,p,x) ⟨ht,hp,hx⟩).trans (le_max_left _ _)
  · have hz := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t)
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsup p hp h)))).1
    rw [hz,abs_zero]
    exact le_max_right _ _

end BryantBlueprint.SphericalEnd
