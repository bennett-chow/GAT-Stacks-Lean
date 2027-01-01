/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.JointJetConvergence
import RicciFlow.Geometry.Operator.JointScalarConvergence
import RicciFlow.Geometry.Metric.Family.CompactTestLaplacianBound
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Analysis.Calculus.Compactness.UniformLimitBounds
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! # Stage-uniform local generators on a smoothly translated parabolic tube -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff Topology NNReal
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

set_option maxHeartbeats 650000 in
-- The coordinate formulas combine bundle, frame, and inverse-metric regularity.
/-- Compact local tests have a stage-uniform actual Laplacian bound on a compact
parabolic time interval. Only one coordinate chart containing their support is
needed. All inverse and Christoffel coefficient bounds follow from its metric jets. -/
theorem exists_uniform_cutoff_generator (g : ℕ → ℝ → SmoothRiemannianMetric I M)
    (g₀ : ℝ → SmoothRiemannianMetric I M) (p : M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ∀ n, LocallySmoothOn (g n) J) (hg₀ : LocallySmoothOn g₀ J)
    (hconv : ∀ i j, MapCInfConvergenceOnCompacts (J ×ˢ (extChartAt I p).target)
      (fun n z => chartGramOnE (g n z.1) p i j z.2) (fun z => chartGramOnE (g₀ z.1) p i j z.2))
    {T : Set ℝ} (hT : IsCompact T) (hTJ : T ⊆ J)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (extChartAt I p).source) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ T, ∀ x,
      |laplacian (LeviCivita (g n t)) (g n t) f x| ≤ C := by
  let U := J ×ˢ (extChartAt I p).target
  have hu : IsOpen U := hJ.prod (isOpen_extChartAt_target p)
  have htarget : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target := fun _ hz => hz.2
  have hgC (n : ℕ) (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (g n z.1) p i j z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartGramOnE_contDiffOn_of_contMDiffOn (g n) (hg n).contMDiffOn p i j
  have hgC₀ (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (g₀ z.1) p i j z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartGramOnE_contDiffOn_of_contMDiffOn g₀ hg₀.contMDiffOn p i j
  have hA := mapCInfConvergence_joint_chartInvGram g g₀ p hu htarget hgC hgC₀ hconv
  have hΓ := mapCInfConvergence_joint_chartChristoffel g g₀ p hu htarget hgC hgC₀ hconv
  have hAs (n : ℕ) (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g n z.1) p i j z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn (g n) (hg n).contMDiffOn p i j
  have hAs₀ (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g₀ z.1) p i j z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartInvGramOnE_contDiffOn_of_contMDiffOn g₀ hg₀.contMDiffOn p i j
  have hΓs (n : ℕ) (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (g n z.1) p i j k z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn (g n) (hg n).contMDiffOn hJ.uniqueDiffOn p i j k
  have hΓs₀ (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartChristoffel (g₀ z.1) p i j k z.2) U := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffelOnE_contDiffOn_of_contMDiffOn g₀ hg₀.contMDiffOn hJ.uniqueDiffOn p i j k
  have hfc : ContDiffOn ℝ ∞ (fun z : ℝ × E => scalarOnE (I := I) p f z.2) U := by
    exact scalarOnE_contDiffOn_prod (I := I) (P := ℝ) (f := fun _ => f) p
      ((hf.comp contMDiff_snd).contMDiffOn (s := J ×ˢ univ))
  have hjets := mapCInfConvergence_joint_laplacian g g₀ (fun _ _ => f) (fun _ => f) p hu
    htarget hA hAs hAs₀ (mapCInfConvergence_const _) (fun _ => hfc) hfc hΓ hΓs hΓs₀
    (fun _ _ _ => hf) (fun _ _ => hf)
  let K := T ×ˢ ((extChartAt I p) '' tsupport f)
  have hK : IsCompact K := hT.prod (hc.image_of_continuousOn
    ((continuousOn_extChartAt p).mono hs))
  have hKU : K ⊆ U := prod_mono hTJ (image_subset_iff.mpr fun x hx =>
    (extChartAt I p).map_source (hs hx))
  have hL₀ := leviCivitaLaplacian_continuousOn_of_contMDiffOn g₀ hg₀.contMDiffOn hJ.uniqueDiffOn hf
  have hL' := hL₀.mono (Set.prod_mono hTJ (subset_univ (tsupport f)))
  obtain ⟨B, hB⟩ := (hT.prod hc).exists_bound_of_continuousOn hL'
  let C : ℝ≥0 := ⟨max (B+1) 0, le_max_right _ _⟩
  have hev := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_of_cPConvergence (hjets K hK hKU 0)) 1 zero_lt_one
  refine ⟨C, hev.mono fun n hn t ht x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have h := hn (t, extChartAt I p x) ⟨ht, mem_image_of_mem _ hx⟩
    rw [dist_comm] at h
    change dist
      (laplacian (LeviCivita (g n t)) (g n t) f ((extChartAt I p).symm ((extChartAt I p) x)))
      (laplacian (LeviCivita (g₀ t)) (g₀ t) f ((extChartAt I p).symm ((extChartAt I p) x)))
        < 1 at h
    rw [(extChartAt I p).left_inv (hs hx)] at h
    have hb : ‖laplacian (LeviCivita (g₀ t)) (g₀ t) f x‖ ≤ B := hB (t,x) ⟨ht,hx⟩
    change |laplacian _ (g n t) f x| ≤ max (B+1) 0
    rw [← Real.norm_eq_abs]
    exact (norm_le_norm_add_const_of_dist_le h.le).trans
      (by linarith [le_max_left (B+1) (0 : ℝ)])
  · have h := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g n t)) (g n t)
      (notMem_tsupport_iff_eventuallyEq.mp hx)).1
    simpa only [h, abs_zero] using C.coe_nonneg

end BryantBlueprint.SteadyTranslation
