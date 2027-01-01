/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.AtlasDirectionalLaplacian
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! Joint time-space regularity of the actual coefficients in the finite
fixed-field expression for a varying geometric Laplacian. -/

noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem chart_family_comp (p : M) {J : Set ℝ} {F : ℝ × E → ℝ}
    (hF : ContDiffOn ℝ ∞ F (J ×ˢ interior (extChartAt I p).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => F (z.1, extChartAt I p z.2))
      (J ×ˢ (chartAt H p).source) := by
  rintro ⟨r, x⟩ ⟨hr, hx⟩
  have hmap : MapsTo (fun z : ℝ × M => (z.1, extChartAt I p z.2))
      (J ×ˢ (chartAt H p).source) (J ×ˢ interior (extChartAt I p).target) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    rw [(isOpen_extChartAt_target p).interior_eq]
    exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hz.2)
  have hchart : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun z : ℝ × M => extChartAt I p z.2) (J ×ˢ (chartAt H p).source) (r, x) :=
    ((contMDiffAt_extChartAt' hx).comp (r, x) contMDiffAt_snd).contMDiffWithinAt
  have hpair : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun z : ℝ × M => (z.1, extChartAt I p z.2))
      (J ×ˢ (chartAt H p).source) (r, x) := by
    have h := (contMDiffWithinAt_fst (I := 𝓘(ℝ, ℝ)) (J := I)
      (s := J ×ˢ (chartAt H p).source) (p := (r, x))).prodMk hchart
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact (hF _ (hmap ⟨hr, hx⟩)).contMDiffWithinAt.comp (r, x) hpair hmap

omit [I.Boundaryless] in
private theorem cutoff_family (p : M) {J : Set ℝ} {F : ℝ × M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F
      (J ×ˢ (chartAt H p).source)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => chartAtlasPOU I M p z.2 * F z) (J ×ˢ univ) := by
  rintro ⟨r, x⟩ hx
  by_cases hs : x ∈ tsupport (chartAtlasPOU I M p)
  · have hc := chartAtlasPOU_isSubordinate I M p hs
    have hlocal := hF (r, x) ⟨hx.1, hc⟩
    have hn : J ×ˢ (chartAt H p).source ∈ 𝓝[J ×ˢ (univ : Set M)] (r, x) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto (r, x))
          ((chartAt H p).open_source.mem_nhds hc))] with z hz hzc
      exact ⟨hz.1, hzc⟩
    have hweight : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => chartAtlasPOU I M p z.2) :=
      (chartAtlasPOU I M p).contMDiff.comp contMDiff_snd
    exact hweight.contMDiffAt.contMDiffWithinAt.mul (hlocal.mono_of_mem_nhdsWithin hn)
  · have he : (fun z : ℝ × M => chartAtlasPOU I M p z.2 * F z) =ᶠ[𝓝 (r, x)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [(continuous_snd.tendsto (r, x))
        (notMem_tsupport_iff_eventuallyEq.mp hs)] with z hz
      change chartAtlasPOU I M p z.2 = 0 at hz
      rw [hz, zero_mul]
    exact (contMDiffAt_const.congr_of_eventuallyEq he).contMDiffWithinAt

/-- The principal coefficients of a smooth metric family are jointly smooth,
with time derivatives understood within the prescribed time set. -/
theorem atlasLaplacianPrincipal_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (p : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => atlasLaplacianPrincipal (g z.1) p i j z.2) (J ×ˢ univ) := by
  have h := chart_family_comp p (chartInvGramOnE_contDiffOn_of_contMDiffOn g hg p i j)
  apply cutoff_family p
  apply h.congr
  intro z hz
  change chartInvGramMatrix (g z.1) p z.2 i j =
    chartInvGramMatrix (g z.1) p ((extChartAt I p).symm (extChartAt I p z.2)) i j
  rw [(extChartAt I p).left_inv (by simpa only [extChartAt_source] using hz.2)]

/-- The Christoffel correction coefficients also vary jointly smoothly.
The unique-differentiability condition includes nondegenerate closed intervals. -/
theorem atlasLaplacianCorrection_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (p : M) (i j l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => atlasLaplacianCorrection (g z.1) p i j l z.2) (J ×ˢ univ) := by
  have hi := chart_family_comp p (chartInvGramOnE_contDiffOn_of_contMDiffOn g hg p i j)
  have hc := chart_family_comp p (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ p i j l)
  apply cutoff_family p
  apply (hi.mul hc).congr
  intro z hz
  change chartInvGramMatrix (g z.1) p z.2 i j * _ =
    chartInvGramMatrix (g z.1) p ((extChartAt I p).symm (extChartAt I p z.2)) i j * _
  rw [(extChartAt I p).left_inv (by simpa only [extChartAt_source] using hz.2)]

end RicciFlow.Geometry
