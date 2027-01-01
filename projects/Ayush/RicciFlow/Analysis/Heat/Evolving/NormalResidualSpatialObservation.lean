/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualKernel
import RicciFlow.Analysis.Manifold.ChartJetManifoldParameter

/-!
# Actual spatial observations of the geometric residual

The original finite joint regularity gives finite spatial slices and continuous
actual chart observations while both time variables and the pole vary. All
statements use the original residual and the retained finite chart cores.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Both times and the earlier pole may vary jointly in the genuine finite
spatial residual family. -/
theorem NormalParametrixAtlas.contMDiffOn_residualKernel_spatial_family
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).prod I) 𝓘(ℝ, ℝ) m
      (fun w : (ℝ × (ℝ × M)) × M =>
        normalResidualKernel g Q d.coefficients d.domain d.radius N (w.1.1, w.2) w.1.2)
      ((J ×ˢ univ) ×ˢ univ) := by
  have hc : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) m
      (fun w : (ℝ × (ℝ × M)) × M => ((w.1.1, w.2), w.1.2)) :=
    (contMDiff_fst.fst.prodMk contMDiff_snd).prodMk contMDiff_fst.snd
  exact (d.contMDiffOn_residualKernel b g hJ₀ hJ hg Q hQ hN).comp hc.contMDiffOn
    (fun _ hw => hw.1.1)

/-- Actual finite residual slices have continuous retained chart observations
jointly in both original times and the original geometric pole. -/
theorem NormalParametrixAtlas.residualKernel_spatial_observations
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ∃ hR : ∀ p : ℝ × (ℝ × M), p ∈ J ×ˢ univ → ContMDiff I 𝓘(ℝ, ℝ) m
        (fun x => normalResidualKernel g Q d.coefficients d.domain d.radius N (p.1, x) p.2),
      ContinuousOn (finiteChartJetFamily d.cores m (J ×ˢ univ)
        (fun p x => normalResidualKernel g Q d.coefficients d.domain d.radius N (p.1, x) p.2)
        hR) (J ×ˢ univ) := by
  have hj := d.contMDiffOn_residualKernel_spatial_family b g hJ₀ hJ hg Q hQ hN
  have hR : ∀ p : ℝ × (ℝ × M), p ∈ J ×ˢ univ → ContMDiff I 𝓘(ℝ, ℝ) m
      (fun x => normalResidualKernel g Q d.coefficients d.domain d.radius N (p.1, x) p.2) := by
    intro p hp
    exact contMDiff_manifold_parameter_slice (J := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))
      (f := fun p x => normalResidualKernel g Q d.coefficients d.domain d.radius N (p.1, x) p.2)
      hj hp
  exact ⟨hR, continuousOn_finiteChartJetFamily_of_manifold_contMDiff d.cores m
    (hJ.prod isOpen_univ) _ hR hj⟩

/-- Restricting the genuine residual family to closed time carriers preserves
continuity of every actual spatial observation through the stated order. -/
theorem NormalParametrixAtlas.residualKernel_spatial_observations_on_slab
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    ∃ hR : ∀ t ∈ Icc a z, ∀ q : ℝ × M, ContMDiff I 𝓘(ℝ, ℝ) m
        (fun x => normalResidualKernel g Q d.coefficients d.domain d.radius N (t, x) q),
      Continuous (fun w : Icc a z × (Icc a z × M) => finiteChartJetObservation d.cores m
        (fun x => normalResidualKernel g Q d.coefficients d.domain d.radius N
          (w.1.val, x) (w.2.1.val, w.2.2))
        (hR w.1.val w.1.property (w.2.1.val, w.2.2))) := by
  obtain ⟨hR, hc⟩ := d.residualKernel_spatial_observations b g hJ₀ hJ hg Q hQ hN
  let hR' := fun t ht q => hR (t, q) ⟨hKJ ht, mem_univ _⟩
  refine ⟨hR', ?_⟩
  have hh := hc.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk continuous_snd.snd))
    (fun w : Icc a z × (Icc a z × M) => ⟨hKJ w.1.property, mem_univ _⟩)
  apply hh.congr
  intro w
  exact finiteChartJetFamily_eq d.cores m (J ×ˢ univ) _ hR
    ⟨hKJ w.1.property, mem_univ _⟩ (hR' w.1.val w.1.property (w.2.1.val, w.2.2))

end HeatParametrix
