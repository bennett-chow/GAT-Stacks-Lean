/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionTimeTriangle
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreSmoothSolutions
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Topology.FiberBundle.Hausdorff
import RicciFlow.Analysis.Manifold.ChartJetContinuity

/-!
# Finite spatial jets of the actual propagator on the closed time triangle

Continuity holds in every finite family of compact chart cores, hence in the
full finite-order topology on the closed manifold. The earlier-time diagonal
limit retains a fixed terminal time.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry ChartedSpace
open HeatParametrix DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- On the closed time triangle, the actual heat propagator of finite-smooth
initial data is continuous in every finite compact-core spatial jet norm. -/
theorem IsEvolvingHeatKernel.continuous_finiteChartJet_time_triangle
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a ≤ b) {ι : Type*} [Finite ι] (C : ι → CompactPreferredChartCore I M)
    (m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∃ hU : ∀ p : {st : ℝ × ℝ // st.1 ∈ Icc a b ∧ st.2 ∈ Icc a b ∧ st.1 ≤ st.2},
        ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K p.val.1 φ p.val.2),
      Continuous (fun p => finiteChartJetObservation C m
        (kernelEvolution g K p.val.1 φ p.val.2) (hU p)) := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b
    hab g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG (fun _ _ => 0)
    contMDiffOn_const hcollar
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := m + Module.finrank ℝ E + 4
  have hNm : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    push_cast
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    push_cast
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith
  let L := d.kernelFunction basis (g a) G (fun _ _ => 0) N a b
  have hc : IsClassicalHeatKernelCore g a b L :=
    (d.kernelFunction_classical_core basis (g a) G isOpen_Ioo isOpen_Ioo hG hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_metric (fun t ht => (he t ht).symm)
  let P := {st : ℝ × ℝ // st.1 ∈ Icc a b ∧ st.2 ∈ Icc a b ∧ st.1 ≤ st.2}
  have hevol (p : P) : kernelEvolution g K p.val.1 φ p.val.2 =
      d.continuousDataSolution basis (g a) G (fun _ _ => 0) N a b p.val.1 p.val.2 φ := by
    by_cases hst : p.val.1 = p.val.2
    · rw [hst,
        d.continuousDataSolution_initial basis (g a) G (fun _ _ => 0) N a b p.val.2 φ]
      exact funext (kernelEvolution_self g K p.val.2 φ)
    have hlt : p.val.1 < p.val.2 := lt_of_le_of_ne p.property.2.2 hst
    have hs : p.val.1 ∈ Ico a b := ⟨p.property.1.1, hlt.trans_le p.property.2.1.2⟩
    funext y
    calc
      _ = kernelEvolution g L p.val.1 φ p.val.2 y :=
        hc.uniqueContinuousData p.val.1 hs φ hφ.continuous _
          (hK.solvesContinuousData p.val.1 hs φ hφ.continuous)
          p.val.2 ⟨p.property.2.2, p.property.2.1.2⟩ y
      _ = _ := by
        rw [← kernelEvolution_congr_metric (he p.val.1 p.property.1) L φ]
        exact d.kernelEvolution_eq_solution basis (g a) G isOpen_Ioo isOpen_Ioo hG
          (fun _ _ => 0) contMDiffOn_const (lt_trans (by norm_num) hN) hKJ
          (Ioo_subset_Icc_self.trans hcollar) p.property.1
          ⟨p.property.2.2, p.property.2.1.2⟩ φ hφ.continuous y
  obtain ⟨hU, hcU⟩ := d.continuousDataSolution_time_triangle basis (g a) G
    isOpen_Ioo isOpen_Ioo hG (fun _ _ => 0) contMDiffOn_const
    hNm hKJ (Ioo_subset_Icc_self.trans hcollar) φ hφ
  have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K p.val.1 φ p.val.2) := by
    rw [hevol p]
    exact hU p
  refine ⟨hS, ?_⟩
  have hcC := continuous_finiteChartJetObservation_of_cover C d.cores d.cover m
    (fun p : P => d.continuousDataSolution basis (g a) G (fun _ _ => 0) N a b
      p.val.1 p.val.2 φ) hU hcU
  apply hcC.congr
  intro p
  exact finiteChartJetObservation_congr C m (hU p) (hS p) (hevol p).symm

/-- The actual heat propagator tends to its datum in every finite spatial
jet norm as the earlier time approaches a fixed terminal time. In particular,
order one gives the uniform C1 trace used in the nondegeneracy argument. -/
theorem IsEvolvingHeatKernel.tendsto_finiteChartJet_earlier
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ∈ Icc a b) {ι : Type*} [Finite ι] (C : ι → CompactPreferredChartCore I M)
    (m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∃ hU : ∀ s ∈ Icc a T, ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ T),
      Tendsto (finiteChartJetFamily C m (Icc a T) (fun s => kernelEvolution g K s φ T) hU)
        (𝓝[Icc a T] T) (𝓝 (finiteChartJetObservation C m φ hφ)) := by
  obtain ⟨hU, hcU⟩ := hK.continuous_finiteChartJet_time_triangle hg (hT.1.trans hT.2) C m φ hφ
  let P := {st : ℝ × ℝ // st.1 ∈ Icc a b ∧ st.2 ∈ Icc a b ∧ st.1 ≤ st.2}
  let j : Icc a T → P := fun s =>
    ⟨(s.val, T), ⟨s.property.1, s.property.2.trans hT.2⟩, hT, s.property.2⟩
  have hj : Continuous j := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hS (s : ℝ) (hs : s ∈ Icc a T) : ContMDiff I 𝓘(ℝ, ℝ) m
      (kernelEvolution g K s φ T) := hU (j ⟨s, hs⟩)
  have hc : ContinuousOn (finiteChartJetFamily C m (Icc a T)
      (fun s => kernelEvolution g K s φ T) hS) (Icc a T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (hcU.comp hj).congr
    intro s
    exact (finiteChartJetFamily_eq C m (Icc a T) _ hS s.property
      (hS s.val s.property)).symm
  have he : finiteChartJetFamily C m (Icc a T)
      (fun s => kernelEvolution g K s φ T) hS T = finiteChartJetObservation C m φ hφ := by
    rw [finiteChartJetFamily_eq C m (Icc a T) _ hS ⟨hT.1, le_rfl⟩
      (hS T ⟨hT.1, le_rfl⟩)]
    exact finiteChartJetObservation_congr C m _ hφ (funext (kernelEvolution_self g K T φ))
  refine ⟨hS, ?_⟩
  simpa only [ContinuousWithinAt, he] using hc T ⟨hT.1, le_rfl⟩

end RicciFlow.Analysis.Heat.Evolving
