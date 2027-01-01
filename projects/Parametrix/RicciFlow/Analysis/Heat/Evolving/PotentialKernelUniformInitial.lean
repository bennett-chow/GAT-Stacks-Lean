/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionUniformInitial
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelSmoothSolutions
import RicciFlow.Analysis.Manifold.ChartJetComparison

/-!
# Uniform actual kernel initial traces in arbitrary finite chart norms

The same original kernel attains smooth data uniformly in the initial time
in every prescribed finite preferred-chart observation norm. The proof uses
an actual normal construction and exact uniqueness, then chart comparison.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix RicciFlow.Analysis.Parabolic DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- Every actual classical potential kernel attains smooth data uniformly
in the two admissible times in any finite preferred-chart observation norm.
Only local smooth coefficient hypotheses on the original slab are used. -/
theorem IsClassicalPotentialKernelCore.uniform_smooth_initial_innerProduct
    [NeZero (Module.finrank ℝ E)]
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    {ι : Type*} [Fintype ι] (C : ι → CompactPreferredChartCore I M) (m : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ hS : ∀ p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val},
        ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K p.val.1.val φ p.val.2.val),
      ∀ ε > 0, ∃ δ > 0, ∀ p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val},
        p.val.2.val - p.val.1.val < δ →
        ‖finiteChartJetObservation C m (kernelEvolution g K p.val.1.val φ p.val.2.val) (hS p) -
          finiteChartJetObservation C m φ (hφ.of_le (by simp))‖ < ε := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨η, hη, G, hG, heG⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - η / 2) (z + η / 2) ⊆ Ioo (a - η) (z + η) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG Qext
    hQext.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - η / 2) (z + η / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K₀ := d.kernelFunction basis (g a) G Qext N a z
  have hK₀ : IsClassicalPotentialKernelCore g Q a z K₀ :=
    (d.kernelFunction_potential_core basis (g a) G isOpen_Ioo isOpen_Ioo hG
      Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_coefficients
        (fun t ht => (heG t ht).symm) (fun t ht => (heQ ht).symm)
  let P := {w : Icc a z × Icc a z // w.1.val ≤ w.2.val}
  have he (p : P) : kernelEvolution g K p.val.1.val φ p.val.2.val =
      d.continuousDataSolution basis (g a) G Qext N a z p.val.1.val p.val.2.val φ := by
    by_cases hsz : p.val.1.val < z
    · funext x
      have hs : p.val.1.val ∈ Ico a z := ⟨p.val.1.property.1, hsz⟩
      have ht : p.val.2.val ∈ Icc p.val.1.val z := ⟨p.property, p.val.2.property.2⟩
      rw [hK₀.uniqueContinuousData p.val.1.val hs φ hφ.continuous _
        (hK.solvesContinuousData p.val.1.val hs φ hφ.continuous) p.val.2.val ht x]
      rw [← kernelEvolution_congr_metric (heG p.val.1.val p.val.1.property) K₀ φ]
      exact d.kernelEvolution_eq_solution basis (g a) G isOpen_Ioo isOpen_Ioo hG Qext
        hQext.contMDiffOn (lt_trans (by norm_num) hN) hKJ
        (Ioo_subset_Icc_self.trans hcollar) p.val.1.property ht φ hφ.continuous x
    · have hst : p.val.2.val = p.val.1.val :=
        le_antisymm (p.val.2.property.2.trans (le_of_not_gt hsz)) p.property
      rw [hst, d.continuousDataSolution_initial]
      funext x
      simp [kernelEvolution]
  obtain ⟨hS₀, _, hmod⟩ := d.continuousDataSolution_uniform_smooth_initial basis (g a) G
    isOpen_Ioo isOpen_Ioo hG Qext hQext.contMDiffOn (m := m) hN hKJ
    (Ioo_subset_Icc_self.trans hcollar) φ hφ
  have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (kernelEvolution g K p.val.1.val φ p.val.2.val) :=
    (hS₀ p).congr (fun x => congrFun (he p) x)
  obtain ⟨D, hD, hbound⟩ := exists_finiteChartJetObservation_norm_le C d.cores d.cover m
  refine ⟨hS, ?_⟩
  intro ε hε
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  obtain ⟨δ, hδ, hδmod⟩ := hmod (ε / D) (div_pos hε hD0)
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ := hφ.of_le (by simp)
  have hb := hbound (kernelEvolution g K p.val.1.val φ p.val.2.val - φ) ((hS p).sub hφm)
  rw [finiteChartJetObservation_sub C m _ _ (hS p) hφm,
    finiteChartJetObservation_sub d.cores m _ _ (hS p) hφm] at hb
  have heobs := finiteChartJetObservation_congr d.cores m (hS p) (hS₀ p) (he p)
  rw [heobs] at hb
  exact hb.trans_lt ((mul_lt_mul_of_pos_left (hδmod p hp) hD0).trans_eq
    (mul_div_cancel₀ ε (ne_of_gt hD0)))

end RicciFlow.Analysis.Heat.Evolving
