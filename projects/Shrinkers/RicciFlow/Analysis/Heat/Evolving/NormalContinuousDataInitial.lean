/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalContinuousDataSolution

/-!
# The actual continuous-data solution has its initial trace

The original solution is continuous in the retained C0 observation space on
the entire original closed time interval. Its initial observation is exactly
that of the original continuous input. No derivative of the input is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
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

/-- The actual solution for continuous data is continuous in C0 through
both endpoints, and its genuine initial limit is the original input. -/
theorem NormalParametrixAtlas.continuousDataSolution_initial_trace
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : Continuous φ) :
    ∃ hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ)
        (d.continuousDataSolution b q₀ g Q N a z s t φ),
      ContinuousOn (finiteChartJetFamily d.cores 0 (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS) (Icc s z) ∧
      Tendsto (finiteChartJetFamily d.cores 0 (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS)
        (𝓝[Icc s z] s) (𝓝 (finiteChartJetObservation d.cores 0 φ
          (contMDiff_zero_iff.mpr hφ))) := by
  have hφ₀ : ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) φ := contMDiff_zero_iff.mpr hφ
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨_, hA, hcA⟩ := d.correctionAction_regular b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (N := N) (by simpa only [Nat.cast_zero] using hN) hKJ hJJ₀ hs φ hφ
  let f := fun r => d.correctionAction b q₀ g Q N a z s r φ
  have hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (f r) :=
    fun r hr => hA r (hsub hr)
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores 0
      (f r.val) (hf r.val r.property)) :=
    hcA.comp (continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property))
  obtain ⟨hV, hcV, _⟩ := d.heatPotential_continuous_and_initial_derivative b g hJ₀ hg Q
    hJ hJJ₀ N 0 hsz (hsub.trans hKJ) f hf hc
  have hU : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ)
      (d.extendedAction b g Q N s t φ) :=
    fun t ht => d.contMDiff_extendedAction b g Q hJ N 0 φ hφ₀ (hKJ (hsub ht)) ht.1
  have hcU : ContinuousOn (finiteChartJetFamily d.cores 0 (Icc s z)
      (fun t => d.extendedAction b g Q N s t φ) hU) (Icc s z) := by
    have h := (d.continuousOn_extendedOperatorChartJet b g hJ₀ hg Q hJ hJJ₀ N 0
      isCompact_Icc hKJ φ hφ₀).comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hs, hsub ht, ht.1⟩)
    apply h.congr
    intro t ht
    rw [finiteChartJetFamily_eq d.cores 0 (Icc s z) _ hU ht (hU t ht)]
    exact d.observation_extendedAction b g Q hJ N 0 φ hφ₀ (hKJ (hsub ht)) ht.1 (hU t ht)
  have hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ)
      (d.continuousDataSolution b q₀ g Q N a z s t φ) :=
    fun t ht => (hU t ht).add (hV t ht)
  have hcS : ContinuousOn (finiteChartJetFamily d.cores 0 (Icc s z)
      (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS) (Icc s z) := by
    apply (hcU.add hcV).congr
    intro t ht
    simp only [Pi.add_apply]
    rw [finiteChartJetFamily_eq d.cores 0 (Icc s z) _ hS ht (hS t ht),
      finiteChartJetFamily_eq d.cores 0 (Icc s z) _ hU ht (hU t ht),
      finiteChartJetFamily_eq d.cores 0 (Icc s z) _ hV ht (hV t ht)]
    exact finiteChartJetObservation_add d.cores 0 _ _ (hU t ht) (hV t ht)
  refine ⟨hS, hcS, ?_⟩
  have he : finiteChartJetFamily d.cores 0 (Icc s z)
      (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS s =
      finiteChartJetObservation d.cores 0 φ hφ₀ := by
    rw [finiteChartJetFamily_eq d.cores 0 (Icc s z) _ hS
      ⟨le_rfl, hsz.le⟩ (hS s ⟨le_rfl, hsz.le⟩)]
    exact finiteChartJetObservation_congr d.cores 0 _ hφ₀
      (d.continuousDataSolution_initial b q₀ g Q N a z s φ)
  simpa only [ContinuousWithinAt, he] using hcS s ⟨le_rfl, hsz.le⟩

end HeatParametrix
