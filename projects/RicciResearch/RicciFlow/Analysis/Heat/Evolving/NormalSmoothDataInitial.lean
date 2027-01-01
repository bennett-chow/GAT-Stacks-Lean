/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionUniqueness

/-!
# Strong finite-order initial traces for the actual constructed solution

Finite regularity of the original input is retained through the initial time
in the actual chart observation norm. Smooth input gives every finite order
for the same fixed classical solution, by uniqueness across truncations.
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

/-- Finite Cm initial data are attained in the actual Cm observation norm,
with continuity on the entire original closed interval. -/
theorem NormalParametrixAtlas.continuousDataSolution_finite_initial_trace
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∃ hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m
        (d.continuousDataSolution b q₀ g Q N a z s t φ),
      ContinuousOn (finiteChartJetFamily d.cores m (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS) (Icc s z) ∧
      Tendsto (finiteChartJetFamily d.cores m (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS)
        (𝓝[Icc s z] s) (𝓝 (finiteChartJetObservation d.cores m φ
          hφ)) := by
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨_, hA, hcA⟩ := d.correctionAction_regular b q₀ g hJ₀ hJ hg Q hQ
    (m := m) (N := N) hN hKJ hJJ₀ hs φ hφ.continuous
  let f := fun r => d.correctionAction b q₀ g Q N a z s r φ
  have hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m (f r) :=
    fun r hr => hA r (hsub hr)
  have hc : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores m
      (f r.val) (hf r.val r.property)) :=
    hcA.comp (continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property))
  obtain ⟨hV, hcV, _⟩ := d.heatPotential_continuous_and_initial_derivative b g hJ₀ hg Q
    hJ hJJ₀ N m hsz (hsub.trans hKJ) f hf hc
  have hU : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m
      (d.extendedAction b g Q N s t φ) :=
    fun t ht => d.contMDiff_extendedAction b g Q hJ N m φ hφ (hKJ (hsub ht)) ht.1
  have hcU : ContinuousOn (finiteChartJetFamily d.cores m (Icc s z)
      (fun t => d.extendedAction b g Q N s t φ) hU) (Icc s z) := by
    have h := (d.continuousOn_extendedOperatorChartJet b g hJ₀ hg Q hJ hJJ₀ N m
      isCompact_Icc hKJ φ hφ).comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hs, hsub ht, ht.1⟩)
    apply h.congr
    intro t ht
    rw [finiteChartJetFamily_eq d.cores m (Icc s z) _ hU ht (hU t ht)]
    exact d.observation_extendedAction b g Q hJ N m φ hφ (hKJ (hsub ht)) ht.1 (hU t ht)
  have hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m
      (d.continuousDataSolution b q₀ g Q N a z s t φ) :=
    fun t ht => (hU t ht).add (hV t ht)
  have hcS : ContinuousOn (finiteChartJetFamily d.cores m (Icc s z)
      (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS) (Icc s z) := by
    apply (hcU.add hcV).congr
    intro t ht
    simp only [Pi.add_apply]
    rw [finiteChartJetFamily_eq d.cores m (Icc s z) _ hS ht (hS t ht),
      finiteChartJetFamily_eq d.cores m (Icc s z) _ hU ht (hU t ht),
      finiteChartJetFamily_eq d.cores m (Icc s z) _ hV ht (hV t ht)]
    exact finiteChartJetObservation_add d.cores m _ _ (hU t ht) (hV t ht)
  refine ⟨hS, hcS, ?_⟩
  have he : finiteChartJetFamily d.cores m (Icc s z)
      (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS s =
      finiteChartJetObservation d.cores m φ hφ := by
    rw [finiteChartJetFamily_eq d.cores m (Icc s z) _ hS
      ⟨le_rfl, hsz.le⟩ (hS s ⟨le_rfl, hsz.le⟩)]
    exact finiteChartJetObservation_congr d.cores m _ hφ
      (d.continuousDataSolution_initial b q₀ g Q N a z s φ)
  simpa only [ContinuousWithinAt, he] using hcS s ⟨le_rfl, hsz.le⟩

/-- Smooth initial data are attained in every finite observation norm by
one fixed classical construction. Neither the values nor its original order
are changed when the observation order increases. -/
theorem NormalParametrixAtlas.continuousDataSolution_smooth_initial_trace
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m
        (d.continuousDataSolution b q₀ g Q N a z s t φ),
      ContinuousOn (finiteChartJetFamily d.cores m (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS) (Icc s z) ∧
      Tendsto (finiteChartJetFamily d.cores m (Icc s z)
        (fun t => d.continuousDataSolution b q₀ g Q N a z s t φ) hS)
        (𝓝[Icc s z] s) (𝓝 (finiteChartJetObservation d.cores m φ
          (hφ.of_le (by simp)))) := by
  let N' := m + Module.finrank ℝ E + 4
  have hN' : (m : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    have hm := Nat.cast_nonneg (α := ℝ) m
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  obtain ⟨hK', hc, hd⟩ := d.continuousDataSolution_finite_initial_trace b q₀ g hJ₀ hJ hg Q hQ hN'
    hKJ hJJ₀ hs hsz φ (hφ.of_le (by simp))
  have he (t : ℝ) (ht : t ∈ Icc s z) (x : M) :
      d.continuousDataSolution b q₀ g Q N a z s t φ x =
      d.continuousDataSolution b q₀ g Q N' a z s t φ x :=
    d.continuousDataSolution_unique b q₀ g hJ₀ hJ hg Q hQ hN₂' hKJ hJJ₀ hs hsz φ hφ.continuous
      (fun r => d.continuousDataSolution b q₀ g Q N a z s r φ)
      (d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
        hs hsz φ hφ.continuous) t ht x
  have hK (t : ℝ) (ht : t ∈ Icc s z) : ContMDiff I 𝓘(ℝ, ℝ) m
      (fun x => d.continuousDataSolution b q₀ g Q N a z s t φ x) :=
    (hK' t ht).congr (he t ht)
  have hobs (k : ℕ)
      (h₁ : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) k
        (fun x => d.continuousDataSolution b q₀ g Q N a z s t φ x))
      (h₂ : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) k
        (fun x => d.continuousDataSolution b q₀ g Q N' a z s t φ x)) :
      finiteChartJetFamily d.cores k (Icc s z)
          (fun t x => d.continuousDataSolution b q₀ g Q N a z s t φ x) h₁ =
        finiteChartJetFamily d.cores k (Icc s z)
          (fun t x => d.continuousDataSolution b q₀ g Q N' a z s t φ x) h₂ := by
    funext t
    by_cases ht : t ∈ Icc s z
    · rw [finiteChartJetFamily_eq d.cores k (Icc s z) _ h₁ ht (h₁ t ht),
        finiteChartJetFamily_eq d.cores k (Icc s z) _ h₂ ht (h₂ t ht)]
      exact finiteChartJetObservation_congr d.cores k (h₁ t ht) (h₂ t ht) (funext (he t ht))
    · simp only [finiteChartJetFamily, dite_eq_right ht]
  refine ⟨hK, ?_, ?_⟩
  · rw [hobs m hK hK']
    exact hc
  · rw [hobs m hK hK']
    exact hd

end HeatParametrix
