/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionJointAction
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialJointParameter
import RicciFlow.Analysis.Heat.Evolving.NormalSmoothDataInitial

/-!
# Joint initial-time continuity of finite observations

The actual corrected solution retains its finite spatial observations
continuously on the whole closed time triangle, including the diagonal.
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

/-- Finite-order observations of the actual corrected solution are jointly
continuous in both original times on their closed ordered triangle. -/
theorem NormalParametrixAtlas.continuousDataSolution_finite_joint_observations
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
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∃ hS : ∀ p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val},
        ContMDiff I 𝓘(ℝ, ℝ) m
          (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ),
      Continuous (fun p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val} =>
        finiteChartJetObservation d.cores m
          (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ) (hS p)) := by
  let P := {w : Icc a z × Icc a z // w.1.val ≤ w.2.val}
  obtain ⟨hA, hcA⟩ := d.correctionAction_joint_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀ φ hφ.continuous
  let f (r : ℝ) (p : P) := d.correctionAction b q₀ g Q N a z p.val.1.val r φ
  have hf (r : ℝ) (hr : r ∈ Icc a z) (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m (f r p) :=
    hA (⟨r, hr⟩, p.val.1)
  have hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores m
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)) := by
    have hk : Continuous (fun w : Icc a z × P => (w.1, w.2.val.1)) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).fst)
    have hh := hcA.comp hk
    exact hh
  obtain ⟨hV, hcV⟩ := d.heatPotential_variable_endpoints_observations b g hJ₀ hJ hg Q N m
    hKJ hJJ₀ f hf hc (fun p : P => p.val.1.val) (fun p : P => p.val.2.val)
    (continuous_subtype_val.comp continuous_subtype_val.fst)
    (continuous_subtype_val.comp continuous_subtype_val.snd)
    (fun p => p.val.1.property) (fun p => p.val.2.property) (fun p => p.property)
  have hU (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.extendedAction b g Q N p.val.1.val p.val.2.val φ) :=
    d.contMDiff_extendedAction b g Q hJ N m φ hφ (hKJ p.val.2.property) p.property
  have hcU : Continuous (fun p : P => finiteChartJetObservation d.cores m
      (d.extendedAction b g Q N p.val.1.val p.val.2.val φ) (hU p)) := by
    have hh := (d.continuousOn_extendedOperatorChartJet b g hJ₀ hg Q hJ hJJ₀ N m
      isCompact_Icc hKJ φ hφ).comp_continuous
        ((continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
          (continuous_subtype_val.comp continuous_subtype_val.snd))
        (fun p : P => ⟨p.val.1.property, p.val.2.property, p.property⟩)
    exact hh.congr (fun p => (d.observation_extendedAction b g Q hJ N m φ hφ
      (hKJ p.val.2.property) p.property (hU p)).symm)
  have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ) :=
    (hU p).add (hV p)
  refine ⟨hS, (hcU.add hcV).congr ?_⟩
  intro p
  exact (finiteChartJetObservation_add d.cores m _ _ (hU p) (hV p)).symm

/-- Smooth initial data give all finite spatial observations jointly in
both times for one fixed classical truncation, by actual solution uniqueness. -/
theorem NormalParametrixAtlas.continuousDataSolution_smooth_joint_observations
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
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ hS : ∀ p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val},
        ContMDiff I 𝓘(ℝ, ℝ) m
          (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ),
      Continuous (fun p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val} =>
        finiteChartJetObservation d.cores m
          (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ) (hS p)) := by
  let P := {w : Icc a z × Icc a z // w.1.val ≤ w.2.val}
  let N' := m + Module.finrank ℝ E + 4
  have hN' : (m : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hN₂' : (2 : ℝ) < (N' : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simp only [N', Nat.cast_add, Nat.cast_ofNat]
    have hm := Nat.cast_nonneg (α := ℝ) m
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  obtain ⟨hS', hc⟩ := d.continuousDataSolution_finite_joint_observations b q₀ g hJ₀ hJ hg Q hQ
    hN' hKJ hJJ₀ φ (hφ.of_le (by simp))
  have he (p : P) : d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ =
      d.continuousDataSolution b q₀ g Q N' a z p.val.1.val p.val.2.val φ := by
    by_cases hsz : p.val.1.val < z
    · funext x
      exact d.continuousDataSolution_unique b q₀ g hJ₀ hJ hg Q hQ hN₂' hKJ hJJ₀
        p.val.1.property hsz φ hφ.continuous
        (fun r => d.continuousDataSolution b q₀ g Q N a z p.val.1.val r φ)
        (d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg Q hQ hN
          hKJ hJJ₀ p.val.1.property hsz φ hφ.continuous)
        p.val.2.val ⟨p.property, p.val.2.property.2⟩ x
    · have hst : p.val.2.val = p.val.1.val :=
        le_antisymm (p.val.2.property.2.trans (le_of_not_gt hsz)) p.property
      rw [hst, d.continuousDataSolution_initial b q₀ g Q N a z p.val.1.val φ,
        d.continuousDataSolution_initial b q₀ g Q N' a z p.val.1.val φ]
  have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ) :=
    (hS' p).congr (fun x => congrFun (he p) x)
  exact ⟨hS, hc.congr (fun p =>
    finiteChartJetObservation_congr d.cores m (hS' p) (hS p) (he p).symm)⟩

end HeatParametrix
