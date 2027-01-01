/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionActionJoint
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialJointParameter
import RicciFlow.Analysis.Heat.Evolving.NormalContinuousDataSolution
import RicciFlow.Analysis.Manifold.ChartJetDifferential

/-!
# Joint finite-order continuity of the constructed heat solution

The actual solution varies continuously in spatial jet norm over the closed
time triangle, allowing its initial time to approach its terminal time.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry ChartedSpace
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Topology Manifold

namespace HeatParametrix

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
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

/-- The actual constructed solution on the entire closed time triangle is
continuous in the spatial jet norm of the prescribed finite order. -/
theorem NormalParametrixAtlas.continuousDataSolution_time_triangle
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
    ∃ hS : ∀ p : {st : ℝ × ℝ // st.1 ∈ Icc a z ∧ st.2 ∈ Icc a z ∧ st.1 ≤ st.2},
        ContMDiff I 𝓘(ℝ, ℝ) m
          (d.continuousDataSolution b q₀ g Q N a z p.val.1 p.val.2 φ),
      Continuous (fun p => finiteChartJetObservation d.cores m
        (d.continuousDataSolution b q₀ g Q N a z p.val.1 p.val.2 φ) (hS p)) := by
  let P := {st : ℝ × ℝ // st.1 ∈ Icc a z ∧ st.2 ∈ Icc a z ∧ st.1 ≤ st.2}
  let lo : P → ℝ := fun p => p.val.1
  let hi : P → ℝ := fun p => p.val.2
  have hlo : Continuous lo := continuous_fst.comp continuous_subtype_val
  have hhi : Continuous hi := continuous_snd.comp continuous_subtype_val
  obtain ⟨hA, hcA⟩ := d.correctionAction_joint_observations b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀ φ hφ.continuous
  let f (r : ℝ) (p : P) := d.correctionAction b q₀ g Q N a z (lo p) r φ
  have hf : ∀ r ∈ Icc a z, ∀ p : P, ContMDiff I 𝓘(ℝ, ℝ) m (f r p) :=
    fun r hr p => hA (⟨r, hr⟩, ⟨lo p, p.property.1⟩)
  let j : Icc a z × P → Icc a z × Icc a z :=
    fun w => (w.1, ⟨lo w.2, w.2.property.1⟩)
  have hj : Continuous j :=
    continuous_fst.prodMk ((hlo.comp continuous_snd).subtype_mk _)
  have hcf := hcA.comp hj
  change Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores m
    (f w.1.val w.2) (hf w.1.val w.1.property w.2)) at hcf
  obtain ⟨hV, hcV⟩ := d.heatPotential_variable_endpoints_observations b g hJ₀ hJ hg Q
    N m hKJ hJJ₀ f hf hcf lo hi hlo hhi
      (fun p => p.property.1) (fun p => p.property.2.1) (fun p => p.property.2.2)
  have hU (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m (d.extendedAction b g Q N (lo p) (hi p) φ) :=
    d.contMDiff_extendedAction b g Q hJ N m φ hφ
      (hKJ p.property.2.1) p.property.2.2
  have hcU : Continuous (fun p : P => finiteChartJetObservation d.cores m
      (d.extendedAction b g Q N (lo p) (hi p) φ) (hU p)) := by
    have h := (d.continuousOn_extendedOperatorChartJet b g hJ₀ hg Q hJ hJJ₀ N m
      isCompact_Icc hKJ φ hφ).comp_continuous continuous_subtype_val (fun p => p.property)
    exact h.congr (fun p => (d.observation_extendedAction b g Q hJ N m φ hφ
      (hKJ p.property.2.1) p.property.2.2 (hU p)).symm)
  have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.continuousDataSolution b q₀ g Q N a z (lo p) (hi p) φ) := (hU p).add (hV p)
  refine ⟨hS, (hcU.add hcV).congr ?_⟩
  intro p
  exact (finiteChartJetObservation_add d.cores m _ _ (hU p) (hV p)).symm

/-- With terminal time fixed, the actual solution tends to the initial datum
in the finite spatial jet norm as the earlier time increases to it. -/
theorem NormalParametrixAtlas.continuousDataSolution_earlier_trace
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
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    {T : ℝ} (hT : T ∈ Icc a z) :
    ∃ hS : ∀ s ∈ Icc a T, ContMDiff I 𝓘(ℝ, ℝ) m
        (d.continuousDataSolution b q₀ g Q N a z s T φ),
      Tendsto (finiteChartJetFamily d.cores m (Icc a T)
        (fun s => d.continuousDataSolution b q₀ g Q N a z s T φ) hS)
        (𝓝[Icc a T] T) (𝓝 (finiteChartJetObservation d.cores m φ hφ)) := by
  obtain ⟨hU, hcU⟩ := d.continuousDataSolution_time_triangle b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀ φ hφ
  let P := {st : ℝ × ℝ // st.1 ∈ Icc a z ∧ st.2 ∈ Icc a z ∧ st.1 ≤ st.2}
  let j : Icc a T → P := fun s =>
    ⟨(s.val, T), ⟨s.property.1, s.property.2.trans hT.2⟩, hT, s.property.2⟩
  have hj : Continuous j := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hS (s : ℝ) (hs : s ∈ Icc a T) : ContMDiff I 𝓘(ℝ, ℝ) m
      (d.continuousDataSolution b q₀ g Q N a z s T φ) := hU (j ⟨s, hs⟩)
  have hc : ContinuousOn (finiteChartJetFamily d.cores m (Icc a T)
      (fun s => d.continuousDataSolution b q₀ g Q N a z s T φ) hS) (Icc a T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (hcU.comp hj).congr
    intro s
    exact (finiteChartJetFamily_eq d.cores m (Icc a T) _ hS s.property
      (hS s.val s.property)).symm
  have he : finiteChartJetFamily d.cores m (Icc a T)
      (fun s => d.continuousDataSolution b q₀ g Q N a z s T φ) hS T =
        finiteChartJetObservation d.cores m φ hφ := by
    rw [finiteChartJetFamily_eq d.cores m (Icc a T) _ hS ⟨hT.1, le_rfl⟩
      (hS T ⟨hT.1, le_rfl⟩)]
    exact finiteChartJetObservation_congr d.cores m _ hφ
      (d.continuousDataSolution_initial b q₀ g Q N a z T φ)
  refine ⟨hS, ?_⟩
  simpa only [ContinuousWithinAt, he] using hc T ⟨hT.1, le_rfl⟩

/-- The intrinsic source differential of the constructed solution approaches
that of the datum when the earlier time tends to the fixed terminal time. -/
theorem NormalParametrixAtlas.continuousDataSolution_directional_earlier_trace
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (1 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    {T : ℝ} (hT : T ∈ Icc a z) (x : M) (v : TangentSpace I x) :
    Tendsto (fun s => mvfderiv (I := I)
      (d.continuousDataSolution b q₀ g Q N a z s T φ) x v)
      (𝓝[Icc a T] T) (𝓝 (mvfderiv (I := I) φ x v)) := by
  obtain ⟨hU, hcU⟩ := d.continuousDataSolution_time_triangle b q₀ g hJ₀ hJ hg Q hQ
    (m := 1) (N := N) (by simpa using hN) hKJ hJJ₀ φ hφ
  let P := {st : ℝ × ℝ // st.1 ∈ Icc a z ∧ st.2 ∈ Icc a z ∧ st.1 ≤ st.2}
  have hcD := continuous_mvfderiv_of_firstJetObservations d.cores d.cover
    (fun p : P => d.continuousDataSolution b q₀ g Q N a z p.val.1 p.val.2 φ) hU hcU x v
  let j : Icc a T → P := fun s =>
    ⟨(s.val, T), ⟨s.property.1, s.property.2.trans hT.2⟩, hT, s.property.2⟩
  have hj : Continuous j := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hc : ContinuousOn (fun s => mvfderiv (I := I)
      (d.continuousDataSolution b q₀ g Q N a z s T φ) x v) (Icc a T) :=
    continuousOn_iff_continuous_domRestrict.mpr (hcD.comp hj)
  have he := d.continuousDataSolution_initial b q₀ g Q N a z T φ
  simpa only [ContinuousWithinAt, he] using hc T ⟨hT.1, le_rfl⟩

end HeatParametrix
