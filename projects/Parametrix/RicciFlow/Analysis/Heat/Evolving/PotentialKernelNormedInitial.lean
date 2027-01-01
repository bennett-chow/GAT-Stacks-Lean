/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelUniformInitial
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelModelTransport
import RicciFlow.Analysis.Manifold.ChartJetModelChange

/-!
# Uniform smooth initial traces in the original normed model

An auxiliary Euclidean model constructs the same actual kernel evolution.
The explicit chart-jet comparison returns convergence in every original
finite chart norm, with the original metric and actual earlier measure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- Every classical potential kernel in its original positive finite-dimensional
normed model attains smooth initial data uniformly in the initial time in every
specified finite preferred-chart norm. Degenerate slabs retain the identity. -/
theorem IsClassicalPotentialKernelCore.uniform_smooth_initial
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
  rcases eq_or_lt_of_le haz with rfl | haz
  · let P := {w : Icc a a × Icc a a // w.1.val ≤ w.2.val}
    have he (p : P) : kernelEvolution g K p.val.1.val φ p.val.2.val = φ := by
      have hs : p.val.1.val = a := le_antisymm p.val.1.property.2 p.val.1.property.1
      have ht : p.val.2.val = a := le_antisymm p.val.2.property.2 p.val.2.property.1
      funext x
      simp [kernelEvolution, hs, ht]
    have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
        (kernelEvolution g K p.val.1.val φ p.val.2.val) :=
      (hφ.of_le (by simp)).congr (fun x => congrFun (he p) x)
    refine ⟨hS, ?_⟩
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro p _
    rw [finiteChartJetObservation_congr C m (hS p) (hφ.of_le (by simp)) (he p),
      sub_self, norm_zero]
    exact hε
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a z := modelChangeMetric_locallySmooth e haz hg
  have hQG : PotentialLocallySmoothOn (I := J) Q a z :=
    (potentialLocallySmoothOn_identity_model_iff Φ (fun _ => rfl) Q a z).mp hQ
  have hKG : IsClassicalPotentialKernelCore G Q a z K :=
    hK.identity_model_pullback Φ.symm (fun _ => rfl)
  have hφJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ :=
    (contMDiff_iff_of_identity_diffeomorph Φ (fun _ => rfl) le_rfl).mp hφ
  let C' := fun i => (C i).modelChange e
  obtain ⟨hS', hmod⟩ := hKG.uniform_smooth_initial_innerProduct haz.le hG hQG C' m φ hφJ
  let P := {w : Icc a z × Icc a z // w.1.val ≤ w.2.val}
  have he (p : P) : kernelEvolution G K p.val.1.val φ p.val.2.val =
      kernelEvolution g K p.val.1.val φ p.val.2.val :=
    congrFun (kernelEvolution_identity_model_pullback Φ.symm (fun _ => rfl) g K p.val.1.val φ)
      p.val.2.val
  have hSJ (p : P) : ContMDiff J 𝓘(ℝ, ℝ) m
      (kernelEvolution g K p.val.1.val φ p.val.2.val) :=
    (hS' p).congr (fun x => (congrFun (he p) x).symm)
  have hS (p : P) : ContMDiff I 𝓘(ℝ, ℝ) m
      (kernelEvolution g K p.val.1.val φ p.val.2.val) :=
    (contMDiff_iff_of_identity_diffeomorph Φ (fun _ => rfl) (by simp)).mpr (hSJ p)
  let D := (max 1 ‖e.toContinuousLinearMap‖) ^ m
  have hD : 0 < D := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨hS, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδmod⟩ := hmod (ε / D) (div_pos hε hD)
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ := hφ.of_le (by simp)
  have hφJm : ContMDiff J 𝓘(ℝ, ℝ) m φ := hφJ.of_le (by simp)
  have hb := finiteChartJetObservation_modelChange_norm_le e C m
    (kernelEvolution g K p.val.1.val φ p.val.2.val - φ) ((hS p).sub hφm) ((hSJ p).sub hφJm)
  rw [finiteChartJetObservation_sub C m _ _ (hS p) hφm,
    finiteChartJetObservation_sub C' m _ _ (hSJ p) hφJm,
    finiteChartJetObservation_congr C' m (hSJ p) (hS' p) (he p).symm] at hb
  exact hb.trans_lt ((mul_lt_mul_of_pos_left (hδmod p hp) hD).trans_eq
    (mul_div_cancel₀ ε (ne_of_gt hD)))

/-- The same uniform estimate gives the ordinary one-sided Cm trace at
every prescribed initial slice, in the original normed-model chart norm. -/
theorem IsClassicalPotentialKernelCore.smooth_initial_trace
    [NeZero (Module.finrank ℝ E)]
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a z K) (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (hQ : PotentialLocallySmoothOn (I := I) Q a z)
    {ι : Type*} [Finite ι] (C : ι → CompactPreferredChartCore I M) (m : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (s : ℝ) (hs : s ∈ Ico a z) :
    ∃ hS : ∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t),
      Tendsto (finiteChartJetFamily C m (Icc s z) (kernelEvolution g K s φ) hS)
        (𝓝[Icc s z] s) (𝓝 (finiteChartJetObservation C m φ (hφ.of_le (by simp)))) := by
  let := Fintype.ofFinite ι
  obtain ⟨hS₀, hmod⟩ := hK.uniform_smooth_initial haz hg hQ C m φ hφ
  let p (t : ℝ) (ht : t ∈ Icc s z) : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val} :=
    ⟨(⟨s, hs.1, hs.2.le⟩, ⟨t, hs.1.trans ht.1, ht.2⟩), ht.1⟩
  have hS (t : ℝ) (ht : t ∈ Icc s z) : ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t) :=
    hS₀ (p t ht)
  refine ⟨hS, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδmod⟩ := hmod ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with t ht htd
  rw [finiteChartJetFamily_eq C m (Icc s z) _ hS ht (hS t ht), dist_eq_norm]
  apply hδmod (p t ht)
  simpa only [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] using htd

end RicciFlow.Analysis.Heat.Evolving
