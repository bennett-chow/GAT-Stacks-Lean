/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSolutionJointInitial
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform finite-order initial traces

Every smooth input approaches its actual initial value in every finite
spatial observation norm, uniformly in both admissible slab times.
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

/-- One actual classical solution attains smooth initial data in each Cm
observation norm with a single time-gap modulus for every initial time.
The closed diagonal, including its terminal corner, is retained. -/
theorem NormalParametrixAtlas.continuousDataSolution_uniform_smooth_initial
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
          (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ) (hS p)) ∧
      ∀ ε > 0, ∃ δ > 0,
        ∀ p : {w : Icc a z × Icc a z // w.1.val ≤ w.2.val},
          p.val.2.val - p.val.1.val < δ →
          ‖finiteChartJetObservation d.cores m
              (d.continuousDataSolution b q₀ g Q N a z p.val.1.val p.val.2.val φ) (hS p) -
            finiteChartJetObservation d.cores m φ (hφ.of_le (by simp))‖ < ε := by
  let P := {w : Icc a z × Icc a z // w.1.val ≤ w.2.val}
  have hclosed : IsClosed {w : Icc a z × Icc a z | w.1.val ≤ w.2.val} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  let : CompactSpace P := isCompact_iff_compactSpace.mp hclosed.isCompact
  obtain ⟨hS, hc⟩ := d.continuousDataSolution_smooth_joint_observations b q₀ g hJ₀ hJ hg Q hQ
    (m := m) hN hKJ hJJ₀ φ hφ
  refine ⟨hS, hc, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  let p₀ : P := ⟨(p.val.1, p.val.1), le_rfl⟩
  have hd : dist p p₀ = p.val.2.val - p.val.1.val := by
    simp only [Subtype.dist_eq, Prod.dist_eq, p₀, dist_self, Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr p.property), max_eq_right (sub_nonneg.mpr p.property)]
  have hh := hmod (a := p) (b := p₀) (hd ▸ hp)
  have he : finiteChartJetObservation d.cores m
      (d.continuousDataSolution b q₀ g Q N a z p₀.val.1.val p₀.val.2.val φ) (hS p₀) =
      finiteChartJetObservation d.cores m φ (hφ.of_le (by simp)) :=
    finiteChartJetObservation_congr d.cores m _ _
      (d.continuousDataSolution_initial b q₀ g Q N a z p.val.1.val φ)
  rw [he, dist_eq_norm] at hh
  exact hh

end HeatParametrix
