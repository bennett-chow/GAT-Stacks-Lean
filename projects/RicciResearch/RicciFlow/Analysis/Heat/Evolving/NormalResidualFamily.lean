/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalResidualAlgebra

/-!
# Continuously observed input families for the actual residual action

A single input-difference bound on the closed triangle combines with the
actual fixed-input continuity. Only Cm spatial inputs are required.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- One constant bounds actual residual input differences over the entire
closed triangle. This bound also holds when N is zero. -/
theorem NormalParametrixAtlas.residualChartJet_difference_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ C ≥ 1, ∀ φ ψ : M → ℝ,
      ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ hψ : ContMDiff I 𝓘(ℝ, ℝ) m ψ,
      ∀ s ∈ K, ∀ t ∈ K, s ≤ t →
        ‖d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous (s, t) -
          d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m ψ hψ.continuous (s, t)‖ ≤
        C * ‖finiteChartJetObservation d.cores m φ hφ -
          finiteChartJetObservation d.cores m ψ hψ‖ := by
  obtain ⟨A, B, _, hB, hb⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m
    (hK.prod hK) (prod_mono hKJ hKJ)
  obtain ⟨R, hR⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (show ContinuousOn (fun p : ℝ × ℝ => (p.2 - p.1) ^ N) (K ×ˢ K) by fun_prop)
  let C := max 1 (B * (|R| + 1))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro φ ψ hφ hψ s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst
  · rw [d.residualChartJet_diag, d.residualChartJet_diag, sub_self, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg _)
  obtain ⟨hiφ, _, hEφ, _, _⟩ := hb φ hφ (s, t) ⟨hs, ht⟩ hst
  obtain ⟨hiψ, _, hEψ, _, _⟩ := hb ψ hψ (s, t) ⟨hs, ht⟩ hst
  obtain ⟨_, _, hEsub, _, hn⟩ := hb (φ - ψ) (hφ.sub hψ) (s, t) ⟨hs, ht⟩ hst
  rw [d.residualChartJet_eq b g hJ₀ hg Q hQ hJ hJJ₀ N m φ hφ.continuous
      (hKJ hs) (hKJ ht) hst hEφ,
    d.residualChartJet_eq b g hJ₀ hg Q hQ hJ hJJ₀ N m ψ hψ.continuous
      (hKJ hs) (hKJ ht) hst hEψ,
    ← finiteChartJetObservation_sub d.cores m _ _ hEφ hEψ]
  have he := normalResidualOperator_sub g Q d.coefficients d.domain d.radius N s t φ ψ
    (fun x => (hiφ x).2) (fun x => (hiψ x).2)
  have hj := finiteChartJetObservation_congr d.cores m (hEφ.sub hEψ) hEsub he.symm
  change ‖finiteChartJetObservation d.cores m
    (fun x => normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x -
      normalResidualOperator g Q d.coefficients d.domain d.radius N s t ψ x)
    (hEφ.sub hEψ)‖ ≤ _
  rw [hj]
  have hpow : (t - s) ^ N ≤ |R| + 1 := by
    have hh := hR (s, t) ⟨hs, ht⟩
    have hp : (t - s) ^ N ≤ R := (le_abs_self _).trans hh
    linarith [le_abs_self R]
  calc
    _ ≤ B * ‖finiteChartJetObservation d.cores m (φ - ψ) (hφ.sub hψ)‖ * (t - s) ^ N := hn
    _ ≤ B * ‖finiteChartJetObservation d.cores m (φ - ψ) (hφ.sub hψ)‖ * (|R| + 1) :=
      mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (zero_le_one.trans hB) (norm_nonneg _))
    _ = (B * (|R| + 1)) *
        ‖finiteChartJetObservation d.cores m φ hφ - finiteChartJetObservation d.cores m ψ hψ‖ := by
      rw [finiteChartJetObservation_sub d.cores m φ ψ hφ hψ]
      ring
    _ ≤ C * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Joint continuity of the actual extended residual action for any
continuously observed Cm input family. The input parameter is merely topological. -/
theorem NormalParametrixAtlas.continuousOn_residualChartJet_family
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    {P : Type*} [TopologicalSpace P] (S : Set P)
    (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (hc : ContinuousOn (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p)) S) :
    ContinuousOn (fun z : (ℝ × ℝ) × P =>
      d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m (φ z.2) (hφ z.2).continuous z.1)
      ({p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≤ p.2} ×ˢ S) := by
  obtain ⟨C, _, hb⟩ := d.residualChartJet_difference_bound b g hJ₀ hg Q hQ hJ hJJ₀ N m hK hKJ
  apply continuousOn_action_of_observation_bound
    (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p))
    (fun st p => d.residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m (φ p) (hφ p).continuous st) hc
  · intro p _
    exact d.continuousOn_residualChartJet b g hJ₀ hg Q hQ hJ hJJ₀ N m hN hK hKJ (φ p) (hφ p)
  · intro st hst p _ q _
    exact hb (φ p) (φ q) (hφ p) (hφ q) st.1 hst.1 st.2 hst.2.1 hst.2.2

end HeatParametrix
