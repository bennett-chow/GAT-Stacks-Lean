/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorContinuity
import RicciFlow.Analysis.Manifold.ChartJetUniformConvergence

/-! # Uniform earlier-volume delta limits for all finite parametrix orders -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual earlier-volume finite-parametrix action converges to every
continuous signed test uniformly in all output points and compact initial times.
The order may be zero and the potential is the one retained by the actual atlas. -/
theorem NormalParametrixAtlas.earlier_delta_uniform_compact_initial
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {S : Set ℝ} (hS : IsCompact S) (hSJ : S ⊆ J) (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ S, ∀ t : ℝ, s < t → t - s < δ → ∀ x : M,
      |(∫ y, normalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ y
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) - φ x| < ε := by
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores 0) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hφ₀ : ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) φ := contMDiff_zero_iff.mpr hφ
  obtain ⟨h₀, hh₀, hstay⟩ := exists_uniform_positive_time_increment hS hJ hSJ
  intro ε hε
  let G (h : ℝ) (s : S) : Prop :=
    ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ)
      (normalParametrixOperator g d.coefficients d.domain d.radius N s.val (s.val + h) φ),
      ‖finiteChartJetObservation d.cores 0
        (normalParametrixOperator g d.coefficients d.domain d.radius N s.val (s.val + h) φ) hU -
        finiteChartJetObservation d.cores 0 φ hφ₀‖ < ε
  have hl := d.strong_limit b g hg Q hJ hJJ₀ N 0 hh₀ hstay φ hφ₀ ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_delta_of_eventually_pos_Icc hh₀ G hl
  refine ⟨δ, hδ, fun s hs t hst hgap x => ?_⟩
  obtain ⟨hU, hn⟩ := hsmall (t - s) (sub_pos.mpr hst) hgap ⟨s, hs⟩
  have he : s + (t - s) = t := by ring
  dsimp only at hU hn
  have hb := norm_apply_le_finiteChartJetObservation d.cores d.cover 0
    (normalParametrixOperator g d.coefficients d.domain d.radius N s (s + (t - s)) φ - φ)
    (hU.sub hφ₀) x
  rw [finiteChartJetObservation_sub d.cores 0 _ _ hU hφ₀] at hb
  simpa only [Pi.sub_apply, Real.norm_eq_abs, normalParametrixOperator, he]
    using hb.trans_lt hn

end HeatParametrix
