/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarChartNorms
import RicciFlow.Geometry.Metric.Family.ChartRadius

/-!
# Finite nested chart norms with a common metric-family radius

The same original nested cores serve every finite derivative order. The
common metric radius is chosen before those orders and their scalar inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry FiniteCovariantComponents RicciFlow.Geometry.Metric
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The full finite chart foundation: one nested covering family, both norms
on actual Cm functions, and one radius for the compact metric family, including
all time endpoints and independent of the derivative order and scalar input. -/
theorem exists_nested_chart_norms_uniform_radius
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {O T : Set ℝ} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O ×ˢ univ))
    (hT : IsCompact T) (hTO : T ⊆ O) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ S : Finset M, ∃ K L : {i // i ∈ S} → CompactPreferredChartCore I M,
      ∃ ρ > 0, 2 * ρ < r₀ ∧
      (∀ i, (K i).center = i.val ∧ (L i).center = i.val ∧
        (K i).carrier ⊆ interior (L i).carrier) ∧
      (∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' interior (K i).carrier) ∧
      (∀ i, ∀ t ∈ T, ∀ y ∈ (extChartAt I (L i).center).symm '' (L i).carrier,
        riemannianBallOf (g t) y (2 * ρ) ⊆ (extChartAt I (L i).center).source) ∧
      ∀ m : ℕ, CompleteSpace (FiniteChartJetSpace K m) ∧
        CompleteSpace (FiniteChartJetSpace L m) ∧
        ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
          (finiteCovariantMaximumNorm g₀ m f hf ≤ C * ‖finiteChartJetObservation K m f hf‖ ∧
            ‖finiteChartJetObservation K m f hf‖ ≤ C * finiteCovariantMaximumNorm g₀ m f hf) ∧
          (finiteCovariantMaximumNorm g₀ m f hf ≤ C * ‖finiteChartJetObservation L m f hf‖ ∧
            ‖finiteChartJetObservation L m f hf‖ ≤ C * finiteCovariantMaximumNorm g₀ m f hf) := by
  classical
  obtain ⟨S, K, L, hKL, hc, hn⟩ := exists_nested_chart_norm_equivalence g₀
  have hex (i : {i // i ∈ S}) : ∃ r > 0, ∀ t ∈ T,
      ∀ y ∈ (extChartAt I (L i).center).symm '' (L i).carrier,
        riemannianBallOf (g t) y r ⊆ (extChartAt I (L i).center).source := by
    apply exists_uniform_chart_ball_radius g hO hg hT hTO
    · exact (L i).isCompact.image_of_continuousOn
        ((continuousOn_extChartAt_symm (L i).center).mono (L i).subset_target)
    · rintro _ ⟨x, hx, rfl⟩
      exact (extChartAt I (L i).center).map_target ((L i).subset_target hx)
  choose r hr hb using hex
  let R : Option {i // i ∈ S} → ℝ := fun i => match i with
    | none => r₀
    | some j => r j
  have hR (i : Option {i // i ∈ S}) : 0 < R i := by
    cases i with
    | none => exact hr₀
    | some j => exact hr j
  let δ := Finset.univ.inf' Finset.univ_nonempty R
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun i _ => hR i)
  have hδR (i : Option {i // i ∈ S}) : δ ≤ R i := Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨S, K, L, δ / 4, div_pos hδ (by norm_num), ?_, hKL, hc, ?_, ?_⟩
  · have h := hδR none
    change δ ≤ r₀ at h
    linarith
  · intro i t ht y hy
    apply (riemannianBallOf_mono (g t) y ?_).trans (hb i t ht y hy)
    have h := hδR (some i)
    change δ ≤ r i at h
    linarith
  · intro m
    exact ⟨finiteChartJetSpace_complete K m, finiteChartJetSpace_complete L m, hn m⟩

end ChartedSpace
