/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Analysis.Manifold.FiniteChartCores

/-!
# A finite actual normal atlas with one common cutoff radius

The small preferred-chart cores cover the compact manifold. Each lies inside
its larger core, over which one actual normal tube is constructed for the whole
time collar. A single positive radius is selected only after all normal radii
and the pre-existing transport radius have been fixed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- Actual finite normal neighborhoods and nested chart cores, with one cutoff
radius smaller than every normal radius and the already constructed transport
radius. The same radius works for all later coefficient and derivative orders. -/
theorem exists_finite_normal_atlas
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    {a c : ℝ} (hac : Icc a c ⊆ J₀) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ t : Finset M, ∃ K L : {i // i ∈ t} → CompactPreferredChartCore I M,
      ∃ T : (i : {i // i ∈ t}) → NormalChartTube b g (Ioo a c) (L i).center,
      ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < r₀ ∧
      (∀ i, (K i).center = i.val ∧ (L i).center = i.val ∧
        (K i).carrier ⊆ interior (L i).carrier) ∧
      (∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' interior (K i).carrier) ∧
      ∀ i, Ioo a c ×ˢ ((extChartAt I (L i).center).symm '' (L i).carrier) ⊆ (T i).base ∧
        3 * ρ < (T i).radius := by
  classical
  obtain ⟨t, K, L, hKL, hcover⟩ := exists_nested_preferred_chart_cores (I := I) (M := M)
  have hex (i : {i // i ∈ t}) := exists_normalChartTube_of_compact_core b g hJ₀
    (fun t _ => RiemannianMetricComplete.of_compact (g t)) hg (L i) hac
  choose T hT using hex
  let r : Option {i // i ∈ t} → ℝ := fun i => match i with
    | none => r₀
    | some j => (T j).radius
  have hr (i : Option {i // i ∈ t}) : 0 < r i := by
    cases i with
    | none => exact hr₀
    | some j => exact (T j).radius_pos
  let δ := Finset.univ.inf' Finset.univ_nonempty r
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun i _ => hr i)
  have hδr (i : Option {i // i ∈ t}) : δ ≤ r i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  let ρ := δ / 8
  refine ⟨t, K, L, T, ρ, div_pos hδ (by norm_num), ?_, hKL, hcover, ?_⟩
  · have h := hδr none
    dsimp only [r] at h
    dsimp only [ρ]
    linarith
  · intro i
    refine ⟨hT i, ?_⟩
    have h := hδr (some i)
    dsimp only [r] at h
    dsimp only [ρ]
    linarith

end DifferentialGeometry.Geometry.Riemannian.Exponential
