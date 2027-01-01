/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalAtlasRadius
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixSupport
import RicciFlow.Geometry.Metric.Family.CompactCenterBalls

/-! # Shrinking a retained prototype parametrix into its unchanged core -/
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- A retained prototype atlas can be localized inside any open spatial core
containing a compact set of time/pole centers. One smaller radius works for all
truncation orders and keeps the original coherent transport coefficients. -/
theorem NormalParametrixAtlas.exists_supported_in_open_core
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J₀ ×ˢ univ)
    {U : Set M} (hU : IsOpen U) (hCU : ∀ p ∈ C, p.2 ∈ U) :
    ∃ d' : NormalParametrixAtlas b g Q J₀ J,
      d'.coefficients = d.coefficients ∧ d'.domain = d.domain ∧ d'.base = d.base ∧
      d'.radius ≤ d.radius ∧
      ∀ p ∈ C, ∀ N : ℕ, ∀ s : ℝ, ∀ x ∉ U,
        normalParametrix g d'.coefficients d'.domain d'.radius N s (p.1, p.2, x) = 0 := by
  obtain ⟨r, hr, hballs⟩ :=
    RicciFlow.Geometry.Metric.Family.exists_uniform_ball_subset_open_of_compact_centers
      g hJ₀ hg (fun t _ => RiemannianMetricComplete.of_compact (g t)) hC hCJ hU hCU
  let ρ := min (d.radius / 4) (r / 4)
  have hρ : 0 < ρ := lt_min (div_pos d.radius_pos (by norm_num)) (div_pos hr (by norm_num))
  have hρd : 2 * ρ ≤ d.radius := by
    have hh := min_le_left (d.radius / 4) (r / 4)
    dsimp only [ρ]
    linarith [d.radius_pos]
  have hρr : 2 * ρ < r := by
    have hh := min_le_right (d.radius / 4) (r / 4)
    dsimp only [ρ]
    linarith
  let d' := d.withSmallerRadius hρ hρd
  refine ⟨d', rfl, rfl, rfl, ?_, ?_⟩
  · change ρ ≤ d.radius
    linarith
  · intro p hp N s x hx
    have hnot : x ∉ riemannianBallOf (g p.1) p.2 r := fun h => hx (hballs p hp h)
    have hd : ENNReal.ofReal (2 * ρ) < riemannianEDistOf (g p.1) p.2 x :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r)).mpr hρr |>.trans_le
        (le_of_not_gt hnot)
    change normalParametrix g d.coefficients d.domain ρ N s (p.1, p.2, x) = 0
    rw [normalParametrix,
      normalCutoff_eq_zero_of_ofReal_lt g d.finite_distance hρ hd, zero_mul]

end HeatParametrix
