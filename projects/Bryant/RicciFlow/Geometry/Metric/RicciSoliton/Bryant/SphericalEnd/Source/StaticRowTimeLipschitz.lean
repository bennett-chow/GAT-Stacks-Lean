/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatTimeComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticStationaryRowTime
import RicciFlow.Analysis.Heat.BlowUpChart

/-! # Uniform time Lipschitz continuity of the actual unweighted heat rows

Apply complete-manifold comparison at the initial slice, and propagate the
result to any two later times by stationarity and the Markov composition law.
-/
open Set Filter MeasureTheory ProbabilityTheory Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
  (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
    (fun φ => ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (fun _ φ => laplacian (LeviCivita g) g φ))

private theorem edata {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) : ∃ B : ℝ, ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (hs.isCompact_range hf).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  exact ⟨B, fun x => hB (f x) ⟨x, rfl⟩⟩

include hg hric he in
/-- The heat flow moves any fixed smooth compact nonnegative test by at most
its Laplacian bound times elapsed time, uniformly over the physical carrier. -/
theorem exists_initial_row_time_bound {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    ∃ C : ℝ≥0, ∀ (s t : Iio (0 : ℝ)), s < t → ∀ x,
      |kernelEvolutionIn e s φ t x - φ x| ≤ (C : ℝ) * ((t : ℝ) - s) := by
  obtain ⟨B, hB⟩ := edata hφ.continuous hK
  have hL := RicciFlow.Analysis.Heat.BlowUp.hasCompactSupport_laplacian g hφ hK
  have hcL : Continuous (laplacian (LeviCivita g) g φ) := by
    have heq : laplacian (LeviCivita g) g φ = ΔG g ⟨φ, hφ⟩ :=
      funext (laplacian_levi_eq g hφ)
    rw [heq]
    exact (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous
  obtain ⟨C, hC⟩ := edata hcL hL
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro s t hst x
  let T : ℝ := (t : ℝ) - s
  let u := fun τ y => kernelEvolutionIn e s φ (τ + s) y
  have hT : 0 < T := sub_pos.mpr hst
  have hslab : Icc (s : ℝ) t ⊆ Iio 0 := fun _ hz => hz.2.trans_lt t.property
  have hw := he.solves s t hst hslab φ hφ hK hn
  have hmap : MapsTo (fun τ : ℝ => τ + s) (Icc 0 T) (Icc (s : ℝ) t) := by
    intro τ hτ
    constructor <;> dsimp [T] at * <;> linarith [hτ.1, hτ.2]
  have hmap' {τ : ℝ} (hτ : τ ∈ Ioc 0 T) : τ + s ∈ Ioc (s : ℝ) t :=
    ⟨by linarith [hτ.1], (hmap ⟨hτ.1.le, hτ.2⟩).2⟩
  have H := abs_heat_sub_initial_le_elapsed_of_bounded_laplacian g hg hric hT u φ hφ
    (le_max_right C 0) (B := B + B) (by
      intro τ hτ y
      have hz := hmap hτ
      have hh : τ + s ∈ Iio (0 : ℝ) ∧ (s : ℝ) ≤ τ + s := ⟨hslab hz, hz.1⟩
      have hbd : |u τ y| ≤ B := by
        dsimp only [u, kernelEvolutionIn]
        rw [dite_eq_left hh]
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
          (μ := F.kernel s ⟨τ + s, hh.1⟩ hh.2 (e _ y)) (f := fun z => φ ((e s).symm z))
          (C := B) (Eventually.of_forall fun z => hB ((e s).symm z))
      exact (abs_sub _ _).trans (add_le_add hbd (hB y)))
    (fun y => by simp only [u, zero_add, kernelEvolutionIn_initial])
    (hw.1.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨hmap hz.1, hz.2⟩))
    (fun τ hτ => (hw.2.2 _ (hmap' hτ)).1) (by
      intro τ hτ y
      have hh := ((hw.2.2 _ (hmap' hτ)).2 y).comp τ
        ((hasDerivAt_id τ).add_const (s : ℝ)).hasDerivWithinAt hmap
      simpa only [u, Function.comp_def, id_eq, mul_one] using hh)
    (fun y => (hC y).trans (le_max_left _ _))
  change _ ≤ max C 0 * ((t : ℝ) - s)
  simpa only [u, T, sub_add_cancel] using H T (right_mem_Icc.mpr hT.le) x

include hg hric he in
/-- Uniform temporal Lipschitz continuity at any two positive elapsed times.
The constant depends on the original test and is independent of pole and time. -/
theorem exists_lipschitz_row_time {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    ∃ C : ℝ≥0, ∀ (s : Iio (0 : ℝ)) (x : M),
      LipschitzOnWith C (fun r => kernelEvolutionIn e s φ r x) (Ioo (s : ℝ) 0) := by
  obtain ⟨C, hC⟩ := exists_initial_row_time_bound g hg hric e he hφ hK hn
  exact ⟨C, lipschitz_row_time_of_initial_bound e he hφ (fun _ h => h.continuous) hK hn C hC⟩

end
end BryantBlueprint.SphericalEnd
