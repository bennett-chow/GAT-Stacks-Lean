/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactVolumeDomination
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

/-! # Absorbing actual evolving volume into a measurable terminal weight -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Multiplication by the actual earlier-to-terminal volume density preserves
measurability, eventual boundedness, and the original joint pole limit. Only
one-sided metric regularity at the terminal time is needed. -/
theorem terminal_volume_weight_conditions
    (g : ℝ → SmoothRiemannianMetric I M) {a T Λ : ℝ} (haT : a ≤ T)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a T))
    (hΛ : 0 < Λ)
    (hupper : ∀ t ∈ Icc a T, ∀ y, ∀ v : TangentSpace I y,
      (g t).inner y v v ≤ Λ * (g T).inner y v v)
    (p : M) (w : ℝ → M → ℝ) (w₀ : ℝ)
    (hw : ∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ))
    (hb : ∃ B ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |w τ y| ≤ B)
    (hl : Tendsto (Function.uncurry w)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀)) :
    let W := fun τ y => riemannianVolumeDensity (g T) (g (T - τ)) y * w τ y
    (∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (W τ)) ∧
    (∃ B ≥ 0, ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (T - a)] 0, ∀ y, |W τ y| ≤ B) ∧
    Tendsto (Function.uncurry W)
      (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀) := by
  dsimp only
  have htime (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (T - a)) : T - τ ∈ Icc a T :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    exact (riemannianVolumeDensity_contMDiff (g T) (g (T - τ))).continuous.measurable.mul
      (hw τ hτ)
  · obtain ⟨B, hB, hbnd⟩ := hb
    refine ⟨Real.sqrt (Λ ^ Module.finrank ℝ E) * B, by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbnd] with τ hτ hbw y
    rw [abs_mul, abs_of_pos (riemannianVolumeDensity_pos _ _ y)]
    exact mul_le_mul
      (riemannianVolumeDensity_le_of_inner_le (g T) (g (T - τ)) hΛ y
        (hupper (T - τ) (htime τ hτ) y))
      (hbw y) (abs_nonneg _) (Real.sqrt_nonneg _)
  · have hρ := riemannianVolumeDensity_family_continuousOn (g T) g
      (fun α i j =>
        (chartGramMatrix_joint_contMDiffOn g (Icc a T) hg.contMDiffOn α i j).continuousOn)
    have harg : Tendsto (fun z : ℝ × M => (T - z.1, z.2))
        (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p))
        (𝓝[Icc a T ×ˢ (univ : Set M)] (T, p)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hh :=
          ((continuous_const (y := T) |>.sub continuous_fst).prodMk continuous_snd).tendsto
          ((0, p) : ℝ × M)
        simpa only [Pi.sub_apply, sub_zero, Prod.fst, Prod.snd] using
          hh.mono_left (nhdsWithin_le_nhds (s := Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact ⟨htime z.1 hz.1, mem_univ z.2⟩
    have hr := (hρ (T, p) ⟨⟨haT, le_rfl⟩, mem_univ p⟩).tendsto.comp harg
    change Tendsto (fun z : ℝ × M =>
      riemannianVolumeDensity (g T) (g (T - z.1)) z.2 * w z.1 z.2) _ _
    simpa only [Function.comp_def, Function.uncurry,
      riemannianVolumeDensity_self, one_mul] using hr.mul hl

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
