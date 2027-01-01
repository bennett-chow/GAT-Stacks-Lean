/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the terminal integral limit.
-/
import TraceSmoothVolume
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The prescribed incoming scalar in the volume of any smooth metric

Use time-dependent bounds solely for integrability. The limiting
estimate comes from the supplied integral trace, transferred by a
single comparison of measures.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E Y V N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N]

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- The zero extension has a genuine integral trace in each smooth metric. -/
def MarkedIntegralTrace (Ω : TopologicalSpace.Opens Y) (q : Y → N) (i : Ω → V)
    (T : ℝ) (φ : ℝ → V → ℝ) (Ψ : N → ℝ) : Prop :=
  let F := fun t => Function.extend (Subtype.val : Ω → Y) (fun x => φ t (i x)) (0 : Y → ℝ)
  ∀ k : SmoothRiemannianMetric II Y,
    let μ := riemannianVolumeMeasure II Y k
    (∀ t ∈ Ioo 0 T, Integrable (F t - Ψ ∘ q) μ) ∧
    Tendsto (fun t => ∫ y, |F t y - Ψ (q y)| ∂μ) (𝓝[<] T) (𝓝 0) ∧
    Tendsto (fun t => eLpNorm (F t - Ψ ∘ q) 1 μ) (𝓝[<] T) (𝓝 0) ∧
    TendstoInMeasure μ F (𝓝[<] T) (Ψ ∘ q)

/-- No uniform bound on the slices is required near T. The chosen limiting
scalar is the same for all metrics. -/
theorem marked_integral_trace {Ω : TopologicalSpace.Opens Y} {q : Y → N} {H : Y → E → ℝ}
    {i : Ω → V} {T : ℝ} {φ : ℝ → V → ℝ} {Ψ : N → ℝ}
    (hT : 0 < T) (hq : Continuous q) (hΨ : Continuous Ψ)
    (hc : ∀ t ∈ Ioo 0 T, Continuous (fun x => φ t (i x)))
    (hb : ∀ t ∈ Ioo 0 T, ∃ C : ℝ, ∀ x, |φ t (i x)| ≤ C)
    (tr : MarkedTrace Ω q H i T φ Ψ) :
    MarkedIntegralTrace (E := E) Ω q i T φ Ψ := by
  obtain ⟨_, ⟨D, hd⟩, _, _, h, _, hlim⟩ := tr
  unfold MarkedIntegralTrace
  intro F
  have hi (g : SmoothRiemannianMetric II Y) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Integrable (F t - Ψ ∘ q) (riemannianVolumeMeasure II Y g) := by
    let : IsFiniteMeasure (riemannianVolumeMeasure II Y g) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    obtain ⟨C, hC⟩ := hb t ht
    exact trace_error_integrable Ω _ (Ψ ∘ q) (hc t ht) (hΨ.comp hq) hC (fun y => hd (q y)) _
  intro k μ
  have hL : Tendsto (fun t => ∫ y, |F t y - Ψ (q y)| ∂μ) (𝓝[<] T) (𝓝 0) := by
    refine resolution_integral_limit h k (F := fun t y => |F t y - Ψ (q y)|)
      (fun _ _ => abs_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact (hi h t ht).abs
  have hnorm : Tendsto (fun t => eLpNorm (F t - Ψ ∘ q) 1 μ) (𝓝[<] T) (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal hL
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have hint : Integrable (F t - Ψ ∘ q) μ := hi k t ht
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hint]
    simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs]
  exact ⟨hi k, hL, hnorm, tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm⟩

end MMPCheck
end
