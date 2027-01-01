/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1WeakEnergy

/-! Continuity of actual metric-gradient energy under strong metric L2 convergence. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Strong convergence of actual tangent fields in their Riemannian L2 norm
implies convergence of their integral squared metric norms. -/
theorem tendsto_integral_metric_energy_of_eLpNorm_two [MeasurableSpace M]
    (g : SmoothRiemannianMetric I M) {μ : Measure M}
    {G : ℕ → ∀ x : M, TangentSpace I x} {J : ∀ x : M, TangentSpace I x}
    (hG : ∀ n, MemLp (fun x => Real.sqrt (g.inner x (G n x) (G n x))) 2 μ)
    (hJ : MemLp (fun x => Real.sqrt (g.inner x (J x) (J x))) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (G n x - J x) (G n x - J x))) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g.inner x (G n x) (G n x) ∂μ) atTop
      (𝓝 (∫ x, g.inner x (J x) (J x) ∂μ)) := by
  let N (n : ℕ) (x : M) := Real.sqrt (g.inner x (G n x) (G n x))
  let W (x : M) := Real.sqrt (g.inner x (J x) (J x))
  have hnormlim : Tendsto (fun n => eLpNorm (fun x => N n x - W x) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae ((hG n).aestronglyMeasurable.sub hJ.aestronglyMeasurable)
    filter_upwards with x
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    have he (v : TangentSpace I x) : ‖v‖ = Real.sqrt (g.inner x v v) :=
      norm_eq_sqrt_real_inner v
    change ‖Real.sqrt (g.inner x (G n x) (G n x)) - Real.sqrt (g.inner x (J x) (J x))‖ ≤ _
    rw [← he, ← he, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← he]
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  have hE := Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two hG hJ hnormlim
  have heG (n : ℕ) : (fun x => N n x ^ 2) = fun x => g.inner x (G n x) (G n x) := by
    funext x
    exact Real.sq_sqrt (metric_inner_self_nonneg g x (G n x))
  have heJ : (fun x => W x ^ 2) = fun x => g.inner x (J x) (J x) := by
    funext x
    exact Real.sq_sqrt (metric_inner_self_nonneg g x (J x))
  change Tendsto (fun n => ∫ x, N n x ^ 2 ∂μ) atTop (𝓝 (∫ x, W x ^ 2 ∂μ)) at hE
  simpa only [heG, heJ] using hE
end DifferentialGeometry
