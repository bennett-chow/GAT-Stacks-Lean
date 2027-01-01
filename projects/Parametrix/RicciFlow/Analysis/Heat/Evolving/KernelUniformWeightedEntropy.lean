/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelUniformWeightedEntropyInnerProduct
import RicciFlow.Analysis.Heat.Evolving.Kernel

/-! # Uniform weighted terminal entropy in the original general normed model -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Geometry.Metric
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {Λ E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full weighted entropy limit is uniform over compact terminal pairs
and signed measurable weight families with a common bound and pole modulus,
in the original finite-dimensional normed model and actual evolving measure. -/
theorem IsEvolvingHeatKernel.uniform_weighted_terminal_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
      |(∫ y, terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
          terminalDensity K q.2 q.1 τ y * w i q τ y ∂sliceVolume g (q.1 - τ)) -
        (Module.finrank ℝ E : ℝ) / 2 * w₀ i q| < ε := by
  by_cases hab : a < b
  · let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
    let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
    let J := I.transContinuousLinearEquiv e
    let : J.Boundaryless := boundaryless_modelChange e
    let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
    let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
    let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
    have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
    have hKG : IsEvolvingHeatKernel G a b K :=
      hK.identity_model_pullback hab hg Φ.symm (fun _ => rfl)
    have hwG : UniformTerminalWeightFamily G a C w w₀ := by
      refine ⟨hw.measurable, hw.bounded, ?_⟩
      intro ε hε
      obtain ⟨r, hr, δ, hδ, hl⟩ := hw.pole_limit ε hε
      refine ⟨r, hr, δ, hδ, ?_⟩
      intro i q hq τ hτ y hy
      apply hl i q hq τ hτ y
      simpa only [riemannianBallOf, G, modelChangeMetric_edist] using hy
    have h := hKG.uniform_weighted_terminal_entropy_innerProduct hG hC hCab hwG
    have hv (t : ℝ) : sliceVolume G t = sliceVolume g t :=
      modelChangeMetric_volume e (g t)
    simpa only [hv, ← hdim] using h
  · intro ε _
    exact Eventually.of_forall (fun _ _ q hq =>
      (hab ((hCab hq).1.1.trans_le (hCab hq).1.2)).elim)

/-- Unweighted terminal entropy tends to half the dimension uniformly over
every compact admissible set of actual terminal times and poles. -/
theorem IsEvolvingHeatKernel.uniform_terminal_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ q ∈ C,
      |(∫ y, terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
          terminalDensity K q.2 q.1 τ y ∂sliceVolume g (q.1 - τ)) -
        (Module.finrank ℝ E : ℝ) / 2| < ε := by
  have hw : UniformTerminalWeightFamily g a C
      (fun (_ : Unit) _ _ _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) :=
    UniformTerminalWeightFamily.constant_in_space zero_le_one (fun _ _ _ => by norm_num)
  intro ε hε
  filter_upwards [hK.uniform_weighted_terminal_entropy hg hC hCab hw ε hε] with τ hτ q hq
  simpa only [mul_one] using hτ () q hq

end RicciFlow.Analysis.Heat.Evolving
