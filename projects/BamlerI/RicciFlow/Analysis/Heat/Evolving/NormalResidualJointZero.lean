/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.CoefficientProduct

/-!
# Actual residual zero germs jointly in both time variables

An open zero neighborhood of the actual cutoff works for every earlier time.
Locality of the actual differential operator therefore gives a joint residual
zero germ, not just a collection of separate earlier-time germs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuine cutoff zero germ produces a residual zero germ jointly in the
free earlier time and all later variables. No coefficient regularity is needed. -/
theorem normalResidual_joint_eventually_zero_of_cutoff_zero
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (s : ℝ) {q : ℝ × (M × M)}
    (hz : normalCutoff g D ρ =ᶠ[𝓝 q] 0) :
    (fun p : ℝ × (ℝ × (M × M)) =>
      coefficientHeatOperator g Q (normalParametrix g ψ D ρ N p.1) p.2)
        =ᶠ[𝓝 (s, q)] 0 := by
  obtain ⟨U, hUz, hU, hqU⟩ := eventually_nhds_iff.mp hz
  have hn : ∀ᶠ p : ℝ × (ℝ × (M × M)) in 𝓝 (s, q), p.2 ∈ U :=
    continuous_snd.continuousAt (hU.mem_nhds hqU)
  filter_upwards [hn] with p hp
  have hpz : normalCutoff g D ρ =ᶠ[𝓝 p.2] 0 :=
    Filter.mem_of_superset (hU.mem_nhds hp) hUz
  exact coefficientHeatOperator_eq_zero_of_eventually_zero g Q
    (normalParametrix_eventually_zero g ψ D ρ N p.1 hpz)

/-- The constructed atlas supplies an actual causal residual zero germ in gap
coordinates off the normal domain, including the equal-time face. -/
theorem NormalParametrixAtlas.causal_residual_gap_eventually_zero
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (z : (ℝ × (M × M)) × ℝ) (hzJ : z.1.1 + z.2 ∈ J)
    (hzD : (z.1.1 + z.2, z.1.2) ∉ d.domain) :
    ({w : (ℝ × (M × M)) × ℝ | 0 < w.2}.indicator
      (fun w => coefficientHeatOperator g Q
        (normalParametrix g d.coefficients d.domain d.radius N w.1.1)
          (w.1.1 + w.2, w.1.2))) =ᶠ[𝓝 z] 0 := by
  let f (w : (ℝ × (M × M)) × ℝ) : ℝ × (ℝ × (M × M)) :=
    (w.1.1, (w.1.1 + w.2, w.1.2))
  have hf : Continuous f := by fun_prop
  have hz := normalResidual_joint_eventually_zero_of_cutoff_zero g Q d.coefficients
    d.domain d.radius N z.1.1
    (d.cutoff_zero (z.1.1 + z.2, z.1.2) (d.full_base _ hzJ z.1.2.1) hzD)
  have hc := hz.comp_tendsto hf.continuousAt
  filter_upwards [hc] with w hw
  by_cases ht : 0 < w.2
  · rw [indicator_of_mem (show w ∈ {w : (ℝ × (M × M)) × ℝ | 0 < w.2} from ht)]
    exact hw
  · exact indicator_of_notMem (show w ∉ {w : (ℝ × (M × M)) × ℝ | 0 < w.2} from ht) _

end HeatParametrix
