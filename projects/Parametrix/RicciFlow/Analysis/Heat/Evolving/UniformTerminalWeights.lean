/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyIntegrability
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Analysis.Calculus.Compactness.PositiveUniformLimits

/-! # Signed terminal-weight families with a common bound and pole modulus -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {Λ E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed measurable weights with one eventual bound and one terminal-pole
continuity modulus for the entire index and terminal-parameter family. -/
structure UniformTerminalWeightFamily (g : ℝ → SmoothRiemannianMetric I M)
    (a : ℝ) (C : Set (ℝ × M)) (w : Λ → (ℝ × M) → ℝ → M → ℝ)
    (w₀ : Λ → (ℝ × M) → ℝ) : Prop where
  measurable : ∀ i, ∀ q ∈ C, ∀ τ ∈ Ioc (0 : ℝ) (q.1 - a), Measurable (w i q τ)
  bounded : ∃ B ≥ 0, ∃ δ > 0, ∀ i, ∀ q ∈ C,
    ∀ τ ∈ Ioc (0 : ℝ) (min δ (q.1 - a)), ∀ y, |w i q τ y| ≤ B
  pole_limit : ∀ ε > 0, ∃ r > 0, ∃ δ > 0, ∀ i, ∀ q ∈ C,
    ∀ τ ∈ Ioc (0 : ℝ) (min δ (q.1 - a)),
    ∀ y ∈ riemannianBallOf (g q.1) q.2 r, |w i q τ y - w₀ i q| < ε

/-- A bounded parameter family of constants in space and gap satisfies the
uniform terminal-weight hypotheses, with its original parameter values. -/
theorem UniformTerminalWeightFamily.constant_in_space
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ} {C : Set (ℝ × M)}
    {c : Λ → (ℝ × M) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, ∀ q ∈ C, |c i q| ≤ B) :
    UniformTerminalWeightFamily g a C (fun i q _ _ => c i q) c := by
  refine ⟨fun _ _ _ _ _ => measurable_const, ⟨B, hB, 1, zero_lt_one, ?_⟩, ?_⟩
  · exact fun i q hq _ _ _ => hc i q hq
  · intro ε hε
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ => by simpa using hε⟩

/-- Restricting terminal parameters preserves the same weight-family laws. -/
theorem UniformTerminalWeightFamily.mono
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ} {C D : Set (ℝ × M)}
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (h : UniformTerminalWeightFamily g a C w w₀) (hDC : D ⊆ C) :
    UniformTerminalWeightFamily g a D w w₀ := by
  refine ⟨fun i q hq => h.measurable i q (hDC hq), ?_, ?_⟩
  · obtain ⟨B, hB, δ, hδ, hb⟩ := h.bounded
    exact ⟨B, hB, δ, hδ, fun i q hq => hb i q (hDC hq)⟩
  · intro ε hε
    obtain ⟨r, hr, δ, hδ, hl⟩ := h.pole_limit ε hε
    exact ⟨r, hr, δ, hδ, fun i q hq => hl i q (hDC hq)⟩

/-- The weight-family hypotheses only use the terminal metric. They are
unchanged by any metric replacement agreeing at the retained terminal times. -/
theorem UniformTerminalWeightFamily.congr_metric
    {g G : ℝ → SmoothRiemannianMetric I M} {a : ℝ} {C : Set (ℝ × M)}
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (h : UniformTerminalWeightFamily g a C w w₀)
    (he : ∀ q ∈ C, G q.1 = g q.1) : UniformTerminalWeightFamily G a C w w₀ := by
  refine ⟨h.measurable, h.bounded, ?_⟩
  intro ε hε
  obtain ⟨r, hr, δ, hδ, hl⟩ := h.pole_limit ε hε
  refine ⟨r, hr, δ, hδ, ?_⟩
  intro i q hq τ hτ y hy
  rw [he q hq] at hy
  exact hl i q hq τ hτ y hy

/-- Compact admissible terminal parameters have one common positive gap
range. This includes an empty parameter set. -/
theorem eventually_admissible_compact_terminal_gaps
    {a : ℝ} {C : Set (ℝ × M)} (hC : IsCompact C) (hCa : ∀ q ∈ C, a < q.1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ q ∈ C, τ ∈ Ioc (0 : ℝ) (q.1 - a) := by
  obtain ⟨δ, hδ, hb⟩ :=
    RicciFlow.Analysis.Calculus.Compactness.exists_positive_lower_bound_on_compact hC
      (continuous_fst.sub continuous_const).continuousOn (fun q hq => sub_pos.mpr (hCa q hq))
  filter_upwards [(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with τ hτ hτ0 q hq
  exact ⟨hτ0, hτ.le.trans (hb q hq)⟩

/-- The common eventual weight bound and common pole modulus imply a bound
on all limiting weights; that bound is derived rather than added as a premise. -/
theorem UniformTerminalWeightFamily.limiting_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ} {C : Set (ℝ × M)}
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (h : UniformTerminalWeightFamily g a C w w₀) (hCa : ∀ q ∈ C, a < q.1) :
    ∃ B ≥ 0, ∀ i, ∀ q ∈ C, |w₀ i q| ≤ B := by
  obtain ⟨B, hB, δ, hδ, hb⟩ := h.bounded
  obtain ⟨r, hr, η, hη, hl⟩ := h.pole_limit 1 zero_lt_one
  refine ⟨B + 1, by positivity, ?_⟩
  intro i q hq
  let τ := min δ (min η (q.1 - a)) / 2
  have hτ : 0 < τ := half_pos (lt_min hδ (lt_min hη (sub_pos.mpr (hCa q hq))))
  have ht : τ ≤ min δ (min η (q.1 - a)) := by
    dsimp only [τ] at hτ ⊢
    linarith
  have hτδ : τ ≤ δ := ht.trans (min_le_left _ _)
  have hτη : τ ≤ η := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτa : τ ≤ q.1 - a := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp : q.2 ∈ riemannianBallOf (g q.1) q.2 r := by
    change riemannianEDistOf (g q.1) q.2 q.2 < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have he := hl i q hq τ ⟨hτ, le_min hτη hτa⟩ q.2 hp
  have hw := hb i q hq τ ⟨hτ, le_min hτδ hτa⟩ q.2
  have ha := abs_sub_abs_le_abs_sub (w₀ i q) (w i q τ q.2)
  rw [abs_sub_comm] at ha
  linarith

/-- A common time neighborhood bounds every actual member of the signed
weight family, uniformly over compact admissible terminal parameters. -/
theorem UniformTerminalWeightFamily.eventual_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ} {C : Set (ℝ × M)}
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (h : UniformTerminalWeightFamily g a C w w₀)
    (hC : IsCompact C) (hCa : ∀ q ∈ C, a < q.1) :
    ∃ B ≥ 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C, ∀ y, |w i q τ y| ≤ B := by
  obtain ⟨B, hB, δ, hδ, hb⟩ := h.bounded
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_admissible_compact_terminal_gaps hC hCa,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with τ hτ hd i q hq y
  exact hb i q hq τ ⟨(hτ q hq).1, le_min hd.le (hτ q hq).2⟩ y

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- A uniformly bounded measurable terminal family is integrable against
the actual entropy density on one common sufficiently small gap range. -/
theorem UniformTerminalWeightFamily.eventually_integrable_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {C : Set (ℝ × M)}
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (h : UniformTerminalWeightFamily g a C w w₀) (hC : IsCompact C)
    (hCab : C ⊆ Ioc a b ×ˢ univ) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
      Integrable (fun y => terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
        terminalDensity K q.2 q.1 τ y * w i q τ y) (sliceVolume g (q.1 - τ)) := by
  have hCa : ∀ q ∈ C, a < q.1 := fun q hq => (hCab hq).1.1
  obtain ⟨B, _, hb⟩ := h.eventual_bound hC hCa
  filter_upwards [eventually_admissible_compact_terminal_gaps hC hCa, hb]
    with τ hτ hbound i q hq
  exact hK.classicalCore.integrable_terminal_entropy_mul (hCab hq).1 (hτ q hq) q.2
    (h.measurable i q hq τ (hτ q hq)) (hbound i q hq)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
