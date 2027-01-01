/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalPotential
import RicciFlow.Geometry.Exponential.ParameterSlice

/-! # The density contract with uniform terminal-parameter quantifiers -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact normalized density envelope and Gaussian limit, with constants
uniform on the coefficient slab and convergence uniform on compact admissible
terminal-time sets, all poles, and their actual metric tangent balls. -/
def UniformClosedDensityControl (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (a b : ℝ) : Prop :=
  (∃ C ≥ 0, ∃ δ > 0, ∀ T ∈ Ioc a b, ∀ p : M,
    ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)), ∀ y,
      0 < normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y ∧
      normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y ≤
        C * Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (4 * τ)) +
          C * τ ^ (Module.finrank ℝ E + 1)) ∧
  ∀ S : Set ℝ, IsCompact S → S ⊆ Ioc a b → ∀ R > 0,
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M, ∀ v : TangentSpace I p,
      (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        normalizedTerminalDensity (Module.finrank ℝ E) K p T τ
          (expMap (g T) p (Real.sqrt τ • v))| < ε

/-- Compact sets of terminal pairs are covered by the same uniform limit:
the compact projection supplies the common admissible time range. -/
theorem UniformClosedDensityControl.compact_terminal_pairs
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : UniformClosedDensityControl g K a b) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ) {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ q ∈ C, ∀ v : TangentSpace I q.2,
      (g q.1).inner q.2 v v ≤ R ^ 2 →
      |Real.exp (-(g q.1).inner q.2 v v / 4) -
        normalizedTerminalDensity (Module.finrank ℝ E) K q.2 q.1 τ
          (expMap (g q.1) q.2 (Real.sqrt τ • v))| < ε := by
  intro ε hε
  have hS : Prod.fst '' C ⊆ Ioc a b := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hCab hq).1
  filter_upwards [h.2 (Prod.fst '' C) (hC.image continuous_fst) hS R hR ε hε]
    with τ hτ q hq v hv
  exact hτ q.1 ⟨q, hq, rfl⟩ q.2 v hv

/-- The uniform contract retains both original fixed-terminal density laws
on their exact original one-sided time filter. -/
theorem UniformClosedDensityControl.toClosedDensityControl
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : UniformClosedDensityControl g K a b) : ClosedDensityControl g K a b := by
  intro T hT p
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, δ, hδ, hb⟩ := h.1
    exact ⟨C, hC, δ, hδ, fun τ hτ y =>
      ⟨(hb T hT p τ hτ y).1.le, (hb T hT p τ hτ y).2⟩⟩
  · intro R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hS : ({T} : Set ℝ) ⊆ Ioc a b := by simpa only [singleton_subset_iff] using hT
    have hu := (h.2 {T} isCompact_singleton hS R hR ε hε).filter_mono
      (nhdsWithin_mono 0 (fun τ (ht : τ ∈ Ioc (0 : ℝ) (T - a)) => ht.1))
    filter_upwards [hu] with τ hτ v hv
    rw [Real.dist_eq]
    exact hτ T (mem_singleton T) p v hv

variable [I.Boundaryless] [T2Space M]

/-- The normalized density tends to one at the pole uniformly over compact
terminal-time sets and every pole. -/
theorem UniformClosedDensityControl.diagonal_density_uniform
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : UniformClosedDensityControl g K a b) {S : Set ℝ}
    (hS : IsCompact S) (hSab : S ⊆ Ioc a b) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M,
      |1 - normalizedTerminalDensity (Module.finrank ℝ E) K p T τ p| < ε := by
  intro ε hε
  filter_upwards [h.2 S hS hSab 1 zero_lt_one ε hε] with τ hτ T hT p
  have hz : (g T).inner p (0 : TangentSpace I p) 0 ≤ (1 : ℝ) ^ 2 := by simp
  simpa only [map_zero, zero_apply, neg_zero, zero_div,
    Real.exp_zero, smul_zero, expMap_zero] using hτ T hT p 0 hz

/-- Both original diagonal potential limits hold uniformly over compact
terminal-time sets and all poles, with the original normalized density. -/
theorem UniformClosedDensityControl.diagonal_potential_uniform
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : UniformClosedDensityControl g K a b) {S : Set ℝ}
    (hS : IsCompact S) (hSab : S ⊆ Ioc a b) :
    (∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M,
      |terminalPotential (Module.finrank ℝ E) K p T τ p| < ε) ∧
    (∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M,
      |Real.sqrt τ * terminalPotential (Module.finrank ℝ E) K p T τ p| < ε) := by
  have hf : ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ p : M,
      |terminalPotential (Module.finrank ℝ E) K p T τ p| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)) ε hε
    filter_upwards [h.diagonal_density_uniform hS hSab δ hδ, self_mem_nhdsWithin]
      with τ hτ hτ0 T hT p
    have he : dist (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ p) 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact hτ T hT p
    have hl := hd he
    rw [terminalPotential_eq_neg_log_normalized _ K p T hτ0 p, abs_neg]
    simpa only [Real.log_one, dist_zero_right, Real.norm_eq_abs] using hl
  refine ⟨hf, ?_⟩
  have hs : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ < 1 :=
    ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (by simpa only [Real.sqrt_zero] using gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  intro ε hε
  filter_upwards [hf ε hε, hs] with τ hτ hsτ T hT p
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hsτ.le).trans_lt (hτ T hT p)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
