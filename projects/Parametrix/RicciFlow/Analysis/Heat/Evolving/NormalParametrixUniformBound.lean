/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixPointwise

/-! # One Gaussian amplitude bound for a compact family of terminal times -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual amplitude is jointly continuous in terminal time, backward
gap, and both points on the retained terminal-time slab. -/
theorem NormalParametrixAtlas.continuousOn_terminal_family_amplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) :
    ContinuousOn (fun q : ℝ × (ℝ × (M × M)) =>
      normalParametrixAmplitude g d.coefficients d.domain d.radius N
        (q.1 - q.2.1) (q.1, q.2.2.1, q.2.2.2)) (J ×ˢ univ) := by
  have h := contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain
    d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  exact h.continuousOn.comp
    (f := fun q : ℝ × (ℝ × (M × M)) =>
      (q.1 - q.2.1, q.1, q.2.2.1, q.2.2.2))
    (((continuous_fst.sub continuous_snd.fst).prodMk
      (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd))).continuousOn)
    (fun q hq => d.full_base q.1 hq.1 q.2.2.1)

variable [CompactSpace M]

/-- A single amplitude bound works for every terminal time in a compact set,
every pole, every output point, and every positive gap in a fixed bounded range. -/
theorem NormalParametrixAtlas.normalized_compact_terminal_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {S : Set ℝ} (hS : IsCompact S) (hSJ : S ⊆ J) (H₀ : ℝ) :
    ∃ C ≥ 0, ∀ T ∈ S, ∀ τ ∈ Ioc (0 : ℝ) H₀, ∀ y x : M,
      |(4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        normalParametrix g d.coefficients d.domain d.radius N (T - τ) (T, y, x)| ≤
      C * Real.exp (-((riemannianEDistOf (g T) y x).toReal ^ 2) / (4 * τ)) := by
  have hc : IsCompact (S ×ˢ (Icc (0 : ℝ) H₀ ×ˢ (univ : Set (M × M)))) :=
    hS.prod (isCompact_Icc.prod isCompact_univ)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    ((d.continuousOn_terminal_family_amplitude b g N).mono
      (fun _ hq => ⟨hSJ hq.1, mem_univ _⟩))
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro T hT τ hτ y x
  have hb := (hC (T, τ, y, x) ⟨hT, ⟨hτ.1.le, hτ.2⟩, mem_univ _⟩).trans
    (le_max_right 0 C)
  rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius N T hτ.1,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [Real.norm_eq_abs, mul_comm] using
    mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end HeatParametrix
