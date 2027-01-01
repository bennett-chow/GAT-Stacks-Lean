/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes

/-!
# The normalized pointwise envelope of the actual finite parametrix

At a fixed terminal time, the actual polynomial amplitude is continuous
through zero gap. Compactness bounds this amplitude, while the exact Gaussian
factor is retained without changing its exponent.
-/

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

omit [FiniteDimensional ℝ E] in
/-- The Gaussian normalization cancels exactly, leaving the same actual
cutoff polynomial amplitude and the original metric distance exponent. -/
theorem normalParametrix_normalized_eq
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (T : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (y x : M) :
    (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      normalParametrix g ψ D ρ N (T - τ) (T, y, x) =
    Real.exp (-((riemannianEDistOf (g T) y x).toReal ^ 2) / (4 * τ)) *
      normalParametrixAmplitude g ψ D ρ N (T - τ) (T, y, x) := by
  rw [normalParametrix_eq_gaussian_mul_amplitude, sub_sub_cancel]
  unfold gaussianPhase
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (by positivity)]
  simp only [neg_div, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The retained actual amplitude is continuous through zero backward gap,
jointly in both spatial points at each fixed terminal time. -/
theorem NormalParametrixAtlas.continuous_terminal_amplitude
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {T : ℝ} (hT : T ∈ J) :
    Continuous (fun q : ℝ × (M × M) =>
      normalParametrixAmplitude g d.coefficients d.domain d.radius N
        (T - q.1) (T, q.2.1, q.2.2)) := by
  have h := contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain
    d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  exact h.continuousOn.comp_continuous
    (f := fun q : ℝ × (M × M) => (T - q.1, T, q.2.1, q.2.2))
    ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd)))
    (fun q => d.full_base T hT q.2.1)

variable [CompactSpace M]

/-- Every finite truncation has the exact normalized Gaussian envelope on a
compact backward-time range, uniformly in both spatial points. -/
theorem NormalParametrixAtlas.normalized_terminal_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {T : ℝ} (hT : T ∈ J) (H₀ : ℝ) :
    ∃ C ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) H₀, ∀ y x : M,
      |(4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        normalParametrix g d.coefficients d.domain d.radius N (T - τ) (T, y, x)| ≤
      C * Real.exp (-((riemannianEDistOf (g T) y x).toReal ^ 2) / (4 * τ)) := by
  have hc : IsCompact (Icc (0 : ℝ) H₀ ×ˢ (univ : Set (M × M))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (d.continuous_terminal_amplitude b g N hT).continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro τ hτ y x
  have hb := (hC (τ, y, x) ⟨⟨hτ.1.le, hτ.2⟩, mem_univ _⟩).trans (le_max_right 0 C)
  rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius N T hτ.1,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [Real.norm_eq_abs, mul_comm] using
    mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end HeatParametrix
