/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ActualParametrixRemainder
import RicciFlow.Analysis.Heat.Evolving.NormalizedParametrixRemainder
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixPointwise

/-!
# The actual kernel's normalized terminal density envelope

The retained finite parametrix is used at order equal to the dimension. The
new exact finite remainder transfers its Gaussian envelope to the original
kernel, with the required integer-power error.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry HeatParametrix
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- The first half of the original density control follows from the actual
atlas residual and signed delta laws. No Gaussian bound is an input. -/
theorem atlasKernel_normalized_density_envelope
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) {T : ℝ} (hT : T ∈ Ioc a b) (p : M) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)), ∀ y,
      0 ≤ normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y ∧
      normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y ≤
        C * Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (4 * τ)) +
          C * τ ^ (Module.finrank ℝ E + 1) := by
  let n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hN : (Module.finrank ℝ E : ℝ) / 2 < n := by dsimp only [n]; linarith
  obtain ⟨_, _, A, hA, h₀, hh₀, _, hF⟩ :=
    actual_parametrix_remainder basis g J₀ J d a b hab hKJ hg n hN
  obtain ⟨C, hC, hP⟩ := d.normalized_terminal_bound basis g n (hKJ ⟨hT.1.le, hT.2⟩) (b - a)
  let D := (4 * Real.pi) ^ ((n : ℝ) / 2) * (A / ((n : ℝ) + 1 - (n : ℝ) / 2))
  refine ⟨max C D, hC.trans (le_max_left _ _), h₀, hh₀, ?_⟩
  intro τ hτ y
  have hτ0 := hτ.1
  have hta : a ≤ T - τ := by linarith [(le_min_iff.mp hτ.2).2]
  have hτb : τ ≤ b - a := by linarith [(le_min_iff.mp hτ.2).2, hT.2]
  have hnorm : 0 ≤ normalizedTerminalDensity n K p T τ y := by
    unfold normalizedTerminalDensity terminalDensity
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (hK.positive (T - τ) T hta (by linarith) hT.2 p y).le
  have hrem := (hF K hK).normalized_bound hT hτ p y
  have hproto := hP τ ⟨hτ.1, hτb⟩ y p
  have hdist : riemannianEDistOf (g T) y p = riemannianEDistOf (g T) p y :=
    riemannianEDistOf_comm (g T) y p
  rw [hdist] at hproto
  change |normalizedTerminalDensity n
    (atlasParametrix basis g J₀ J d n) p T τ y| ≤ _ at hproto
  have hupper : normalizedTerminalDensity n K p T τ y ≤
      C * Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (4 * τ)) +
        D * τ ^ (n + 1) := by
    have hdiff := le_abs_self (normalizedTerminalDensity n K p T τ y -
      normalizedTerminalDensity n (atlasParametrix basis g J₀ J d n) p T τ y)
    have hp := le_abs_self (normalizedTerminalDensity n
      (atlasParametrix basis g J₀ J d n) p T τ y)
    linarith only [hdiff, hp, hrem, hproto]
  refine ⟨hnorm, hupper.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left C D) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (le_max_right C D) (pow_nonneg hτ.1.le _))

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
