/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# Elementary consequences and scaling for the chosen kernel

The heat-evolution estimates below are conditional on the actual kernel
contract. The scalar rescaling identities need no kernel existence theorem.
Neither group proves the shared producer, geometric scaling, or the Harnack law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- Rescale the same density at the corresponding terminal and backward times. -/
theorem terminalDensity_rescaledKernel {M : Type*} (n : ℕ) (K : KernelFunction M)
    {scale : ℝ} (hscale : 0 < scale) (t₀ T τ : ℝ) (p y : M) :
    terminalDensity (rescaledKernel n K scale t₀) p (scale * (T - t₀))
      (scale * τ) y = scale ^ (-(n : ℝ) / 2) * terminalDensity K p T τ y := by
  unfold terminalDensity rescaledKernel
  congr 2 <;> field_simp <;> ring

/-- The canonical logarithmic potential is unchanged by parabolic scaling.
Positivity of the density is not needed for this algebraic identity. -/
theorem terminalPotential_rescaledKernel {M : Type*} (n : ℕ) (K : KernelFunction M)
    {scale τ : ℝ} (hscale : 0 < scale) (hτ : 0 < τ) (t₀ T : ℝ) (p y : M) :
    terminalPotential n (rescaledKernel n K scale t₀) p (scale * (T - t₀))
      (scale * τ) y = terminalPotential n K p T τ y := by
  unfold terminalPotential perelmanPotential
  rw [terminalDensity_rescaledKernel n K hscale]
  have hp : perelmanDensityPrefactor n (scale * τ) =
      scale ^ (-(n : ℝ) / 2) * perelmanDensityPrefactor n τ := by
    unfold perelmanDensityPrefactor
    rw [show 4 * Real.pi * (scale * τ) = scale * (4 * Real.pi * τ) by ring]
    exact Real.mul_rpow hscale.le (by positivity)
  rw [hp, mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos hscale _))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The scalar integration lemmas use the canonical Borel measurable structure. -/
local instance : MeasurableSpace M := borel M

/-- A nonnegative test evolves to a nonnegative test, including equal time. -/
theorem kernelEvolution_nonneg (g : ℝ → SmoothRiemannianMetric I M)
    {K : KernelFunction M} {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : ∀ y, 0 ≤ φ y) (x : M) :
    0 ≤ kernelEvolution g K s φ t x := by
  by_cases hts : t = s
  · subst t
    simpa using hφ x
  · simp only [kernelEvolution, ite_eq_right hts]
    exact integral_nonneg fun y => mul_nonneg
      (hK.positive s t has (lt_of_le_of_ne hst (Ne.symm hts)) htb x y).le (hφ y)

/-- Earlier-variable mass one preserves every constant upper bound on the
continuous initial test, including at the initial time. -/
theorem kernelEvolution_le (g : ℝ → SmoothRiemannianMetric I M)
    {K : KernelFunction M} {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ y, φ y ≤ C) (x : M) :
    kernelEvolution g K s φ t x ≤ C := by
  by_cases hts : t = s
  · subst t
    simpa using hC x
  · have hst' : s < t := lt_of_le_of_ne hst (Ne.symm hts)
    simp only [kernelEvolution, ite_eq_right hts]
    calc
      (∫ y, K x t y s * φ y ∂sliceVolume g s) ≤
          ∫ y, K x t y s * C ∂sliceVolume g s :=
        integral_mono (hK.integrableEarlier s t has hst' htb x φ hφ)
          (hK.integrableEarlier s t has hst' htb x (fun _ => C) continuous_const)
          (fun y => mul_le_mul_of_nonneg_left (hC y) (hK.positive s t has hst' htb x y).le)
      _ = C := by rw [integral_mul_const, hK.mass s t has hst' htb x, one_mul]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
