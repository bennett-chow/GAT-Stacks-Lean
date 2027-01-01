/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicContainment
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-! # Actual smooth-kernel P-star balls and overlap containment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The actual two-sided P-star r-ball in the kernel's physical slab.
It is empty if the center or its earlier base time is outside that slab. -/
def kernelParabolicBall
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ) (r : ℝ≥0) : Set (M × ℝ) :=
  kernelParabolicNeighborhood hK x r (r ^ 2) (r ^ 2)

/-- Positive-radius actual balls contain their center whenever the
center and base time lie in the physical slab. -/
theorem mem_kernelParabolicBall_self
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ) (r : ℝ≥0)
    (hxb : x.2 ≤ b) (hb : a ≤ x.2 - (r ^ 2 : ℝ≥0)) (hr : 0 < r) :
    x ∈ kernelParabolicBall hK x r :=
  mem_kernelParabolicNeighborhood_self hK x hxb r (r ^ 2) (r ^ 2) hb hr

variable [I.Boundaryless]

/-- Increasing the radius enlarges a ball if the new base time is valid. -/
theorem kernelParabolicBall_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x : M × ℝ) {r R : ℝ≥0} (hrR : r ≤ R) (hb : a ≤ x.2 - (R ^ 2 : ℝ≥0)) :
    kernelParabolicBall hK x r ⊆ kernelParabolicBall hK x R :=
  kernelParabolicNeighborhood_mono hK hg hSR x hrR
    (pow_le_pow_left₀ (by positivity) hrR 2) (pow_le_pow_left₀ (by positivity) hrR 2) hb

/-- Bamler III, Prop_basic_parab_nbhd(c): overlapping actual balls
satisfy the precise 2*r₁+r₂ containment, on a valid enlarged time domain. -/
theorem kernelParabolicBall_subset_of_overlap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x₁ x₂ : M × ℝ) (r₁ r₂ : ℝ≥0)
    (hb : a ≤ x₂.2 - ((2 * r₁ + r₂) ^ 2 : ℝ≥0))
    (hinter : (kernelParabolicBall hK x₁ r₁ ∩ kernelParabolicBall hK x₂ r₂).Nonempty) :
    kernelParabolicBall hK x₁ r₁ ⊆ kernelParabolicBall hK x₂ (2 * r₁ + r₂) := by
  have hsq : r₁ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ (2 * r₁ + r₂) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₁ from bot_le) (show 0 ≤ r₂ from bot_le)]
  exact kernelParabolicNeighborhood_subset_of_overlap_of_le hK hg hSR x₁ x₂
    r₁ r₂ (r₁ ^ 2) (r₂ ^ 2) (r₁ ^ 2) (r₂ ^ 2) (2 * r₁ + r₂)
    ((2 * r₁ + r₂) ^ 2) ((2 * r₁ + r₂) ^ 2) le_rfl hsq hsq hb hinter

end RicciFlow.Analysis.Heat.Evolving
