/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # Almost static points: the literal arXiv v2 definition

Bamler III, `Def_static`. The printed scalar-mean bound is `∫ R dν ≤ ε`,
without an r² factor. This predicate preserves that text and does not claim
parabolic invariance. The working companion records the scaling discrepancy;
at unit radius the printed and scale-normalized conditions agree.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The source's scale-normalized integrated Ricci energy. A divergent
nonnegative integral cannot satisfy a finite almost-static bound. -/
def staticRicciEnergy (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ 2) *
    ∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫⁻ x, ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
        ∂conjugateKernelMeasure g K T p t

/-- Almost staticity exactly as printed in arXiv:2009.03243v2, including
its parameter range, full time domain, Ricci energy, scalar mean and lower bound. -/
structure IsAlmostStatic {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) : Prop where
  epsilon_pos : 0 < ε
  epsilon_lt_one : ε < 1
  radius_pos : 0 < r
  time_domain : Icc (splittingStart T ε r) T ⊆ J.carrier
  ricci_energy : staticRicciEnergy S.base.metric K T ε r p ≤ ENNReal.ofReal ε
  scalar_upper : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
    (∫ x, metricScalarAt (S.base.metric t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε
  scalar_lower : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), ∀ x,
    -ε * r⁻¹ ^ 2 ≤ metricScalarAt (S.base.metric t) x

/-- Increasing the tolerance shrinks the time band and preserves all three
conditions, with the same flow, kernel, pole and radius. -/
theorem IsAlmostStatic.mono
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T δ ε r : ℝ} {p : M}
    (h : IsAlmostStatic S K T δ r p) (hδε : δ ≤ ε) (hε : ε < 1) :
    IsAlmostStatic S K T ε r p := by
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : splittingEnd T ε r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hband := Icc_subset_Icc hstart hend
  refine ⟨h.epsilon_pos.trans_le hδε, hε, h.radius_pos,
    (Icc_subset_Icc hstart le_rfl).trans h.time_domain, ?_, ?_, ?_⟩
  · exact (mul_le_mul_right (lintegral_mono_set hband) _).trans
      (h.ricci_energy.trans (ENNReal.ofReal_le_ofReal hδε))
  · intro t ht
    exact (h.scalar_upper t (hband ht)).trans hδε
  · intro t ht x
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hδε) (sq_nonneg r⁻¹)).trans
      (h.scalar_lower t (hband ht) x)

end RicciFlow.Bamler.Structure
