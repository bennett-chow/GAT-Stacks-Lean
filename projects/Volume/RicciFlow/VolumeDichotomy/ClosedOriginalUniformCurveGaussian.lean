/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformPairGaussian
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelLowerFromCurveAction

/-! # A dimension-uniform original Gaussian centered on a genuine action curve -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open scoped Manifold ContDiff
attribute [local instance] borelOf
namespace RicciFlow.VolumeDichotomy

private theorem gaussian_column_le_of_pair_and_reference_lower
    {u v B τ d n Y A : ℝ} (hτ : 0 < τ) (hv : 0 ≤ v)
    (hlower : Real.exp (-A - n / 2 * Real.log (4 * Real.pi * τ)) ≤ u)
    (hpair : u * v ≤ B * Real.exp (2 * Y) * τ ^ (-n) *
      Real.exp (-d ^ 2 / (64 * τ))) :
    v ≤ B * Real.exp (2 * Y + A + n / 2 * Real.log (4 * Real.pi)) *
      τ ^ (-n / 2) * Real.exp (-d ^ 2 / (64 * τ)) := by
  have hfour : 0 < 4 * Real.pi := by positivity
  have he : Real.exp (-A - n / 2 * Real.log (4 * Real.pi * τ)) *
      Real.exp (2 * Y + A + n / 2 * Real.log (4 * Real.pi)) * τ ^ (-n / 2) =
      Real.exp (2 * Y) * τ ^ (-n) := by
    simp only [Real.rpow_def_of_pos hτ, Real.log_mul hfour.ne' hτ.ne', ← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-A - n / 2 * Real.log (4 * Real.pi * τ)))).mp
  calc
    _ ≤ u * v := mul_le_mul_of_nonneg_right hlower hv
    _ ≤ B * Real.exp (2 * Y) * τ ^ (-n) * Real.exp (-d ^ 2 / (64 * τ)) := hpair
    _ = B * (Real.exp (2 * Y) * τ ^ (-n)) *
        Real.exp (-d ^ 2 / (64 * τ)) := by ring
    _ = B * (Real.exp (-A - n / 2 * Real.log (4 * Real.pi * τ)) *
        Real.exp (2 * Y + A + n / 2 * Real.log (4 * Real.pi)) * τ ^ (-n / 2)) *
        Real.exp (-d ^ 2 / (64 * τ)) := by rw [he]
    _ = _ := by ring

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- On every bounded physical source window, the actual original kernel has a
uniform Gaussian centered at the endpoint of any genuine bounded-energy
backward curve from its pole. The eventual threshold precedes all poles,
curves, tested times, energy caps and entropy floors. -/
theorem original_eventually_pointwise_gaussian_along_bounded_energy_curves
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : 2 ≤ Module.finrank ℝ E) (A₀ : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ s t C H₀ Y : ℝ,
      -A₀ ≤ s → s < t → t ≤ h → t - s ≤ H₀ →
      ∀ (γ : ℝ → N), Continuous γ →
      ∀ (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r)),
      (∀ r ∈ Ico 0 (t - s), HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v r))) →
      (∀ r ∈ Ioo 0 (t - s), metricScalarAt (P.metric k (t - r)) (γ r) +
        (P.metric k (t - r)).inner (γ r) (v r) (v r) ≤ C) →
      -Y ≤ pointedNashEntropy (P.metric k) (P.originalKernel k) s t (γ 0) →
      ∀ y : N, P.originalKernel k (γ 0) t y s ≤
        coarsePairGaussianCoefficient (Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (2 * Y + max C 0 * H₀ / 3 +
            (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)) *
          (t - s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (P.metric k s) (γ (t - s)) y).toReal ^ 2 /
            (64 * (t - s))) := by
  have hdeep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto
  filter_upwards [original_eventually_pair_gaussian_on_bounded_window P hdim A₀,
    hdeep.eventually (eventually_ge_atTop (h + 2 * A₀))] with k hpair hk
  change h + 2 * A₀ ≤ (P.depth k : ℝ) at hk
  intro s t C H₀ Y hs hst hth hH γ hcγ v hγ henergy hN y
  have has : -((P.depth k : ℝ) + 1) ≤ s := by linarith
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hlower := P.original_kernel_lower_along_bounded_energy_curve k has hst hth
    γ hcγ v hγ henergy
  have hC : C * (t - s) ≤ max C 0 * H₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hτ.le).trans
      (mul_le_mul_of_nonneg_left hH (le_max_right C 0))
  have hlower' : Real.exp (-(max C 0 * H₀ / 3) - (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * (t - s))) ≤
      P.originalKernel k (γ 0) t (γ (t - s)) s := by
    apply (Real.exp_le_exp.mpr ?_).trans hlower
    linarith only [hC]
  have hpair' := hpair s t hs hst hth (γ 0) (γ (t - s)) y
  have hNexp : Real.exp (-2 * pointedNashEntropy (P.metric k) (P.originalKernel k) s t (γ 0)) ≤
      Real.exp (2 * Y) := Real.exp_le_exp.mpr (by linarith only [hN])
  have hpair'' : P.originalKernel k (γ 0) t (γ (t - s)) s * P.originalKernel k (γ 0) t y s ≤
      coarsePairGaussianCoefficient (Module.finrank ℝ E) ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (2 * Y) * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (P.metric k s) (γ (t - s)) y).toReal ^ 2 /
          (64 * (t - s))) := by
    apply hpair'.trans
    have hB := coarsePairGaussianCoefficient_pos (Module.finrank ℝ E)
      ((Module.finrank ℝ E : ℝ) / 2)
    gcongr
  exact gaussian_column_le_of_pair_and_reference_lower hτ
    ((P.originalKernel_on_slab k).positive s t has hst hth (γ 0) y).le hlower' hpair''

end RicciFlow.VolumeDichotomy
