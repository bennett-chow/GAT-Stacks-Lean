import Continuation.DiracHeatGenerator.SpectralHeatGenerator
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The derivative of an actual propagated Hilbert curve

Joint strong continuity and linearity handle a varying input without assuming
operator-norm continuity at time zero. An actual spectral graph vector gives
the backwards-heat term. Geometric parametrix curves must supply their actual
L² derivative and original graph relation.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace HilbertBasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A vanishing differentiable input can be multiplied by a strongly continuous
heat family. This only needs continuity of time, not its differentiability. -/
theorem hasDerivAt_spectralHeat_apply_sub
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (time : ℝ → ℝ≥0) {s : ℝ} (ht : ContinuousAt time s)
    (u : ℝ → H) (u' : H) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun a => b.spectralHeat rate hrate (time a) (u a - u s))
      (b.spectralHeat rate hrate (time s) u') s := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hh := b.tendsto_spectralHeat_apply rate hrate
    (ht.mono_left nhdsWithin_le_nhds) hu.tendsto_slope
  apply hh.congr'
  apply Filter.Eventually.of_forall
  intro a
  simp only [slope_def_module, sub_self, map_zero, sub_zero,
    ContinuousLinearMap.map_smul_of_tower]

/-- Backwards heat applied to a differentiable original Hilbert curve has the
Duhamel derivative. The graph vector belongs to the original input at this
point; an abstract claimed heat equation is not assumed. -/
theorem hasDerivAt_spectralHeat_backward_apply
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (u : ℝ → H) (u' w : H) {s T : ℝ} (hTs : s < T)
    (hu : HasDerivAt u u' s)
    (hw : ∀ j, b.repr w j = (rate j : ℂ) * b.repr (u s) j) :
    HasDerivAt (fun a => b.spectralHeat rate hrate (T - a).toNNReal (u a))
      (b.spectralHeat rate hrate (T - s).toNNReal (u' + w)) s := by
  have ht : ContinuousAt (fun a : ℝ => (T - a).toNNReal) s := by fun_prop
  have hfirst := b.hasDerivAt_spectralHeat_apply_sub rate hrate _ ht u u' hu
  have hfixed := b.hasDerivAt_spectralHeat_of_graph rate hrate (u s) w hw
    (sub_pos.mpr hTs)
  have hsecond := hfixed.scomp s ((hasDerivAt_id s).const_sub T)
  simp only [neg_one_smul, neg_neg] at hsecond
  have hh := hfirst.add hsecond
  rw [← map_add] at hh
  convert hh using 1
  funext a
  simp only [Function.comp_def, Pi.add_apply, map_sub, sub_add_cancel]

end HilbertBasis
