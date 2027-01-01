/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.DistributionProduct
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The middle-space Cauchy construction, with independent original Hilbert spaces. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Quantitative two-index estimate for the actual approximate curves. -/
def DifferenceEstimateContract : Prop :=
  ∀ (ι : V →L[ℝ] W) T, 0 < T → ∀ (v z : timeH1 V T) t,
    t ∈ Icc (0 : ℝ) T →
    ‖ι (v.toFun t) - ι (z.toFun t)‖ ^ 2 ≤
      (‖ι‖ ^ 2 / T) * ‖v.toFunL2 - z.toFunL2‖ ^ 2 +
      2 * ‖(massOnV V W ι).compLpL 2 (timeMeasure T) (v.deriv - z.deriv)‖ *
        ‖v.toFunL2 - z.toFunL2‖

/-- Completion produces a continuous W representative and actual endpoint dual values.
This helper does not assume an energy identity or continuity of the unregularized curve. -/
def ContinuousLimitContract : Prop :=
  ∀ (ι : V →L[ℝ] W) T, 0 < T →
  ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T),
    Compatible V W ι T u w →
    ∀ v : ℕ → timeH1 V T,
      Tendsto (fun n => (v n).toFunL2) atTop (𝓝 u) →
      Tendsto (fun n => (massOnV V W ι).compLpL 2 (timeMeasure T) (v n).deriv)
        atTop (𝓝 w.deriv) →
      ∃ U : ℝ → W,
        TendstoUniformlyOn (fun n t => ι ((v n).toFun t)) U atTop (Icc (0 : ℝ) T) ∧
        ContinuousOn U (Icc (0 : ℝ) T) ∧
        U =ᵐ[timeMeasure T] (fun t => ι (u t)) ∧
        ∀ t ∈ Icc (0 : ℝ) T, massEmbedding V W ι (U t) = w.toFun t

omit [CompleteSpace V] [CompleteSpace W] in
/-- Once the actual continuous middle-space limit is obtained, the native dual identity
extends from almost everywhere to BOTH endpoints, without a weak-limit shortcut. -/
theorem mass_identity_everywhere (ι : V →L[ℝ] W) (T : ℝ) (hT : 0 < T)
    (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (U : ℝ → W)
    (hc : ContinuousOn U (Icc (0 : ℝ) T))
    (hU : U =ᵐ[timeMeasure T] (fun t => ι (u t)))
    (hw : Compatible V W ι T u w) :
    ∀ t ∈ Icc (0 : ℝ) T, massEmbedding V W ι (U t) = w.toFun t := by
  apply Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT)
  · filter_upwards [hU, hw] with t ht hwt
    rw [ht]
    exact hwt
  · exact (massEmbedding V W ι).continuous.comp_continuousOn hc
  · exact w.continuousOn_toFun

omit [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Basic quantitative step: a vanishing squared norm cannot hide a nonzero norm. -/
theorem norm_lt_of_sq_le {x : W} {a ε : ℝ}
    (hε : 0 < ε) (h : ‖x‖ ^ 2 ≤ a) (ha : a < ε ^ 2) : ‖x‖ < ε := by
  nlinarith [norm_nonneg x]
end Pro.HilbertTriple
