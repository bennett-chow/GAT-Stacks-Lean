/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapKernelDensity
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass

/-!
# Examples: S3K for the realization exported by the witness

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, the fourth claim environment of that proof (Claim 9.23.4(a)) for conjugate
heat kernels (L6c step S3K). Composition of the mass input (CP-M-c,
`Witness.exists_chartRealization_massPos`) with `KernelExtension.exists_kernel_density_forall`.

In the setting of Section 9.4, for a witness of smooth convergence at `x_∞` with
`t(x_∞) < sup I^∞`, the realization exported by `Witness.exists_chartRealization_massPos` has limit
maps (`Realization.exists_limitMap`, Claim 9.23.3), and, when the chart dimension `n` is nonzero,
for every kernel extension of every limit map, every `T ∈ Q` and every `x ∈ X^∞_T`, the kernel
`ν^∞_{x;·}` has on `M'` a nonnegative density solving the conjugate heat equation of `g'|M'` on
`(lo, T)`, representing `φ_{∞,w}^* ν^∞_{x;w}` and of mass at most `1` at every `w ∈ (lo, T)`. The
hypotheses `IsChartRealization`, `hb` and `hwk` of S3K are exactly the exported ones; no
hypothesis beyond the setting and `n ≠ 0` is used.

The second example exhibits every binder of `KernelExtension.exists_kernel_density`: a limit map,
a kernel extension with `Cs > 0`, a time `T ∈ Q` and the point of `X^∞_T` at the centre, which
lies in `M'`, so the conclusion is not vacuous.

The dimension `0` is not covered: S3K needs `[NeZero n]` (IC-77's slab limit uses the mean-value
bound). A dimension-`0` instance of the generic gluing step
(`KernelExtension.exists_kernel_density_of_slab`) on `pointRealization` is not provided; the
scalar curvature in its PDE hypothesis vanishes by DG's
`metricScalarAt_eq_zero_of_finrank_le_one`. In dimension `0` the conclusion (for every conjugate
heat flow, at every time) is Air's `pointRealization_conjugateField`.
-/

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ENNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.KernelDensityWitnessExamples

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : NNReal}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **S3K for the witness's realization, with no hypothesis beyond the setting and `n ≠ 0`**: the
realization of `Witness.exists_chartRealization_massPos` has a limit map, and, in nonzero chart
dimension, every kernel `ν^∞_{x;·}` from a time `T ∈ Q` has on `M'` a nonnegative density solving
the conjugate heat equation of `g'|M'` on `(lo, T)`, representing the pull-back of the kernel and
of mass at most `1` at every time of `(lo, T)`. -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point),
      Nonempty (LimitMap D) ∧ (n ≠ 0 →
        ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs) (T : ℝ) (hTQ : T ∈ Φ.Q)
          (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩),
          ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
            (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
              ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
                  ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
                  (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
                (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
                  ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
                  fun p => ENNReal.ofReal (v w p)) ∧
            (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure
                𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
                ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
            ∀ c d, D.lo < c → c ≤ d → d < T →
              IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  refine ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp, fun hn0 Φ Cs X T hTQ x => ?_⟩
  have : NeZero n := ⟨hn0⟩
  exact X.exists_kernel_density_forall hC hb hwk hTQ x

/-- **The contract with every binder inhabited**: the realization of
`Witness.exists_chartRealization_massPos` has a limit map `Φ`, a kernel extension `X` with
`Cs > 0`, a time `T ∈ Q` and a point `x ∈ X^∞_T` (`Φ.map T` of the centre, which lies in `M'`),
and, in nonzero chart dimension, the conclusion of `KernelExtension.exists_kernel_density` holds
for them. -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point) (Φ : LimitMap D) (Cs : ℝ)
      (X : KernelExtension Φ Cs) (T : ℝ) (hTQ : T ∈ Φ.Q)
      (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩), 0 < Cs ∧ (n ≠ 0 →
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
      (∀ w (hwQ : w ∈ Φ.Q) (hwT : w < T),
        ((P none).flow.kernelProbability ⟨w, D.times_none (Φ.good w hwQ).1⟩
            ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
            (fun p : D.spaceOpens => X.map w (Φ.good w hwQ).1 ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (v w p)) ∧
      ∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, hCs, ⟨X⟩⟩ := Φ.exists_kernelExtension
  obtain ⟨T, hTQ⟩ : Φ.Q.Nonempty := closure_nonempty_iff.1 ⟨_, Φ.dense D.time_mem⟩
  refine ⟨n, r, hr, _, _, L, D, Φ, Cs, X, T, hTQ,
    Φ.map T hTQ ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩, hCs, fun hn0 => ?_⟩
  have : NeZero n := ⟨hn0⟩
  exact X.exists_kernel_density hC hb hwk hTQ _

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.KernelDensityWitnessExamples

end
