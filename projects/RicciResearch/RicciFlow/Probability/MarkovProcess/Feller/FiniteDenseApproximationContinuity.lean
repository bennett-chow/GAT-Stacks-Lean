/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import RicciFlow.Probability.MarkovProcess.Feller.FiniteTimeCompactTestContinuity
public import RicciFlow.Probability.MarkovProcess.Time.FiniteDenseApproximationOrdered
public import RicciFlow.Probability.MarkovProcess.FiniteTime.FiniteSetKernelCompactTestTransport

set_option linter.style.header.license
  "Released under Apache 2.0 license as described in the file LICENSE." in
/-!
# Feller continuity of finite dense approximations

Adapted module and namespace paths for RicciFlowResearch, 2026-11-02.
Source: scottnarmstrong/MarkovProcess, commit 666cda029098a1106914fc9fa7abd1727573284a.
The original Apache license is retained in `RicciFlow/Probability/MarkovProcess/LICENSE`.

This file proves compact-test convergence of the finite laws obtained by simultaneously
approximating a finite set of nonnegative-real times by dense times. Both the approximating and
limiting kernels are transported through the same ordered-coordinate homeomorphism, after which
the finite-time Feller continuity theorem applies directly.

This is finite-dimensional infrastructure. No path-space Markov property is asserted here; the
Markov and strong Markov statements are in `RicciFlow.Probability.MarkovProcess/Main.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal CompactlySupported

namespace RicciFlow.Probability.MarkovProcess.SubMarkovKernelSemigroup

variable {alpha : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha]
  [BorelSpace alpha] [LocallyCompactSpace alpha] [T2Space alpha]

/-- Compact-test integrals against finite dense approximations converge to the corresponding
finite-set-kernel integral under simultaneous coordinatewise convergence of the times. -/
theorem IsFellerKernelSemigroup.tendsto_integral_compactlySupported_finiteDenseApproximationKernel
    {P : SubMarkovKernelSemigroup alpha} (hFeller : P.IsFellerKernelSemigroup)
    (hP : P.IsConservative) {I : Finset NNReal} (q : ℕ → I ↪o DenseTime)
    (hq : ∀ t, Tendsto
      (fun k ↦ DenseTime.castOrderEmbedding (q k t)) atTop (nhds (t : NNReal)))
    (f : C_c(I → alpha, ℝ)) (x : alpha) :
    Tendsto
      (fun k ↦ ∫ y, f y ∂finiteDenseApproximationKernel P (q k) x)
      atTop (nhds (∫ y, f y ∂finiteSetKernel P I x)) := by
  have htime : ∀ i, Tendsto
      (fun k ↦ finiteDenseApproximationOrderedTimes (q k) i) atTop
        (nhds (finiteSetTimes I i)) :=
    tendsto_finiteDenseApproximationOrderedTimes q hq
  have h := hFeller.tendsto_integral_compactlySupported_finiteTimeKernel
    hP htime (pullbackFiniteSetCompactTest I f) x
  have happrox (k : ℕ) :
      (∫ y, f y ∂finiteDenseApproximationKernel P (q k) x) =
        ∫ path, pullbackFiniteSetCompactTest I f path
          ∂finiteTimeKernel P (finiteDenseApproximationOrderedTimes (q k)) x := by
    rw [finiteDenseApproximationKernel_eq_map_finiteTimeKernel P hP (q k),
      Kernel.map_apply _ (measurable_orderedPathToFiniteSet I)]
    exact integral_map_orderedPathToFiniteSet I f _
  rw [show (fun k ↦ ∫ y, f y ∂finiteDenseApproximationKernel P (q k) x) =
      (fun k ↦ ∫ path, pullbackFiniteSetCompactTest I f path
        ∂finiteTimeKernel P (finiteDenseApproximationOrderedTimes (q k)) x) from
      funext happrox,
    integral_finiteSetKernel_eq_integral_pullbackFiniteSetCompactTest P I f x]
  exact h

end RicciFlow.Probability.MarkovProcess.SubMarkovKernelSemigroup
