/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPerLimitNull
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # The regular charts of a limit with its null condition are `n`-dimensional

Bamler III, arXiv:2009.03243v2, Subsection 15.1 (l.4552–4561). This file closes
`NoncollapsedRFLimitRegularDimensionAtStatement` (`NoncollapsedRFLimitPerLimitNull.lean`) over
one child, `NoncollapsedRFLimitSmoothSetChartDimStatement`: every point of `ℛ*(L)` lies on an
`n`-dimensional regular chart of the limit.

## Proof

Let `φ` be a regular chart with a point `(a, s)`. Take a limit time `t > s` and `x ∈ 𝒳_t`. The
set `U` of points `y ∈ 𝒳_s` with `(s, y)` in the image of `φ` is open (the chart image is open
in the natural topology and the slice inclusion is continuous at the left-accumulation time `s`)
and contains `φ_s(a)`. The kernel `ν_{x;s}` has full support (its support is the slice support,
which is the support of the full-support conjugate flow of the pair), so `ν_{x;s}(U) > 0`. The
null condition `ν_{x;s}(𝒮*_s) = 0` then gives `y ∈ U` with `(s, y) ∈ ℛ*`. The child gives an
`n`-dimensional chart `ψ` through `(s, y)`, and two regular charts through a common point have
the same dimension (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`).

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement` and `ℛ = ℛ*` are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: every point of `ℛ*(L)` lies on an `n`-dimensional regular chart of the limit**
(Bamler II, Theorem 9.21; Bamler III, l.4552–4561).

*Why true.* At `z ∈ ℛ*` with a later limit time, `lemma923_chart_uniform_bounded` gives a
convergence chart `K` whose limit chart `K.lim` contains a neighbourhood of `z`; for large `k`
the map `K.toCarrier k` is an injective local diffeomorphism from `K.lim.Carrier` (nonempty, it
contains a preimage of `z`) into the stage chart `K.chart k`, so `K.lim.dim = (K.chart k).dim`.
The stage chart is a regular chart of the row flow of the `n`-dimensional Ricci flow
`(M_k, g_k)`, whose slices are `n`-manifolds, so `(K.chart k).dim = n` (invariance of domain, or
`RegularChart.dim_eq_of_toSpaceTime_eq` against an `n`-dimensional row chart). -/
def NoncollapsedRFLimitSmoothSetChartDimStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (z : L.flow.SpaceTime),
    z ∈ smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∃ (ψ : L.flow.RegularChart) (b : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (b, ⟨_, ht⟩) = z ∧ ψ.dim = n

/-- **The kernels of a metric flow pair have full support**: for `s < t`, the support of
`ν_{x;s}` is the slice support, which is the support of the distinguished conjugate flow. -/
theorem MetricFlowPair.kernel_support_eq_univ {I : Set ℝ} (P : MetricFlowPair.{0} I)
    (s t : P.times) (hst : s < t) (x : P.flow.Slice t) :
    (P.flow.kernel s t hst.le x).support = univ := by
  rw [← sliceSupport_eq_kernel_support P.flow s t hst x,
    ← ConjugateHeatFlow.support_eq_sliceSupport P.flow P.conjugate s t hst]
  exact P.fullSupport s

/-- **A regular chart with a point meets `ℛ*` at that point's time**, given the null condition. -/
theorem NoncollapsedRFLimit.exists_smoothSet_mem_range_of_nullAt {n : ℕ} [NeZero n]
    {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hnull : NoncollapsedRFLimitNullAt L)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (φ : L.flow.RegularChart) (p : φ.Carrier × φ.times) :
    ∃ q : φ.Carrier × φ.times, φ.toSpaceTime q ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' := by
  obtain ⟨a, s⟩ := p
  have hs : (s : ℝ) ∈ L.limit.times := φ.times_subset s.2
  have hsT : (s : ℝ) ∈ limitTimes Tinf := L.limit.subset hs
  obtain ⟨t, htT, hst⟩ := limitTimes_exists_gt hsT
  have ht : t ∈ L.limit.times := L.fullyDefined htT
  obtain ⟨x⟩ := L.limit.nonempty_slice ⟨t, ht⟩
  have hIl : ∀ r ∈ L.limit.times, ∃ r' ∈ L.limit.times, r' < r := by
    intro r hr
    obtain ⟨r', hr', hlt⟩ := limitTimes_leftOpen Tinf r (L.limit.subset hr)
    exact ⟨r', L.fullyDefined hr', hlt⟩
  have hacc : IsLeftAccumulationTime L.limit.times (s : ℝ) :=
    isLeftAccumulationTime_of_leftOpen L.ordConnected hIl hs
  set U : Set (L.flow.Slice ⟨s, hs⟩) :=
    (fun y : L.flow.Slice ⟨s, hs⟩ => (⟨⟨s, hs⟩, y⟩ : L.flow.SpaceTime)) ⁻¹'
      range φ.toSpaceTime with hU
  have hUo : IsOpen U :=
    φ.isOpen_range_toSpaceTime.preimage (L.flow.continuous_sliceInclusion ⟨s, hs⟩ hacc)
  have haU : φ.slice s a ∈ U := ⟨(a, s), rfl⟩
  set ν := L.flow.kernel ⟨s, hs⟩ ⟨t, ht⟩ (le_of_lt hst) x with hν
  have hsupp : ν.support = univ :=
    MetricFlowPair.kernel_support_eq_univ L.limit ⟨s, hs⟩ ⟨t, ht⟩ hst x
  have hpos : ν U ≠ 0 :=
    (Measure.mem_support_iff_forall _).1 (hsupp ▸ mem_univ (φ.slice s a)) U
      (hUo.mem_nhds haU) |>.ne'
  have h0 := hnull hS hIn ⟨t, ht⟩ x s hs hst
  by_contra hne
  push Not at hne
  refine hpos (measure_mono_null ?_ h0)
  rintro y ⟨q, hq⟩ hy
  exact hne q (hq ▸ hy)

/-- **Every nonempty regular chart of a limit with its null condition is `n`-dimensional**
(Bamler III, Subsection 15.1), over the child `NoncollapsedRFLimitSmoothSetChartDimStatement`. -/
theorem noncollapsedRFLimitRegularDimensionAt_of_child
    (hchart : NoncollapsedRFLimitSmoothSetChartDimStatement) :
    NoncollapsedRFLimitRegularDimensionAtStatement := by
  intro n _ Y₀ τ₀ Tinf L hnull φ p
  have hS := L.toSetting (empty_subset L.J)
  have hIn := L.pairs_nontrivial
  obtain ⟨⟨a, s⟩, hq⟩ := L.exists_smoothSet_mem_range_of_nullAt hnull hS hIn φ p
  obtain ⟨ψ, b, ht, hψ, hdim⟩ := hchart L hS hIn _ hq
  exact (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem φ ψ s.2 ht hψ.symm).trans hdim

end RicciFlow.Bamler.Structure
