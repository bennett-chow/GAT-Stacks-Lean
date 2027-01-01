/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSmallScalePrime
import RicciFlow.Bamler.Structure.NashEntropyConv
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # From one good scale to all smaller good scales, primed rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a), (c)
(l.5251, l.5256), with the monotonicity of the pointed Nash entropy in the scale (Bamler I,
Proposition 5.2).

* `pointedNashEntropy_antitoneOn_window`: on a closed window `[a, T]` of a Ricci flow with its
  heat kernel, `τ ↦ 𝒩_{x,T}(τ)` is non-increasing on `(0, T - a]`.
* `nashSmallScaleLowerBound'_of_smallScale`: `NashSmallScaleLowerBoundStatement' E` from
  `NashTransferSmallScaleStatement' E` (one good scale `r₀` with `𝒩_z(r₀²) ≥ -ε/2`). Row points
  `x_k → z`; Theorem 15.45(a)′ (`nashTransferEntropyConvergence'`, proved) at `r₀` makes the
  rows' entropies `> -ε` at `r₀`; the rows are monotone in the scale, so they are `> -ε` at
  every `r ≤ r₀`; Theorem 15.45(a)′ at a good `r < r₀` passes this to `𝒩_z(r²)`.

So, given 15.45(a)′, the lower-bound child is equivalent to the existential small-scale
statement (the converse is `nashTransferSmallScale'_of_children` with the null child).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
universe u uE

namespace RicciFlow.Bamler.Entropy

section Window

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E')]

/-- **Scale monotonicity of the pointed Nash entropy on a closed window** (Bamler I,
Proposition 5.2): `τ ↦ 𝒩_{x,T}(τ)` is non-increasing on `(0, T - a]` when `[a, T]` lies in the
domain of a Ricci flow with its evolving heat kernel. -/
theorem pointedNashEntropy_antitoneOn_window
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {a T : ℝ}
    (haT : a < T) (hwindow : Icc a T ⊆ J) (x : M) :
    AntitoneOn (fun τ => pointedNashEntropy g K (T - τ) T x) (Ioc 0 (T - a)) := by
  classical
  let D := RealTimeInterval.closed a T haT.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc haT (fun _ h => h)
  have hk : IsEvolvingHeatKernel S.family.metric a T K := hK a T haT hwindow
  have hg : MetricFamilyLocallySmoothOn S.family.metric a T :=
    hflow.metric_local_extension.mono hwindow
  have hn : 0 < Module.finrank ℝ E' := Nat.pos_of_ne_zero (NeZero.ne _)
  exact pointedNashEntropy_antitoneOn_scale S hS hk hg le_rfl (fun _ h => h) (fun _ h => h) hn x

end Window

end RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **The lower-bound child from one good scale** (Bamler III `Thm_NN_in_limit` (a), (c)).
`NashTransferSmallScaleStatement' E` at `ε / 2` gives a good scale `r₀`, which is the `δ`. -/
theorem nashSmallScaleLowerBound'_of_smallScale (hc : NashTransferSmallScaleStatement'.{u} E) :
    NashSmallScaleLowerBoundStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop ε hε
  obtain ⟨r₀, hr₀, hb₀, hn₀, hN₀⟩ :=
    hc P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop (ε / 2) (half_pos hε)
  refine ⟨r₀, hr₀, fun r hr hrr hbase hnull => ?_⟩
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated z
  subst hX
  have h0 := nashTransferEntropyConvergence' E P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r₀ hr₀ hb₀
    hconv hn₀
  have h1 := nashTransferEntropyConvergence' E P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r hr hbase
    hconv hnull
  have hlt : -ε < limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r₀ ^ 2) := by
    linarith
  refine ge_of_tendsto h1 ?_
  filter_upwards [h0.eventually (lt_mem_nhds hlt),
    NashSupportRow.eventually_Icc_subset hS (fun k => (ρ k).toNashSupportRow) X hb₀ hconv]
    with k hk hIcc
  set tk : ℝ := ((X (some k)).time : ℝ) with htk
  have hanti := pointedNashEntropy_antitoneOn_window (ρ k).isRicciFlowOn (ρ k).isKernel
    (sub_lt_self tk (pow_pos hr₀ 2)) hIcc ((ρ k).point (X (some k)))
  have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr.le hrr.le 2
  have hm1 : r ^ 2 ∈ Ioc (0 : ℝ) (tk - (tk - r₀ ^ 2)) :=
    ⟨pow_pos hr 2, by rw [sub_sub_cancel]; exact hsq⟩
  have hm2 : r₀ ^ 2 ∈ Ioc (0 : ℝ) (tk - (tk - r₀ ^ 2)) :=
    ⟨pow_pos hr₀ 2, by rw [sub_sub_cancel]⟩
  have hmono := hanti hm1 hm2 hsq
  simp only at hmono
  linarith

end RicciFlow.Bamler.Structure
