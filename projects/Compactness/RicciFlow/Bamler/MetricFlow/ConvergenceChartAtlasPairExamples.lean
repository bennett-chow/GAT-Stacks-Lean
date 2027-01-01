/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPair
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTransition
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAdapterExamples

/-!
# Non-vacuity of the pair items A3 and A5 of the atlas form of Theorem 9.21

Examples for `ConvergenceChart.transitions_tendsto` (Claim 9.21.1) and
`ConvergenceChart.heatKernel_pair_tendsto` (Theorem 9.21(b)) of Bamler, *Compactness theory of
the space of super Ricci flows*, in the atlas form whose members are F0's `ConvergenceChart`
(Definition 9.20 read chartwise; the plan is scout S-L9's).

- `interiorMember K`: an atlas member `K` opened to the interior of its chart times by
  `ConvergenceChart.restrict` (review R-L9B, A2). It meets `K` at every point of `K` at an
  interior time (`toSpaceTime_interiorMember`), so `K` and `interiorMember K` form a pair whose
  limit charts overlap.
- `transitions_interiorMember`, `heatKernel_pair_interiorMember`: both headlines on that pair,
  with the hypotheses of the two predicates met at one chart point `p`.
- `pointRealization_pair_tendsto`: the atlas member of A0d for the one-point realization
  `pointRealization` (`pointRealization_exists_convergenceChart`), whose image contains
  `x_∞ = basePoint`, with both headlines at the centre and the times `0` and `1/4` of its window
  `(-1/2, 1/2)`, and F0's two predicates for the member paired with itself and with
  `interiorMember`. Like its source it is conditional on the hereditary Theorem 9.21(f) of that
  member, which is not discharged in the library at this base.

The examples are dimension `0` in the last item, so they show that the hypotheses are jointly
satisfiable with a nonempty image; they do not exercise the estimates.
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.AtlasPairExamples

open Lemma923Map Lemma923Map.Examples

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **An atlas member opened to the interior of its chart times**: `ConvergenceChart.restrict`
at `V = ⊤` and `T = interior K.lim.times`, the opening of A2's members proposed by review R-L9B
(A2) for the atlas form of Theorem 9.21 (Definition 9.20 read chartwise; S-L9's plan). Its times
are open, so F0's Theorem 9.21(b) predicate applies to it
(`ConvergenceChart.heatKernelPairTendsto_of_isOpen`). Example data, a definition (D). -/
abbrev interiorMember (K : ConvergenceChart P C J) : ConvergenceChart P C J :=
  K.restrict ⊤ (interior K.lim.times) interior_subset K.lim.ordConnected_times.interior
    fun _ ht => mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds ht)

/-- The chart times of `interiorMember K` are the interior of those of `K`, an open set. -/
example (K : ConvergenceChart P C J) :
    (interiorMember K).lim.times = interior K.lim.times ∧
      IsOpen (interiorMember K).lim.times :=
  ⟨rfl, isOpen_interior⟩

/-- **`K` and `interiorMember K` meet at every point of `K` at an interior time**: the two limit
charts agree there, so the hypothesis of Claim 9.21.1 (`TransitionsTendstoId`) is met at
`(p, ⟨p, trivial⟩, t)`. Non-vacuity (P) of the pair items of S-L9's plan. -/
theorem toSpaceTime_interiorMember (K : ConvergenceChart P C J) (p : K.lim.Carrier) {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    K.lim.toSpaceTime (p, ⟨t, interior_subset ht⟩) =
      (interiorMember K).lim.toSpaceTime (⟨p, trivial⟩, ⟨t, ht⟩) :=
  rfl

/-- **Claim 9.21.1 on the pair `K`, `interiorMember K` at a common point**: at a point `p` of `K`
at an interior time `t`, for every `ε` there is `δ` such that for large `n` every `p'` within `δ`
of `p` is sent by the stage charts within `ε` of its limit transition. The headline
`ConvergenceChart.transitions_tendsto` with its hypotheses discharged by
`toSpaceTime_interiorMember`. Non-vacuity (P) of S-L9's A3. -/
theorem transitions_interiorMember (K : ConvergenceChart P C J) (p : K.lim.Carrier) {t : ℝ}
    (ht : t ∈ interior K.lim.times) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ p' : K.lim.Carrier,
      riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric t) p p' < ENNReal.ofReal δ →
      ∃ (q' q'' : (interiorMember K).lim.Carrier) (hαn : t ∈ (K.chart n).times)
        (hβn : t ∈ ((interiorMember K).chart n).times),
        (K.chart n).toSpaceTime (K.toCarrier n p', ⟨t, hαn⟩) =
          ((interiorMember K).chart n).toSpaceTime
            ((interiorMember K).toCarrier n q', ⟨t, hβn⟩) ∧
        K.lim.toSpaceTime (p', ⟨t, interior_subset ht⟩) =
          (interiorMember K).lim.toSpaceTime (q'', ⟨t, ht⟩) ∧
        riemannianEDistOf (I := 𝓡 (interiorMember K).lim.dim)
          ((interiorMember K).lim.metric t) q' q'' < ENNReal.ofReal ε :=
  K.transitions_tendsto (interiorMember K) p ⟨p, trivial⟩ t (interior_subset ht) ht
    (toSpaceTime_interiorMember K p ht) ε hε

/-- **Theorem 9.21(b) on the pair `K`, `interiorMember K` at one chart point**: for a point `p`
of `K`, a chart time `s` and an interior chart time `t < s` (V-9's sign), the heat kernels of
the regular parts at the stage points `(ψ_n(p, s), ψ_n(p, t))` converge to
`K^∞(K.lim(p, s), K.lim(p, t))`. The headline `ConvergenceChart.heatKernel_pair_tendsto` for
`Kα = K` and `Kβ = interiorMember K`, read back on `K`. Non-vacuity (P) of S-L9's A5. -/
theorem heatKernel_pair_interiorMember {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (p : K.lim.Carrier) {s t : ℝ} (hs : s ∈ K.lim.times)
    (ht : t ∈ interior K.lim.times) (hts : t < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (hsn : s ∈ (K.chart n).times) (htn : t ∈ (K.chart n).times),
      |(P (some n)).flow.regularPartHeatKernel
          ((K.chart n).toSpaceTime (K.toCarrier n p, ⟨s, hsn⟩))
          ((K.chart n).toSpaceTime (K.toCarrier n p, ⟨t, htn⟩)) -
        (P none).flow.regularPartHeatKernel (K.lim.toSpaceTime (p, ⟨s, hs⟩))
          (K.lim.toSpaceTime (p, ⟨t, interior_subset ht⟩))| < ε :=
  K.heatKernel_pair_tendsto hS (interiorMember K) p ⟨p, trivial⟩ s t hs
    ⟨ht, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds ht)⟩ hts ε hε

end Generic

/-! ### The atlas member of the one-point realization -/

/-- **Both headlines on A0d's atlas member for `pointRealization`, given (f)**: there are limit
maps and an extension of them such that, whenever the hereditary Theorem 9.21(f) holds for
`φ_∞`, the atlas member `K` of `pointRealization_exists_convergenceChart` (limit chart `φ_∞`,
times `(-1/2, 1/2)`) has a point `p` over `x_∞ = basePoint` at time `0`; Claim 9.21.1 holds for
`K` and `interiorMember K` at `p` and time `0`; Theorem 9.21(b) holds at `p` for the times
`1/4` and `0` (V-9's sign); and F0's predicates `TransitionsTendstoId` and
`HeatKernelPairTendsto` hold for `K` paired with itself and with `interiorMember K`. The
headlines `ConvergenceChart.transitions_tendsto` and `ConvergenceChart.heatKernel_pair_tendsto`
(with `Setting` from `pointPair_setting`), on a member with nonempty image. Non-vacuity (P) of
S-L9's A3 and A5, conditional on (f) as its source is. -/
theorem pointRealization_pair_tendsto :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      ∃ hheat : X.HeatField, ∃ hconj : X.ConjugateField,
        (∀ κ : ℕ → ℕ, StrictMono κ →
          ConjugateTendsto (fun _ : Option ℕ => pointPair)
            ((pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))).reindex
              (Option.map κ))
            (X.toRegularChart hheat hconj) (fun k => pointRealization.chart (Φ.d (κ k)))
            (fun k => X.stageMap hheat hconj (κ k))) →
        ∃ K : ConvergenceChart (fun _ : Option ℕ => pointPair)
            (pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))) univ,
          K.lim = X.toRegularChart hheat hconj ∧
          ∃ (p : K.lim.Carrier) (h0 : (0 : ℝ) ∈ interior K.lim.times)
            (h1 : (1 / 4 : ℝ) ∈ K.lim.times),
            K.lim.toSpaceTime (p, ⟨0, interior_subset h0⟩) = basePoint ∧
            (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ p' : K.lim.Carrier,
              riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric 0) p p' <
                ENNReal.ofReal δ →
              ∃ (q' q'' : (interiorMember K).lim.Carrier) (hαn : (0 : ℝ) ∈ (K.chart n).times)
                (hβn : (0 : ℝ) ∈ ((interiorMember K).chart n).times),
                (K.chart n).toSpaceTime (K.toCarrier n p', ⟨0, hαn⟩) =
                  ((interiorMember K).chart n).toSpaceTime
                    ((interiorMember K).toCarrier n q', ⟨0, hβn⟩) ∧
                K.lim.toSpaceTime (p', ⟨0, interior_subset h0⟩) =
                  (interiorMember K).lim.toSpaceTime (q'', ⟨0, h0⟩) ∧
                riemannianEDistOf (I := 𝓡 (interiorMember K).lim.dim)
                  ((interiorMember K).lim.metric 0) q' q'' < ENNReal.ofReal ε) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
              ∀ (hsn : (1 / 4 : ℝ) ∈ (K.chart n).times) (htn : (0 : ℝ) ∈ (K.chart n).times),
                |pointPair.flow.regularPartHeatKernel
                    ((K.chart n).toSpaceTime (K.toCarrier n p, ⟨1 / 4, hsn⟩))
                    ((K.chart n).toSpaceTime (K.toCarrier n p, ⟨0, htn⟩)) -
                  pointPair.flow.regularPartHeatKernel (K.lim.toSpaceTime (p, ⟨1 / 4, h1⟩))
                    (K.lim.toSpaceTime (p, ⟨0, interior_subset h0⟩))| < ε) ∧
            TransitionsTendstoId K K ∧ TransitionsTendstoId K (interiorMember K) ∧
            HeatKernelPairTendsto K K ∧ HeatKernelPairTendsto K (interiorMember K) := by
  obtain ⟨Φ, Cs, X, hheat, hconj, hK⟩ := pointRealization_exists_convergenceChart
  refine ⟨Φ, Cs, X, hheat, hconj, fun hf => ?_⟩
  obtain ⟨K, hKlim, -⟩ := hK hf
  have hS : Setting (fun _ : Option ℕ => pointPair)
      (pointCorrespondence.reindex (Option.map (pointRealization.idx ∘ Φ.d))) univ 0 :=
    pointPair_setting.comp_strictMono (pointRealization.strictMono_idx.comp Φ.strictMono_d)
  have htimes : K.lim.times = Ioo (-1 / 2) (1 / 2) := by
    rw [hKlim]
    rfl
  have hopen : IsOpen K.lim.times := by
    rw [htimes]
    exact isOpen_Ioo
  have h0 : (0 : ℝ) ∈ interior K.lim.times := by
    rw [hopen.interior_eq, htimes]
    norm_num
  have h1 : (1 / 4 : ℝ) ∈ K.lim.times := by
    rw [htimes]
    norm_num
  have hp : ∃ p : K.lim.Carrier,
      K.lim.toSpaceTime (p, ⟨0, interior_subset h0⟩) = basePoint := by
    revert h0
    rw [hKlim]
    exact fun _ => ⟨_, X.toRegularChart_toSpaceTime_center hheat hconj⟩
  obtain ⟨p, hp⟩ := hp
  exact ⟨K, hKlim, p, h0, h1, hp, fun ε hε => transitions_interiorMember K p h0 hε,
    fun ε hε => heatKernel_pair_interiorMember hS K p h1 h0 (by norm_num) hε,
    K.transitions_tendsto K, K.transitions_tendsto (interiorMember K),
    K.heatKernelPairTendsto_of_isOpen hS K hopen,
    K.heatKernelPairTendsto_of_isOpen hS (interiorMember K) isOpen_interior⟩

end Bamler.MetricFlow.SmoothConvergence.AtlasPairExamples

end
