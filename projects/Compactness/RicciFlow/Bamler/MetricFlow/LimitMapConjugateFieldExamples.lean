/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapConjugateField
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass
import RicciFlow.Bamler.MetricFlow.Lemma923ChartAssemblyExamples
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMassPos

/-!
# Examples: S4 and S6 for the realization exported by the witness

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23: Claim 9.23.8(a) (Definition 9.11(5) for `φ_∞`, L6c step S6) and the finite
mixtures of conjugate heat kernels in the proof of Claim 9.23.4(c) (step S4a). Composition of the
mass input (CP-M-c, `Witness.exists_chartRealization_massPos`) with
`KernelExtension.conjugateField_of_isChartRealization` and `KernelExtension.exists_mixture_density`,
and the linearity lemmas and S4b on concrete instances.

* For a witness of smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, the realization exported
  by `Witness.exists_chartRealization_massPos` has limit maps (Claim 9.23.3), and, when the chart
  dimension `n` is nonzero, every kernel extension of every limit map satisfies the frozen
  `KernelExtension.ConjugateField`. The hypotheses `IsChartRealization`, `hb` and `hwk` of S6 are
  exactly the exported ones; no hypothesis beyond the setting and `n ≠ 0` is used.
* For the same realization, the half-and-half mixture of the conjugate heat kernels from two
  distinct points of `X^∞_T`, `T ∈ Q`, has on `M'` a nonnegative density solving the conjugate
  heat equation of `g'|M'` on `(lo, T)` (S4a).
* Linearity on the constant solutions on `ℝ⁰` (Air's `isConjugateHeatOn_const_of_fin_zero`), and
  S4b for a point mass on `ℝ`.

The dimension `0` is not covered for chart realizations: S3K, and with it S4 and S6, need
`[NeZero n]` (IC-77's slab limit and G3 use the mean-value bound). Air's
`pointRealization_conjugateField` proves `ConjugateField` for every kernel extension of every limit
map of the `0`-dimensional `pointRealization`, whose limit is the static `LocalFlowLimit`
`pointLimit` and not a chart realization; it shows that `ConjugateField` is satisfiable in
dimension `0` but is not an instance of S6.
-/

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ConjugateFieldWitnessExamples

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : NNReal}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **S6 for the witness's realization, with no hypothesis beyond the setting and `n ≠ 0`**: the
realization of `Witness.exists_chartRealization_massPos` has a limit map, and, in nonzero chart
dimension, every kernel extension of every limit map satisfies `KernelExtension.ConjugateField`
(Claim 9.23.8(a)). -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point),
      Nonempty (LimitMap D) ∧
        (n ≠ 0 → ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs), X.ConjugateField) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  refine ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp, fun hn0 Φ Cs X => ?_⟩
  have : NeZero n := ⟨hn0⟩
  exact X.conjugateField_of_isChartRealization hC hb hwk

/-- **S4a for the witness's realization**: in nonzero chart dimension, for every kernel extension
of every limit map, every `T ∈ Q` and distinct `x₁, x₂ ∈ X^∞_T`, the mixture
`(ν_{x₁;·} + ν_{x₂;·}) / 2` has on `M'` a nonnegative density solving the conjugate heat equation
of `g'|M'` on `(lo, T)` and representing its pull-back at every time of the window below `T`. -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point),
      Nonempty (LimitMap D) ∧ (n ≠ 0 →
        ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs) (T : ℝ) (hTQ : T ∈ Φ.Q)
          (x₁ x₂ : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩), x₁ ≠ x₂ →
          ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
            (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
              ((1 / 2 : ℝ≥0) • (P none).flow.kernel ⟨w, D.times_none hw⟩
                    ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x₁ +
                  (1 / 2 : ℝ≥0) • (P none).flow.kernel ⟨w, D.times_none hw⟩
                    ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x₂).comap
                  (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
                (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
                  ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
                  fun p => ENNReal.ofReal (v w p)) ∧
            ∀ c d, D.lo < c → c ≤ d → d < T →
              IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v) := by
  classical
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  refine ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp,
    fun hn0 Φ Cs X T hTQ x₁ x₂ hne => ?_⟩
  have : NeZero n := ⟨hn0⟩
  have key := X.exists_mixture_density hC hb hwk hTQ {x₁, x₂} (fun _ => 1 / 2)
    (by rw [Finset.sum_pair hne]; exact add_halves 1)
  obtain ⟨v, hv0, hvid, -, hvpde⟩ := key
  -- term mode: in the chart context, `rw` on these measures times out at `whnf` (as in S3K)
  exact ⟨v, hv0, fun w hw hwT => (congrArg
    (fun ν => Measure.comap (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) ν)
    ((Measure.comp_finsetSum_smul_dirac _ {x₁, x₂} fun _ => 1 / 2).trans
      (Finset.sum_pair hne))).symm.trans (hvid w hw hwT), hvpde⟩

/-- **Linearity on concrete solutions**: on `ℝ⁰` with its Euclidean metric, the constants solve
the conjugate heat equation (`isConjugateHeatOn_const_of_fin_zero`), hence so does `2 · 5 + 7`
(`IsConjugateHeatOn.const_mul`, `IsConjugateHeatOn.add`). -/
example (c d : ℝ) :
    IsConjugateHeatOn (fun _ : ℝ =>
      (euclideanMetric : SmoothRiemannianMetric (𝓡 0) (EuclideanSpace ℝ (Fin 0)))) c d
      fun _ _ => 2 * 5 + 7 :=
  ((Examples.isConjugateHeatOn_const_of_fin_zero euclideanMetric 5 c d).const_mul 2).add
    (Examples.isConjugateHeatOn_const_of_fin_zero euclideanMetric 7 c d)

/-- **Finite sums on concrete solutions**: on `ℝ⁰` with its Euclidean metric,
`∑_{i < 3} i` solves the conjugate heat equation (`IsConjugateHeatOn.finsetSum`). -/
example (c d : ℝ) :
    IsConjugateHeatOn (fun _ : ℝ =>
      (euclideanMetric : SmoothRiemannianMetric (𝓡 0) (EuclideanSpace ℝ (Fin 0)))) c d
      fun _ _ => ∑ i ∈ Finset.range 3, (i : ℝ) :=
  IsConjugateHeatOn.finsetSum (Finset.range 3) fun i _ =>
    Examples.isConjugateHeatOn_const_of_fin_zero euclideanMetric (i : ℝ) c d

/-- **The zero solution** for the Euclidean metric on `ℝ²` (`IsConjugateHeatOn.zero`). -/
example : IsConjugateHeatOn (fun _ : ℝ =>
    (euclideanMetric : SmoothRiemannianMetric (𝓡 2) (EuclideanSpace ℝ (Fin 2)))) 0 1
    fun _ _ => 0 :=
  IsConjugateHeatOn.zero _ 0 1

/-- **S4b for a point mass**: `δ_0` on `ℝ` is the weak limit of finite mixtures of point
masses. -/
example : ∃ (F : ℕ → Finset ℝ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ → ProbabilityMeasure ℝ),
    (∀ j, ∑ x ∈ F j, a j x = 1) ∧
    (∀ j, (m j : Measure ℝ) = ∑ x ∈ F j, a j x • Measure.dirac x) ∧
    Filter.Tendsto m Filter.atTop (nhds ⟨Measure.dirac 0, inferInstance⟩) :=
  ProbabilityMeasure.exists_tendsto_finite_mixture _

/-! ### Witnesses from review R-S4 (A2, A3)

Every binder inhabited at the witness's realizations: the consumer theorems R2–R4 of review R-S4,
restated as examples (its R1 is the first example of this file). -/

/-- **S6 along every subsequence at Air's uniform realization** (UC-D,
`Witness.exists_uniform_chartRealization_massPos`; outer radius `4 * (√(distortion n) * r)`). At
the reindexed realization, S6 is applied with named arguments; dot notation times out at `whnf`
there (R-S4 A2, the form Air uses for L6b). -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (r : ℝ) (hr : 0 < r), ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (n : ℕ) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
        (L : ChartFlowLimit c hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)))
        (D : Realization (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J H L τ xInf
          (fun k => wt.point (σ k))),
        Nonempty (LimitMap D) ∧
          (n ≠ 0 → ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs), X.ConjugateField) := by
  obtain ⟨r, hr, α, δu, ρu, A', -, -, -, -, hσ⟩ :=
    wt.exists_uniform_chartRealization_massPos hS hlt
  refine ⟨r, hr, fun σ hσm => ?_⟩
  obtain ⟨n, φ₀, -, ψ, hn, yk, hb, hwk, -, L, D, hC, hmp, -⟩ := hσ σ hσm
  refine ⟨n, _, _, L, D, D.exists_limitMap hmp, fun hn0 Φ Cs X => ?_⟩
  have : NeZero n := ⟨hn0⟩
  exact KernelExtension.conjugateField_of_isChartRealization (P := fun o => P (o.map σ))
    (C := C.reindex (Option.map σ)) (xs := fun k => wt.point (σ k)) (φ₀ := φ₀) (ψ := ψ)
    (L := L) (D := D) X hC hb hwk

/-- **S6 with every binder inhabited**: at the realization of
`Witness.exists_chartRealization_massPos`, a limit map, a kernel extension with `0 < Cs`, a time
`T ∈ Q`, the centre's point of `X^∞_T` and a nonempty `M'`. In nonzero chart dimension, the frozen
`ConjugateField` applied to the conjugate heat kernel from that point, restricted to
`J' = (lo, T)`, gives a nonnegative density on `M'` representing it at every time of `J'` and
solving the conjugate heat equation of `g'|M'` (R-S4 A3). -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point) (Φ : LimitMap D) (Cs : ℝ)
      (X : KernelExtension Φ Cs) (T : ℝ) (hTQ : T ∈ Φ.Q)
      (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩)
      (hJ : Ioo D.lo T ⊆ Ioo D.lo D.hi) (hJT : Ioo D.lo T ⊆ (P none).times ∩ Iic T),
      0 < Cs ∧ Nonempty D.spaceOpens ∧ (Ioo D.lo T).Nonempty ∧ (n ≠ 0 → X.ConjugateField ∧
      ∃ v : ℝ → D.spaceOpens → ℝ, (∀ t ∈ Ioo D.lo T, ∀ y, 0 ≤ v t y) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo D.lo T),
          Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
            (((conjugateHeatKernel (P none).flow ⟨T, D.times_none (Φ.good T hTQ).1⟩ x).crossRestrict
              (hJ.trans D.times_none) hJT).probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
            ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
        ∀ c ∈ Ioo D.lo T, ∀ d ∈ Ioo D.lo T, c ≤ d →
          IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v) := by
  obtain ⟨n, r, α, hr, -, φ₀, -, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, hCs, ⟨X⟩⟩ := Φ.exists_kernelExtension
  obtain ⟨T, hTQ⟩ : Φ.Q.Nonempty := closure_nonempty_iff.1 ⟨_, Φ.dense D.time_mem⟩
  have hT := (Φ.good T hTQ).1
  have hJ : Ioo D.lo T ⊆ Ioo D.lo D.hi := Ioo_subset_Ioo_right hT.2.le
  have hJT : Ioo D.lo T ⊆ (P none).times ∩ Iic T := fun s hs =>
    ⟨D.times_none (hJ hs), hs.2.le⟩
  refine ⟨n, r, hr, _, _, L, D, Φ, Cs, X, T, hTQ,
    Φ.map T hTQ ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩, hJ, hJT, hCs,
    ⟨⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩⟩, nonempty_Ioo.2 hT.1, fun hn0 => ?_⟩
  have : NeZero n := ⟨hn0⟩
  have hX := X.conjugateField_of_isChartRealization hC hb hwk
  exact ⟨hX, hX (Ioo D.lo T) hJ ordConnected_Ioo (fun s hs =>
    ⟨(s + T) / 2, ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩, by linarith [hs.2]⟩) _⟩


/-- **S4a with every binder inhabited** (the one-point mixture `F = {x}`, `a = 1`, at the centre's
point of `X^∞_T`, `T ∈ Q`): the existing S4a example needs two distinct points of `X^∞_T`, which
may not exist (R-S4 A3). -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point) (Φ : LimitMap D) (Cs : ℝ)
      (X : KernelExtension Φ Cs) (T : ℝ) (hTQ : T ∈ Φ.Q)
      (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩),
      0 < Cs ∧ (n ≠ 0 →
      ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
        (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
          ((P none).flow.kernel ⟨w, D.times_none hw⟩ ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le ∘ₘ
              (∑ y ∈ {x}, (fun _ => (1 : ℝ≥0)) y • Measure.dirac y)).comap
              (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
            (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
              ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
              fun p => ENNReal.ofReal (v w p)) ∧
        (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
        ∀ c d, D.lo < c → c ≤ d → d < T →
          IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v) := by
  obtain ⟨n, r, α, hr, -, φ₀, -, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, hCs, ⟨X⟩⟩ := Φ.exists_kernelExtension
  obtain ⟨T, hTQ⟩ : Φ.Q.Nonempty := closure_nonempty_iff.1 ⟨_, Φ.dense D.time_mem⟩
  refine ⟨n, r, hr, _, _, L, D, Φ, Cs, X, T, hTQ,
    Φ.map T hTQ ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩, hCs, fun hn0 => ?_⟩
  have : NeZero n := ⟨hn0⟩
  exact X.exists_mixture_density hC hb hwk hTQ _ (fun _ => 1) (Finset.sum_singleton _ _)

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ConjugateFieldWitnessExamples

end
