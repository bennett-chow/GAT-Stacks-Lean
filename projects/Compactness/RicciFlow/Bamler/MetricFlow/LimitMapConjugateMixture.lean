/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugateLinear
import RicciFlow.Bamler.MetricFlow.LimitMapKernelDensity
import RicciFlow.MeasureTheory.Measure.FiniteMixture

/-!
# Claim 9.23.4(c) for finite mixtures of conjugate heat kernels

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`). Claim numbers
count the claim environments in that proof: 9.23.4(a) is the convergence of the conjugate heat
densities and 9.23.4(c) the densities of conjugate heat flows of `X^∞` at the times of `Q`
(l.5641). Lane L6c, step S4a (scout S-L6C, route R2′; P-S3K's plan `the project notes` §5).

For a time `T ∈ Q`, a finite set `F ⊆ X^∞_T` and weights `a ≥ 0` with `∑_{x ∈ F} a_x = 1`, the
conjugate heat flow `K(·, T) ∘ ∑_x a_x δ_x` from the finite mixture of point masses has on
`M' = D.spaceOpens` the density `∑_x a_x v^x`, where `v^x` are the kernel densities of S3K
(`KernelExtension.exists_kernel_density_forall`): it is nonnegative, solves the conjugate heat
equation of `g'|M'` on `(lo, T)`, represents `φ_{∞,w}^*` of the mixture at every `w ∈ (lo, T)`
and has mass at most `1` there.

The paper obtains Claim 9.23.4(c) for general conjugate heat flows either as in Theorem 6.15 or
from the case of conjugate heat kernels by the reproduction formula and parabolic estimates; this
file is the first step of the second route in the form of S-L6C: finite mixtures of kernels
(linearity of the pull-back, of `withDensity` and of the equation). The general flow is reached
in `LimitMapConjugateField` by weak approximation of its time-`T` measure (S4b) and fixed-flow
parabolic compactness (G3).

## Main results

* `KernelExtension.exists_mixture_density_of_kernel` (generic `E`): the mixture density, given
  densities of the kernels from every point of `X^∞_T` in the form of S3K.
* `KernelExtension.exists_mixture_density` (chart realizations): **S4a**, the densities of the
  kernels being S3K's.

## Labels

`exists_mixture_density_of_kernel` is **P** given its hypothesis. `exists_mixture_density` is
**C** on S3K's statement-level grounds only (stated for `X`, on the corrected domain: the window
`(lo, hi)` and `M' = D.spaceOpens`; through `Φ`, which exists on `MassPos`), and **P** given
`IsChartRealization`, `[NeZero n]` (as in S3K; dimension `0` is lane S7), `hb` and `hwk`. There is
no new K and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **Densities of finite mixtures of conjugate heat kernels** (Claim 9.23.4(c) for the
conjugate heat flow `K(·, T) ∘ ∑_{x ∈ F} a_x δ_x`, `T ∈ Q`, generic model space; the step S4a of
S-L6C's route R2′). Suppose every kernel `ν^∞_{x;·}` from a point `x ∈ X^∞_T` has on `M'` a
nonnegative density `v^x` as in S3K (`exists_kernel_density_forall`): a classical solution of the
conjugate heat equation of `g'|M'` on every `[c, d] ⊆ (lo, T)`, representing
`φ_{∞,w}^* ν^∞_{x;w}` with mass at most `1` at every `w ∈ (lo, T)`. Then for weights
`a ≥ 0` with `∑_{x ∈ F} a_x = 1`, `∑_{x ∈ F} a_x v^x` is such a density for the mixture: the
kernel of a mixture of point masses is the mixture of the rows
(`Measure.comp_finsetSum_smul_dirac`), and the pull-back by the measurable embedding
`φ_{∞,w}`, the density and the equation are linear (`IsConjugateHeatOn.finsetSum`). -/
theorem KernelExtension.exists_mixture_density_of_kernel (X : KernelExtension Φ Cs) {T : ℝ}
    (hTQ : T ∈ Φ.Q)
    (hker : ∀ x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩,
      ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
        (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
          ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
              ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
              (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
            (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
              ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
              fun p => ENNReal.ofReal (v w p)) ∧
        (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure 𝓘(ℝ, E)
            D.spaceOpens ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
        ∀ c d, D.lo < c → c ≤ d → d < T →
          IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v)
    (F : Finset ((P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩))
    (a : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩ → ℝ≥0)
    (ha : ∑ x ∈ F, a x = 1) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
      (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
        ((P none).flow.kernel ⟨w, D.times_none hw⟩ ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le ∘ₘ
            (∑ x ∈ F, a x • Measure.dirac x)).comap
            (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (v w p)) ∧
      (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure 𝓘(ℝ, E)
          D.spaceOpens ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
      ∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v := by
  classical
  have hT := (Φ.good T hTQ).1
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  choose vx hvx0 hvxid hvxm hvxpde using hker
  have hcont : ∀ x, ∀ w ∈ Ioo D.lo T, Continuous (vx x w) := fun x w hw =>
    ((hvxpde x w w hw.1 le_rfl hw.2).sliceSmooth w ⟨le_rfl, le_rfl⟩).continuous
  have hsum : ∀ w p, ENNReal.ofReal (∑ x ∈ F, (a x : ℝ) * vx x w p) =
      ∑ x ∈ F, (a x : ℝ≥0∞) * ENNReal.ofReal (vx x w p) := fun w p => by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (a x).coe_nonneg (hvx0 x w p)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_mul (a x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  -- the identity at every time of the window below `T`
  have hid : ∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
      ((P none).flow.kernel ⟨w, D.times_none hw⟩ ⟨T, D.times_none hT⟩ hwT.le ∘ₘ
          (∑ x ∈ F, a x • Measure.dirac x)).comap
          (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
          fun p => ENNReal.ofReal (∑ x ∈ F, (a x : ℝ) * vx x w p) := by
    intro w hw hwT
    have hι := (X.isOpenEmbedding_map_spaceOpens hw).measurableEmbedding
    rw [Measure.comp_finsetSum_smul_dirac]
    ext S hS
    rw [hι.comap_apply, Measure.coe_finsetSum, Finset.sum_apply, withDensity_apply _ hS]
    simp only [hsum]
    have hm : ∀ x, Measurable fun p : D.spaceOpens => ENNReal.ofReal (vx x w p) := fun x =>
      ENNReal.measurable_ofReal.comp (hcont x w ⟨hw.1, hwT⟩).measurable
    rw [lintegral_finsetSum F fun x _ => (hm x).const_mul (a x : ℝ≥0∞)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_const_mul _ (hm x), Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    congr 1
    have e := congrArg (fun ν : Measure D.spaceOpens => ν S) (hvxid x w hw hwT)
    rw [hι.comap_apply, withDensity_apply _ hS] at e
    exact e
  refine ⟨fun w p => ∑ x ∈ F, (a x : ℝ) * vx x w p,
    fun w p => Finset.sum_nonneg fun x _ => mul_nonneg (a x).coe_nonneg (hvx0 x w p), hid,
    fun w hw => ?_, fun c d hc hcd hd => ?_⟩
  · change ∫⁻ p, ENNReal.ofReal (∑ x ∈ F, (a x : ℝ) * vx x w p) ∂riemannianVolumeMeasure
      𝓘(ℝ, E) D.spaceOpens ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← hid w ⟨hw.1, hw.2.trans hT.2⟩ hw.2]
    refine (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet).trans
      ((measure_mono (subset_univ _)).trans (le_of_eq ?_))
    rw [Measure.comp_finsetSum_smul_dirac, Measure.coe_finsetSum, Finset.sum_apply]
    calc ∑ x ∈ F, (a x • (P none).flow.kernel ⟨w, D.times_none ⟨hw.1, hw.2.trans hT.2⟩⟩
            ⟨T, D.times_none hT⟩ hw.2.le x) univ
        = ∑ x ∈ F, (a x : ℝ≥0∞) := Finset.sum_congr rfl fun x _ => by
          rw [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
      _ = 1 := by rw [← ENNReal.ofNNReal_finsetSum, ha, ENNReal.coe_one]
  · exact IsConjugateHeatOn.finsetSum F (v := fun x w p => (a x : ℝ) * vx x w p)
      fun x _ => (hvxpde x c d hc hcd hd).const_mul (a x)

end General

/-! ### Chart realizations -/

section Chart

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **S4a: Claim 9.23.4(c) for finite mixtures of conjugate heat kernels, for chart
realizations** (P-S3K's plan §5, S4a). For `T ∈ Q`, a finite set `F ⊆ X^∞_T` and weights `a ≥ 0`
with `∑_{x ∈ F} a_x = 1`, the conjugate heat flow `K(·, T) ∘ ∑_{x ∈ F} a_x δ_x` has on `M'` a
nonnegative density solving the conjugate heat equation of `g'|M'` on `(lo, T)`, representing
its pull-back by `φ_{∞,w}` with mass at most `1` at every `w ∈ (lo, T)`:
`exists_mixture_density_of_kernel` with S3K's kernel densities
(`exists_kernel_density_forall`). -/
theorem KernelExtension.exists_mixture_density [NeZero n] {α : ℝ} {Φ : LimitMap D} {Cs : ℝ}
    (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    {T : ℝ} (hTQ : T ∈ Φ.Q) (F : Finset ((P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩))
    (a : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩ → ℝ≥0)
    (ha : ∑ x ∈ F, a x = 1) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
      (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
        ((P none).flow.kernel ⟨w, D.times_none hw⟩ ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le ∘ₘ
            (∑ x ∈ F, a x • Measure.dirac x)).comap
            (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun p => ENNReal.ofReal (v w p)) ∧
      (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D.spaceOpens
          ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
      ∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v :=
  X.exists_mixture_density_of_kernel hTQ
    (fun x => X.exists_kernel_density_forall h hb hwk hTQ x) F a ha

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
