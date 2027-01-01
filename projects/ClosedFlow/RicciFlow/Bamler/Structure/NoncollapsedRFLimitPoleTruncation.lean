/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleDataProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimitPoleKernel
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryRestriction
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryPointConvergence

/-! # The truncation at a converging pole sequence, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `subsec_setup_limit` (l.4471–4480),
`Prop_cover_sublevel_tdrrm` (l.4931–4945); Bamler II, arXiv:2003.07708v2, Section 6.8 and
Definition 6.22 (the pair of the past of a point).

`noncollapsedRFLimitPoleTruncation_of_children` proves
`NoncollapsedRFLimitPoleTruncationStatement` (`NoncollapsedRFLimitPoleDataProof.lean`) over two
children, which split the statement into its limit part and its correspondence part.

* `NoncollapsedRFLimitPoleTruncationLimitStatement`: the truncated limit `𝒳_{≤ T}` with its
  point `x'`, a flow isometry `e` of its open past `𝒳_{< T}` onto `𝒳_{< T}` carrying `ν_{x'}` to
  `ν_{x₁}`, and the map `ι` (equal to `e` before `T`), with the fields of the statement that do
  not involve the rows.
* `NoncollapsedRFLimitPoleTruncationCorrespondenceStatement`: for ANY such `𝒳_{≤ T}`, `x'`, `e`,
  a correspondence `ℭ` of `𝒳_{≤ T}` with the truncated rows in which the pole kernels converge
  and through which converging families are transferred to `𝔉 ∘ ψ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

open NoncollapsedRFLimit

/-- The open past of a limit time sits in its closed past. -/
theorem pastTimes_Iio_subset_Iic {I : Set ℝ} (T : ℝ) : I ∩ Iio T ⊆ I ∩ Iic T :=
  inter_subset_inter_right _ Iio_subset_Iic_self

/-! ## The children -/

/-- **Child: the truncated limit.** For a point `x₁` of the limit at time `T`, there are a flow
`𝒳'` over `(-T_∞, 0) ∩ (-∞, T]` with a point `x'` at `T`, a flow isometry `e` from `𝒳'_{< T}`
onto `𝒳_{< T}` pushing `ν_{x'}` to `ν_{x₁}`, and `ι : 𝒳' → 𝒳`, equal to `e` before `T`, such
that `𝒳'` is `H_n`-concentrated, `ν_{x'}` has full support, and `ι` preserves times, sends `x'`
to `x₁`, pulls back parabolic neighbourhoods and is onto `{t < T}`.

*Source.* Bamler II, Section 6.8, Definition 6.22; Remark 5.9 (one-point extension).

*Why true.* `𝒳'` is the one-point extension at `T` (`exists_singletonExtension`) of the pointed
past pair `MetricFlow.pointedPastPair` of `x₁`, whose flow is the support flow before `T` with the
kernels `ν_{x₁;·}`; `e` is the extension isometry followed by the support inclusion (the slices of
`𝒳` are their supports, `limit_sliceSupport_eq_univ`). The kernels of the singleton point are the
distinguished probabilities `ν_{x₁;·}`. `H_n`-concentration: the support flow is concentrated and
`Var(ν_{x₁;t}) ≤ H_n (T - t)`. Parabolic neighbourhoods are defined by `W₁` of kernels, preserved
by `e` and, at `T`, by `ν_{x'} ↦ ν_{x₁}`. -/
def NoncollapsedRFLimitPoleTruncationLimitStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x₁ : L.flow.SpaceTime),
    ∃ (Finf : MetricFlow.{0} (L.limit.times ∩ Iic (x₁.time : ℝ)))
      (pinf : Finf.Slice ⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩)
      (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic (x₁.time : ℝ)))
        (L.flow.restrict (inter_subset_left :
          L.limit.times ∩ Iio (x₁.time : ℝ) ⊆ L.limit.times)))
      (ι : Finf.SpaceTime → L.flow.SpaceTime),
      let ν := Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf
      e.mapConjugateHeatFlow (ν.restrict Finf (pastTimes_Iio_subset_Iic (x₁.time : ℝ))) =
          L.flow.kernelFlowFrom x₁.time x₁.point inter_subset_left (fun _ hs => hs.2.le) ∧
        (∀ (w : Finf.SpaceTime) (hw : (w.time : ℝ) < x₁.time),
          ι w = ⟨⟨w.time, w.time.2.1⟩, e.slice ⟨w.time, w.time.2.1, hw⟩ w.point⟩) ∧
        Finf.IsHConcentrated (bamlerHn n) ∧
        (∀ t, (ν.probability t : Measure (Finf.Slice t)).support = univ) ∧
        (∀ w, ((ι w).time : ℝ) = w.time) ∧
        ι ⟨⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩, pinf⟩ = x₁ ∧
        (∀ (w : Finf.SpaceTime) (A Tm Tp : ℝ≥0)
          (hb : (w.time : ℝ) - Tm ∈ L.limit.times ∩ Iic (x₁.time : ℝ))
          (hb' : ((ι w).time : ℝ) - Tm ∈ L.limit.times),
          ι ⁻¹' L.flow.parabolicNeighborhood (ι w) A Tm Tp hb' =
            Finf.parabolicNeighborhood w A Tm Tp hb) ∧
        (∀ z : L.flow.SpaceTime, (z.time : ℝ) < x₁.time → ∃ w, ι w = z)

/-- **Child: the truncated correspondence.** In the setting of
`NoncollapsedRFLimitPoleTruncationStatement`, let `𝒳'` be any flow over
`(-T_∞, 0) ∩ (-∞, T]` with a point `x'` at `T` and a flow isometry `e : 𝒳'_{< T} → 𝒳_{< T}`
pushing `ν_{x'}` to `ν_{x₁}`. Then there is a correspondence `ℭ` of `𝒳'` with the truncated rows
such that the pole kernels converge to `ν_{x'}` within `ℭ` on every compact `[a, b]`, and for
every family converging within `ℭ` to a point `z` before `T`, the truncated radii converge to
`R₀ (e z)`.

*Source.* Bamler III, `subsec_setup_limit` (l.4471–4480), `Prop_cover_sublevel_tdrrm`
(l.4931–4945); Bamler II, Theorem 6.18 (ii).

*Why true.* `ℭ` is `𝔉 ∘ ψ` truncated at the open pasts of `T` (`Correspondence.truncate`),
transported along `e` and along the identities of the row slices (the support slices of the row
conjugate flows are all of `M`, `row_support_eq_univ`; `transportFlowIsometry`), read as a
correspondence of the full flows and enlarged to the ambient times `≤ T` with no new embedding
times. The pole kernels converge in the truncated `𝔉 ∘ ψ` by
`tendsto_fDistanceWithin_truncate_poleKernel`; transport keeps the distance
(`fDistanceWithin_restrictTime_transportFlowIsometry`), and the single new ambient time `T` is
null. A family converging within `ℭ` to `z` before `T` converges within `𝔉 ∘ ψ` to `e z`: its
backward kernels are those of the rows, the embeddings are those of `𝔉`, and the ambient times
of `𝔉` missing from `ℭ` before `t(z)` are the null set `(-T_∞, 0) \ 𝒳.times`. Then `R₀` applies
(`IsTruncSubseqRadius`). -/
def NoncollapsedRFLimitPoleTruncationCorrespondenceStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x₁ : L.flow.SpaceTime) (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime),
    X none = x₁ →
    (L.C.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅ →
    ∀ (hdom : ∀ i, (x₁.time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i))),
    (∀ i, ((X (some i)).time : ℝ) = x₁.time) →
    ∀ R₀ : L.flow.SpaceTime → ℝ≥0∞, L.IsTruncSubseqRadius ψ x₁.time R₀ →
    ∀ (Finf : MetricFlow.{0} (L.limit.times ∩ Iic (x₁.time : ℝ)))
      (pinf : Finf.Slice ⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩)
      (e : FlowIsometry (Finf.restrict (pastTimes_Iio_subset_Iic (x₁.time : ℝ)))
        (L.flow.restrict (inter_subset_left :
          L.limit.times ∩ Iio (x₁.time : ℝ) ⊆ L.limit.times))),
      e.mapConjugateHeatFlow ((Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁)
          pinf).restrict Finf (pastTimes_Iio_subset_Iic (x₁.time : ℝ))) =
        L.flow.kernelFlowFrom x₁.time x₁.point inter_subset_left (fun _ hs => hs.2.le) →
      let D : ℕ → RealTimeInterval := fun i => L.truncInterval (ψ i) x₁.time (hdom i)
      let S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (M := L.toSmoothSeq.M (ψ i)) (D i) :=
        fun i => L.truncSolution (ψ i) x₁.time (hdom i)
      let F : ∀ i, MetricFlow.{0} (D i).carrier := fun i =>
        metricFlowOfRicciFlowOn (truncInterval_ordConnected (hdom i))
          (truncSolution_isRicciFlowOn (hdom i)) (truncSolution_isKernel (hdom i))
      let μ : ∀ i, (F i).ConjugateHeatFlow := fun i =>
        (F i).conjugateHeatKernelOfGreatest (truncInterval_isGreatest (hdom i))
          (X (some i)).point.val
      let ν := Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf
      let domains : Option ℕ → Set ℝ :=
        fun o => o.elim (L.limit.times ∩ Iic (x₁.time : ℝ)) (fun i => (D i).carrier)
      let full : ∀ o, MetricFlow.{0} (domains o) := fun o => match o with
        | none => Finf | some i => F i
      ∃ C : Correspondence.{0, 0} full (L.limit.times ∩ Iic (x₁.time : ℝ)),
        (∀ a b : ℝ, Icc a b ⊆ L.limit.times ∩ Iic (x₁.time : ℝ) →
          Tendsto (fun i => (C.restrictTime (inter_subset_left :
            (L.limit.times ∩ Iic (x₁.time : ℝ)) ∩ Icc a b ⊆
              L.limit.times ∩ Iic (x₁.time : ℝ))).fDistanceWithin
            (some i) none (μ i) ν ∅) atTop (𝓝 0)) ∧
        (∀ (z : Finf.SpaceTime) (hz : (z.time : ℝ) < x₁.time),
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, L.toSmoothSeq.M (ψ i)),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop
              (𝓝 (R₀ ⟨⟨z.time, z.time.2.1⟩, e.slice ⟨z.time, z.time.2.1, hz⟩ z.point⟩)))

/-! ## The truncation over the children -/

/-- **`NoncollapsedRFLimitPoleTruncationStatement` over the two children.** The limit child
gives `𝒳'`, `x'`, `e` and `ι`; the correspondence child, applied to them, gives `ℭ`; the radius
limit `R₀ (e z)` is `R₀ (ι z)` since `ι = e` before `T`. -/
theorem noncollapsedRFLimitPoleTruncation_of_children
    (hlim : NoncollapsedRFLimitPoleTruncationLimitStatement)
    (hcorr : NoncollapsedRFLimitPoleTruncationCorrespondenceStatement) :
    NoncollapsedRFLimitPoleTruncationStatement := by
  intro n _ Y₀ τ₀ Tinf L x₁ ψ hψ X hX hXc hdom hXt R₀ hR₀
  obtain ⟨Finf, pinf, e, ι, he, hιe, hH, hν, hιt, hιx, hιP, hιs⟩ := hlim L x₁
  obtain ⟨C, hdist, hrad⟩ := hcorr L x₁ ψ hψ X hX hXc hdom hXt R₀ hR₀ Finf pinf e he
  refine ⟨Finf, pinf, C, ι, hH, hν, hdist, fun z hz t x hc => ?_, hιt, hιx, hιP, hιs⟩
  rw [hιe z hz]
  exact hrad z hz t x hc

end RicciFlow.Bamler.Structure
