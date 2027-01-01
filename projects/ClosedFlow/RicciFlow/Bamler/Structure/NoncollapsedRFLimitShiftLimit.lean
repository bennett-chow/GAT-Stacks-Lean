/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTransfer
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimitPair
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimitPoleKernel
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.FutureCompletionOldContinuity

/-! # The shifted limit pair and correspondence, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `subsec_setup_limit` (l.4471–4480) and
`Thm_more_general_F_limit` (l.666–671); Bamler II, arXiv:2003.07708v2, Definition 6.22 and the
change of basepoint theorem (Theorem 6.18).

`noncollapsedRFLimitShiftLimit_of_children` proves `NoncollapsedRFLimitShiftLimitStatement`
(`NoncollapsedRFLimitShiftTransfer.lean`) over two children.

* `MetricFlowRescaleFutureContinuousStatement`: parabolic rescalings of future continuous metric
  flows are future continuous.
* `NoncollapsedRFLimitShiftCorrespondenceStatement`: for the shifted pair of the past
  `shiftPastPair` of the limit pole `x₁`, and GIVEN the convergence of the pole kernels on the
  past of `T`, there are the correspondence `𝔉'`, the set `J'`, the convergence on compacts and
  the point map `ι` with the transfer property.

Proved here, with no further children:

* the limit pair `Q = shiftPastPair`, fully defined and `H_n`-concentrated
  (`NoncollapsedRFLimitShiftLimitPair.lean`); future continuous from the first child, since the
  support flow of `L.limit` is flow isometric to it (`supportFlowIsometry`; its slices are their
  supports) and restrictions keep future continuity;
* the convergence of the pole kernels `ν_{x_{κ (k + N)}, T} → ν_{x₁}` within `𝔉 ∘ κ (· + N)`
  truncated at the past of `T`, on every compact interval of `(-T_∞, 0)`: the shared lemma
  `tendsto_fDistanceWithin_truncate_poleKernel` (`NoncollapsedRFLimitShiftLimitPoleKernel.lean`,
  Theorem 6.18 (ii)). Its terminal-time hypothesis is met at time exactly `T`: the limit times
  are the interval `(-T_∞, 0)`, which contains `(T₁, T)` for a limit time `T₁ < T`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child: parabolic rescalings keep future continuity.** For a future continuous metric
flow `F`, every parabolic rescaling `F^{c, t₀}` (`c ≠ 0`, time map `t ↦ c² t + t₀`, distances
times `c`) is future continuous.

*Source.* Bamler II, Definition 4.7 (time continuity) and Lemma 3.4 / Remark 3.22 (parabolic
rescaling).

*Why true.* Conjugate heat flows of `F^{c, t₀}` on a time set `J'` are exactly those of `F` on
the parabolic preimage of `J'`, transported slice by slice (the kernels of `F^{c, t₀}` are those
of `F` pushed by the scaled identities). Variances scale by `c²` (finite iff finite) and mean
distances by `c`, and the time map is an order-preserving homeomorphism carrying `J ∩ [t, ∞)`
to `J' ∩ [c² t + t₀, ∞)`; so continuity of the mean distance at `t` transfers. -/
def MetricFlowRescaleFutureContinuousStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{0} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ),
    F.IsFutureContinuous → (F.parabolicRescale c t₀).IsFutureContinuous

/-- **Child: the shifted correspondence and the transfer.** In the setting of
`NoncollapsedRFLimitShiftLimitStatement`, let `Q = shiftPastPair` be the pair of the past of
`x₁ = X₀ none` shifted by `-T`. Assume (as proved by `tendsto_fDistanceWithin_truncate_poleKernel`)
that the pole kernels converge within `𝔉 ∘ κ (· + N)` truncated at the past of `T`, on every
compact interval of `(-T_∞, 0)`. Then there are a correspondence `𝔉'` of the shifted pole rows
with `Q`, a set `J'`, convergence on compacts, and `ι : 𝒳 → Q` transferring every family
converging along `κ (ψ · + N)` to a point before `T`.

*Source.* Bamler III, `subsec_setup_limit` (l.4471–4480), `Thm_more_general_F_limit`
(l.666–671); Bamler II, Definition 6.22.

*Why true.* `𝔉'` has the ambient slices `𝔉_{T + s}`, the times `s` with `T + s` an embedding
time of `𝔉 ∘ κ (· + N)` before `T`, and the embeddings of `𝔉` composed with the identities of
`M_{κ (k + N)}` (the slices of the shifted pole kernels and of the row conjugate flows are both
all of `M`, by positivity of the heat kernels, `row_support_eq_univ`) and with the inclusions of
the support slices of `ν_{x₁}` (which are the slices of `𝒳`, `kernel_support_eq_univ`). It is
`𝔉 ∘ κ (· + N)` truncated at `T`, shifted (`Correspondence.parabolicRescale` at scale `1`) and
transported along these identities (`Correspondence.transportFlowIsometry`). The shift and the
transport keep kernels, embeddings and `W₁` distances, and the shifted kernels are the original
ones (`rescaledKernel` at scale `1`), so the assumed convergence on `[a + T, b + T]` is the
convergence of the pairs on `[a, b]`; `J' = ∅`, and `[a, b] ⊆ (-(T_{κ (k + N)} - |T|), 0)`
eventually since `T_i → T_∞`. `ι` is the shift on `{t < T}` (junk elsewhere). A family converging
to a point before `T` has row times eventually below `T`; there its shifted points are points of
the shifted rows with the same backward kernels, so they converge within `𝔉' ∘ ψ`
(`pointConvergesWithin_transportFlowIsometry_iff`); point convergence only depends on the tail,
so the finitely many other row points are arbitrary. -/
def NoncollapsedRFLimitShiftCorrespondenceStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (κ : ℕ → ℕ), StrictMono κ → ∀ (T : ℝ) (N : ℕ)
    (X₀ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime),
    L.C.PointConvergesWithin (fun o => (X₀ o).time) (fun o => (X₀ o).point) ∅ →
    ∀ hX₀T : ((X₀ none).time : ℝ) = T, (∀ m, N ≤ m → ((X₀ (some m)).time : ℝ) = T) →
    ∀ hT : ∀ k, T ∈ limitTimes (L.toSmoothSeq.T (κ (k + N))),
    (∀ a b : ℝ, Icc a b ⊆ limitTimes Tinf →
      Tendsto (fun k => (((L.C.reindex (Option.map fun k => κ (k + N))).truncate
          (fun o => (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (k + N))).times ∩
            Iio ((X₀ (o.map fun k => κ (k + N))).time : ℝ))
          (fun _ => inter_subset_left)
          (inter_subset_left : limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)) ⊆
            limitTimes Tinf)).restrictTime
          (inter_subset_left : (limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ))) ∩
            Icc a b ⊆ limitTimes Tinf ∩ (L.limit.times ∩ Iio ((X₀ none).time : ℝ)))).fDistanceWithin
          (some k) none
          ((pairFamily L.toSmoothSeq Tinf L.limit (some (κ (k + N)))).flow.kernelFlowFrom
            (X₀ (some (κ (k + N)))).time (X₀ (some (κ (k + N)))).point inter_subset_left
            fun _ hs => hs.2.le)
          (L.limit.flow.kernelFlowFrom (X₀ none).time (X₀ none).point inter_subset_left
            fun _ hs => hs.2.le) ∅) atTop (𝓝 0)) →
    ∃ (C' : Correspondence.{0, 0} (fun o => (pairFamily (L.toSmoothSeq.shiftRows
          (L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val))
          (Tinf - ENNReal.ofReal (-T))
          (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point) o).flow)
          (limitTimes (Tinf - ENNReal.ofReal (-T))))
      (J' : Set ℝ),
      ConvergesWithinOnCompacts (pairFamily (L.toSmoothSeq.shiftRows
          (L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val))
          (Tinf - ENNReal.ofReal (-T))
          (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point)) C' J' ∧
    ∃ ι : L.flow.SpaceTime → (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point).flow.SpaceTime,
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ X : ∀ o : Option ℕ,
          (pairFamily L.toSmoothSeq Tinf L.limit (o.map fun k => κ (ψ k + N))).flow.SpaceTime,
        ((X none).time : ℝ) < T →
        (L.C.reindex (Option.map fun k => κ (ψ k + N))).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) ∅ →
        ∃ X' : ∀ o : Option ℕ, (pairFamily (L.toSmoothSeq.shiftRows
            (L.shiftPoleRow κ N T hT fun k => (X₀ (some (κ (k + N)))).point.val))
            (Tinf - ENNReal.ofReal (-T))
            (L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point) (o.map ψ)).flow.SpaceTime,
          (C'.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X' o).time)
            (fun o => (X' o).point) ∅ ∧
          X' none = ι (X none) ∧
          ∀ᶠ k in atTop, ((X' (some k)).time : ℝ) = ((X (some k)).time : ℝ) - T ∧
            ((X' (some k)).point.val : L.toSmoothSeq.M (κ (ψ k + N))) =
              (X (some k)).point.val

/-! ## The shifted limit over the children -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The slices of the limit are their intrinsic supports**: each limit time has a later one,
and the distinguished conjugate flow has full support. -/
theorem limit_sliceSupport_eq_univ (t : L.limit.times) : L.flow.sliceSupport t = univ := by
  obtain ⟨s, hs, hlt⟩ := limitTimes_exists_gt (L.limit.subset t.2)
  rw [← ConjugateHeatFlow.support_eq_sliceSupport _ L.limit.conjugate t ⟨s, L.fullyDefined hs⟩
    hlt]
  exact L.limit.fullSupport t

/-- **The support flow of the limit is future continuous**: it is flow isometric to the limit. -/
theorem limit_supportFlow_isFutureContinuous : L.flow.supportFlow.IsFutureContinuous := fun t =>
  ((supportFlowIsometry L.flow L.limit_sliceSupport_eq_univ).isFutureContinuousAt_iff t).2
    (L.futureContinuous t)

/-- **The shifted pair is future continuous**, over the rescaling child. -/
theorem shiftPastPair_isFutureContinuous (hfc : MetricFlowRescaleFutureContinuousStatement)
    (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T) (x₁ : L.flow.Slice t₀) :
    (L.shiftPastPair T t₀ ht₀ x₁).flow.IsFutureContinuous := by
  have h0 : (L.limit.pointedPast t₀ x₁).flow.IsFutureContinuous := fun t =>
    IsFutureContinuousAt.restrict _ inter_subset_left t
      (L.limit_supportFlow_isFutureContinuous ⟨t, t.2.1⟩)
  have h1 := hfc _ 1 (-T) h0
  exact fun t => IsFutureContinuousAt.restrict _ inter_subset_right t (h1 ⟨t, t.2.2⟩)

end NoncollapsedRFLimit

/-- **`NoncollapsedRFLimitShiftLimitStatement` over the two children.** The limit pair is
`shiftPastPair`; the pole kernels converge on the past of `T` by the shared lemma
`tendsto_fDistanceWithin_truncate_poleKernel` along `κ (· + N)`, with `T₁ < T` a limit time; the
correspondence and the transfer are the second child. -/
theorem noncollapsedRFLimitShiftLimit_of_children
    (hfc : MetricFlowRescaleFutureContinuousStatement)
    (hcorr : NoncollapsedRFLimitShiftCorrespondenceStatement) :
    NoncollapsedRFLimitShiftLimitStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ T N X₀ hconv hX₀T hNt hT
  have hg : StrictMono (fun k => κ (k + N)) := fun _ _ h => hκ (Nat.add_lt_add_right h N)
  have hTL : T ∈ limitTimes Tinf := hX₀T ▸ L.limit.subset (X₀ none).time.2
  obtain ⟨T₁, hT₁, hT₁T⟩ := limitTimes_leftOpen Tinf T hTL
  have hkern := fun (a b : ℝ) (hab : Icc a b ⊆ limitTimes Tinf) =>
    tendsto_fDistanceWithin_truncate_poleKernel (L.converges.comp_strictMono hg)
      (L.pairs_index_ordConnected none) L.hConcentrated
      (fun o => (X₀ (o.map fun k => κ (k + N))).time)
      (fun o => (X₀ (o.map fun k => κ (k + N))).point) (hconv.comp_strictMono hg)
      (T₁ := T₁) (lt_of_lt_of_eq hT₁T hX₀T.symm)
      (fun s hs => L.fullyDefined ((limitTimes_ordConnected Tinf).out hT₁ hTL
        ⟨hs.1.le, (lt_of_lt_of_eq hs.2 hX₀T).le⟩)) hab
  obtain ⟨C', J', hC', ι, hι⟩ := hcorr L κ hκ T N X₀ hconv hX₀T hNt hT hkern
  exact ⟨L.shiftPastPair T (X₀ none).time hX₀T (X₀ none).point,
    L.shiftPastPair_isFullyDefinedOn T _ hX₀T _, L.shiftPastPair_isFutureContinuous hfc T _ hX₀T _,
    L.shiftPastPair_isHConcentrated T _ hX₀T _, C', J', hC', ι, hι⟩

end RicciFlow.Bamler.Structure
