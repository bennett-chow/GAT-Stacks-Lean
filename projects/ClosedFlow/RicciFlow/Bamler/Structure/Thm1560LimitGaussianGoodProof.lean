/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowApproximationProof
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof

/-! # The limit Gaussian upper bound from good times, extended by continuity of `K`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`(a)
(l.4650–4667). The row approximation `Thm1560RowApproximationStatement` asks for the `d_{W₁}`
lower semicontinuity `d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ liminf d_{W₁}(ν_{aₖ;𝔱bₖ}, δ_{bₖ})` at **every**
regular `x`; its child `Thm1560KernelTransportLiminfStatement` amounts to past continuity of the
kernels at regular pairs, which fails in general (Bamler II, `Ex_neckpinch_continuity`). The
source uses the bound only at time-wise times (l.4657–4658) and reaches every `x` through the
continuity of `K` along points `x'_j → x` at good times `s'_j ↘ 𝔱x` (l.4659–4666).

## Siblings (add-only)

* `Thm1560RowApproximationGoodStatement`: as `Thm1560RowApproximationStatement`, but with a null
  time set `N` and a subsequence `ψ` (both chosen with the row points, before `x`), and the
  `d_{W₁}` clause, along `ψ`, only for `𝔱x ∉ N`. It follows from the original
  (`thm1560RowApproximationGood_of_rowApproximation`, `N = ∅`, `ψ = id`).
* `Thm1560RowApproximationPStarGoodStatement`: the same for the uniform `P*` version.
* `Thm1560ChartKernelConcentrationStatement` (**child**, Bamler II, Lemma 9.19(a)): along a
  chart worldline, `d_{W₁}(δ_{φ_t(m)}, ν_{φ_{sⱼ}(m); t}) → 0` as `sⱼ ↘ t`.
* `Thm1560KernelTransportGoodStatement` (**child**): the `d_{W₁}` lower semicontinuity of
  `Thm1560KernelTransportLiminfStatement`, only off a null set of times and along a
  subsequence.

## Proofs

* `gaussianUpper_extend_of_good` (generic, in one metric flow over `(-∞, 0]`): a Gaussian bound
  `K(z; x) ≤ C₁ τ^{-n/2} e^{-d²/(10 τ)}` for `𝔱x ∉ N` extends to every regular `x` with
  `𝔱x < 𝔱z`. The chart of `x` gives `x'_j = φ_{sⱼ}(m)` with `sⱼ ∉ N`, `sⱼ ↘ 𝔱x`;
  `K(z; x'_j) → K(z; x)` (`thm1560_continuousAt_kernel_regular`), and
  `d_{W₁}(ν_{z;𝔱x}, δ_x) ≤ d_{W₁}(ν_{z;sⱼ}, δ_{x'_j}) + d_{W₁}(δ_x, ν_{x'_j;𝔱x})`
  (monotonicity under the kernels, `wassersteinOnePrimal_kernel_mono_of_terminal_times`, and the
  triangle inequality), as in l.4662–4665. `limitKernelGaussianUpper` passes to the limit.
* `thm1560LimitGaussianUpper_of_good`, `thm1560LimitGaussianUpperPStar_of_good`: the frozen
  `Thm1560LimitGaussianUpperStatement` and `Thm1560LimitGaussianUpperPStarStatement`.
* `thm1560RowApproximationGood_of_children`, `thm1560RowApproximationPStarGood_of_children`:
  the good siblings from the kernel and Nash children of `Thm1560RowApproximationProof.lean` and
  the good transport child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The generic extension -/

/-- A null set of reals misses a point of every nondegenerate open interval. -/
theorem exists_mem_Ioo_notMem_of_volume_eq_zero {N : Set ℝ} (hN : volume N = 0) {a b : ℝ}
    (hab : a < b) : ∃ s ∈ Ioo a b, s ∉ N := by
  have hne : volume (Ioo a b \ N) ≠ 0 := by
    rw [measure_sdiff_null hN, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨s, hs, hsN⟩ := nonempty_of_measure_ne_zero hne
  exact ⟨s, hs, hsN⟩

/-- **Extension of a good-time Gaussian bound to all regular points** (proof of
`Lem_limit_HK_bound`(a), l.4659–4666). In a metric flow over `(-∞, 0]`, if the Gaussian bound
with constant `C₁ ≥ 0` holds at every regular `x` with `t₁ ≤ 𝔱x < 𝔱z` and `𝔱x ∉ N`, `N` null,
and kernels concentrate along chart worldlines (`hconc`), then it holds at every regular `x`
with `t₁ ≤ 𝔱x < 𝔱z`. -/
theorem gaussianUpper_extend_of_good {I : Set ℝ} {F : MetricFlow.{u} I} (hI0 : I = Iic 0)
    (hconc : ∀ (c : F.RegularChart) (m : c.Carrier) (t : c.times) (s : ℕ → c.times)
      (hts : ∀ j, (t : ℝ) ≤ s j), Tendsto (fun j => (s j : ℝ)) atTop (𝓝 (t : ℝ)) →
      Tendsto (fun j => wassersteinOnePrimal (Measure.dirac (c.slice t m)).toProbabilityMeasure
        (F.kernelProbability ⟨t, c.times_subset t.2⟩ ⟨s j, c.times_subset (s j).2⟩ (hts j)
          (c.slice (s j) m))) atTop (𝓝 0))
    {n C₁ t₁ : ℝ} (hC₁ : 0 ≤ C₁) {N : Set ℝ} (hN : volume N = 0) (z : F.regularPart)
    (hgood : ∀ (x : F.regularPart) (hxz : (x : F.SpaceTime).time ≤ (z : F.SpaceTime).time),
      t₁ ≤ ((x : F.SpaceTime).time : ℝ) →
      ((x : F.SpaceTime).time : ℝ) < ((z : F.SpaceTime).time : ℝ) →
      ((x : F.SpaceTime).time : ℝ) ∉ N → ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal d ≤ wassersteinOnePrimal
          (F.kernelProbability _ _ hxz (z : F.SpaceTime).point)
          (Measure.dirac (x : F.SpaceTime).point).toProbabilityMeasure →
      F.regularPartHeatKernel z x ≤
        C₁ * (((z : F.SpaceTime).time : ℝ) - ((x : F.SpaceTime).time : ℝ)) ^ (-n / 2) *
          Real.exp (-(d ^ 2 / (10 * (((z : F.SpaceTime).time : ℝ) -
            ((x : F.SpaceTime).time : ℝ))))))
    (x : F.regularPart) (hxz : (x : F.SpaceTime).time ≤ (z : F.SpaceTime).time)
    (hx1 : t₁ ≤ ((x : F.SpaceTime).time : ℝ))
    (hx2 : ((x : F.SpaceTime).time : ℝ) < ((z : F.SpaceTime).time : ℝ)) {d : ℝ} (hd : 0 ≤ d)
    (hdL : ENNReal.ofReal d ≤ wassersteinOnePrimal
      (F.kernelProbability _ _ hxz (z : F.SpaceTime).point)
      (Measure.dirac (x : F.SpaceTime).point).toProbabilityMeasure) :
    F.regularPartHeatKernel z x ≤
      C₁ * (((z : F.SpaceTime).time : ℝ) - ((x : F.SpaceTime).time : ℝ)) ^ (-n / 2) *
        Real.exp (-(d ^ 2 / (10 * (((z : F.SpaceTime).time : ℝ) -
          ((x : F.SpaceTime).time : ℝ))))) := by
  subst hI0
  have hKc := thm1560_continuousAt_kernel_regular ordConnected_Iic
    (thm1560_exists_lt_of_Iic rfl) (z : F.SpaceTime) x hx2
  obtain ⟨xs, c, hct, ⟨m, t⟩, rfl⟩ := x
  set tz : ℝ := ((z : F.SpaceTime).time : ℝ) with htz
  have ht0 : (t : ℝ) < 0 := hx2.trans_le (z : F.SpaceTime).time.2
  change c.times ∈ 𝓝[Iic 0] (t : ℝ) at hct
  have hnhds : c.times ∈ 𝓝 (t : ℝ) := by
    rwa [nhdsWithin_eq_nhds.2 (Iic_mem_nhds ht0)] at hct
  obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
  have hex : ∀ j : ℕ, ∃ s ∈ Ioo (t : ℝ) (min (min r tz) ((t : ℝ) + 1 / ((j : ℝ) + 1))),
      s ∉ N := fun j =>
    exists_mem_Ioo_notMem_of_volume_eq_zero hN
      (lt_min (lt_min htr hx2) (lt_add_of_pos_right _ (by positivity)))
  choose s hs hsN using hex
  have hsI : ∀ j, s j ∈ Ioo l r := fun j =>
    ⟨hlt.trans (hs j).1, (hs j).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hsz : ∀ j, s j < tz := fun j =>
    (hs j).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hst : Tendsto s atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun j => (hs j).1.le) (fun j => (hs j).2.le.trans (min_le_right _ _))
    simpa using (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  let σ : ℕ → c.times := fun j => ⟨s j, hsub (hsI j)⟩
  have hreg : ∀ j, c.times ∈ 𝓝[Iic 0] ((σ j : c.times) : ℝ) := fun j =>
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds (hsI j)) hsub)
  let x' : ℕ → F.regularPart := fun j =>
    ⟨c.toSpaceTime (m, σ j), c.isRegularPoint (m, σ j) (hreg j)⟩
  have hσ : Tendsto σ atTop (𝓝 t) := tendsto_subtype_rng.2 hst
  have hconv : Tendsto (fun j => c.toSpaceTime (m, σ j)) atTop (𝓝 (c.toSpaceTime (m, t))) :=
    (c.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hσ)
  have hKt : Tendsto (fun j => F.regularPartHeatKernel z (x' j)) atTop
      (𝓝 (F.regularPartHeatKernel z (c.toSpaceTime (m, t)))) :=
    hKc.tendsto.comp hconv
  have hxz' : ∀ j, ((x' j : F.SpaceTime).time) ≤ (z : F.SpaceTime).time := fun j =>
    Subtype.coe_le_coe.1 (hsz j).le
  -- the transport bound at `x'_j`, with error `e j → 0`
  set W : ℕ → ℝ≥0∞ := fun j => wassersteinOnePrimal
    (F.kernelProbability _ _ (hxz' j) (z : F.SpaceTime).point)
    (Measure.dirac (x' j : F.SpaceTime).point).toProbabilityMeasure with hWdef
  have he := hconc c m t σ (fun j => (hs j).1.le) hst
  have hkey : ∀ j, wassersteinOnePrimal
      (F.kernelProbability _ _ hxz (z : F.SpaceTime).point)
      (Measure.dirac (c.slice t m)).toProbabilityMeasure ≤ W j +
        wassersteinOnePrimal (Measure.dirac (c.slice t m)).toProbabilityMeasure
          (F.kernelProbability _ _ (Subtype.coe_le_coe.1 (hs j).1.le)
            (x' j : F.SpaceTime).point) := by
    intro j
    have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times F
      (c.toSpaceTime (m, t)).time (x' j : F.SpaceTime).time (z : F.SpaceTime).time
      (x' j : F.SpaceTime).time (Subtype.coe_le_coe.1 (hs j).1.le) (hxz' j) le_rfl
      (z : F.SpaceTime).point (x' j : F.SpaceTime).point
    rw [kernelProbability_self] at hmono
    refine (wassersteinOnePrimal_triangle _ (F.kernelProbability _ _
      (Subtype.coe_le_coe.1 (hs j).1.le) (x' j : F.SpaceTime).point) _).trans ?_
    exact add_le_add hmono (le_of_eq (wassersteinOnePrimal_comm _ _))
  have hWl : wassersteinOnePrimal
      (F.kernelProbability _ _ hxz (z : F.SpaceTime).point)
      (Measure.dirac (c.slice t m)).toProbabilityMeasure ≤ liminf W atTop := by
    have h1 := le_liminf_of_le (f := atTop) (by isBoundedDefault) (Eventually.of_forall hkey)
    exact h1.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he W)
  have hmain := limitKernelGaussianUpper (w := 10) (n := n) (C := C₁) (Y := 0)
    (k' := fun j => F.regularPartHeatKernel z (x' j)) (τ' := fun j => tz - s j)
    (N := fun _ => 0) (L' := W) (by norm_num) (sub_pos.2 hx2) hC₁ hKt
    (tendsto_const_nhds.sub hst) hWl
    (fun Y' hY' => Eventually.of_forall fun _ => by linarith) ?_ hd hdL
  · rwa [Real.exp_zero, mul_one] at hmain
  · refine Eventually.of_forall fun j d' hd' hdj => ?_
    simp only [neg_zero, Real.exp_zero, mul_one]
    exact hgood (x' j) (hxz' j) (hx1.trans (hs j).1.le) (hsz j) (hsN j) d' hd' hdj

/-! ## The good-time siblings and the children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Sibling of `Thm1560RowApproximationStatement`: the `d_{W₁}` clause at good times only.**
For a limit-row slab limit, `z ∈ ℛ` and `t₁` there are a null set `N` of times, a subsequence
`ψ`, `Y'` and row points `aₖ` with `𝔱(aₖ) → 𝔱(z)` and the Nash floor of
`Thm1560RowApproximationStatement`; and for every `x ∈ ℛ` with `t₁ ≤ 𝔱(x) < 𝔱(z)` there are
row points `bₖ` (`𝔱(bₖ) ≤ 𝔱(aₖ)`) with `𝔱(bₖ) → 𝔱(x)` and `Kₖ(aₖ; bₖ) → K(z; x)`, and, **if
`𝔱(x) ∉ N`**, `d_{W₁}(ν_{z;𝔱(x)}, δ_x) ≤ liminf_k d_{W₁}(ν_{a_{ψ k};𝔱(b_{ψ k})}, δ_{b_{ψ k}})`.

*Why true.* Source: proof of `Lem_limit_HK_bound`, l.4652–4658: pass to a subsequence along
which the convergence is time-wise at almost every time (Bamler II,
`Thm_tdmu_convergence_reverse`(a), `synthflow31-arxiv-2.tex` l.3737); Assertion (a) is first
obtained "under the additional assumption that the convergence is time-wise at `s`". It follows
from `Thm1560RowApproximationStatement` with `N = ∅`, `ψ = id`
(`thm1560RowApproximationGood_of_rowApproximation`), and from the kernel, Nash and good
transport children (`thm1560RowApproximationGood_of_children`). -/
def Thm1560RowApproximationGoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (t₁ : ℝ), ∃ (N : Set ℝ) (ψ : ℕ → ℕ) (Y' : ℝ)
        (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
        volume N = 0 ∧ StrictMono ψ ∧
        Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) ∧
        (∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (((z : R.flow.SpaceTime).time : ℝ) - t₁ + 1),
          -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ) ∧
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time),
            Tendsto (fun k => ((b k).time : ℝ)) atTop
              (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x)) ∧
            (((x : R.flow.SpaceTime).time : ℝ) ∉ N →
              wassersteinOnePrimal
                  (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
                  (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
                liminf (fun k => wassersteinOnePrimal
                  ((Z (φ (ψ k))).slabPair.flow.kernelProbability _ _ (hab (ψ k))
                    (a (ψ k)).point)
                  (Measure.dirac (b (ψ k)).point).toProbabilityMeasure) atTop)

variable (E) in
/-- **Sibling of `Thm1560RowApproximationPStarStatement`: the `d_{W₁}` clause at good times
only.** As `Thm1560RowApproximationPStarStatement` (one `Y'` for all `z ∈ ℛ ∩ P*(x₀; A, -Tm)`),
with, for each `z`, a null set `N` and a subsequence `ψ`, and the `d_{W₁}` clause along `ψ`
only for `𝔱(x) ∉ N`.

*Why true.* As `Thm1560RowApproximationGoodStatement`, with the uniform Nash floor of
`Thm1560RowApproximationPStarStatement` (`Lem_limit_HK_bound`, l.4653–4655). -/
def Thm1560RowApproximationPStarGoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ Y' : ℝ,
        ∀ z : R.flow.regularPart,
          (z : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        ∃ (N : Set ℝ) (ψ : ℕ → ℕ) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
        volume N = 0 ∧ StrictMono ψ ∧
        Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) ∧
        (∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) ((Tm : ℝ) + 1),
          -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ) ∧
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time),
            Tendsto (fun k => ((b k).time : ℝ)) atTop
              (𝓝 ((x : R.flow.SpaceTime).time : ℝ)) ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x)) ∧
            (((x : R.flow.SpaceTime).time : ℝ) ∉ N →
              wassersteinOnePrimal
                  (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
                  (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
                liminf (fun k => wassersteinOnePrimal
                  ((Z (φ (ψ k))).slabPair.flow.kernelProbability _ _ (hab (ψ k))
                    (a (ψ k)).point)
                  (Measure.dirac (b (ψ k)).point).toProbabilityMeasure) atTop)

variable (E) in
/-- **Child (Bamler II, Lemma 9.19(a)): kernels concentrate along chart worldlines.** For a
limit-row slab limit `R`, a regular chart `φ` of `R`, `m` in its carrier, a chart time `t` and
chart times `sⱼ ≥ t` with `sⱼ → t`: `d_{W₁}(δ_{φ_t(m)}, ν_{φ_{sⱼ}(m); t}) → 0`.

*Why true.* Bamler II (`synthflow31-arxiv-2.tex`), `Lem_HK_regular_weak`(a) (l.5193–5246),
proved here as `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`
(`RegularPartKernelSpeed.lean`): `d_{W₁}(δ_{φ_{t}(m)}, ν_{φ_{s}(m); t}) ≤ C(H, A, n) √(s - t)`
when `s - t ≤ A r²`, the `g_s`-ball `B(m, r)` has compact closure and `|Rm| ≤ r⁻²` on the
chart parabolic neighbourhood. For `r` small, a compact chart neighbourhood of `(m, t)` gives the
last two uniformly for `s` near `t` (the chart metric is smooth); `R` is `H_n`-concentrated
(`IsLimitRowSlabLimit`, `CompactnessBounds`) and almost always intrinsic (future continuous and
`H_n`-concentrated: Bamler II l.4718), over the left-open `(-∞, 0]`. Then the bound is
`C √(sⱼ - t) → 0`. This is the step `lim_j d_{W₁}(ν_{x'_∞;s}, ν_{y'_j;s}) =
d_{W₁}(ν_{x'_∞;s}, δ_{y_∞})` of Bamler III l.4664. -/
def Thm1560ChartKernelConcentrationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (c : R.flow.RegularChart) (m : c.Carrier) (t : c.times) (s : ℕ → c.times)
        (hts : ∀ j, (t : ℝ) ≤ s j), Tendsto (fun j => (s j : ℝ)) atTop (𝓝 (t : ℝ)) →
        Tendsto (fun j => wassersteinOnePrimal
          (Measure.dirac (c.slice t m)).toProbabilityMeasure
          (R.flow.kernelProbability ⟨t, c.times_subset t.2⟩ ⟨s j, c.times_subset (s j).2⟩
            (hts j) (c.slice (s j) m))) atTop (𝓝 0)

variable (E) in
/-- **Child (good-time transport): `Thm1560KernelTransportLiminfStatement` off a null set of
times, along a subsequence.** For a limit-row slab limit, `z ∈ ℛ` and row points `aₖ → z` within
the correspondence, there are a null set `N` and a subsequence `ψ` such that for every `x ∈ ℛ`
with `𝔱(x) < 𝔱(z)`, `𝔱(x) ∉ N`, and row points `bₖ → x` within the correspondence with
`𝔱(bₖ) ≤ 𝔱(aₖ)`: `d_{W₁}(ν_{z;𝔱(x)}, δ_x) ≤ liminf_k d_{W₁}(ν_{a_{ψ k};𝔱(b_{ψ k})}, δ_{b_{ψ k}})`.

*Why true.* Take `ψ = id` and `N` the countable, hence null, set of times at which `R.flow` is
not continuous (Bamler II, `Cor_met_flow_cont_ae`, `synthflow31-arxiv-2.tex` l.2302;
`R` is `H_n`-concentrated). Lower bound for `s < t := 𝔱(x)`: for `k` large `s ≤ 𝔱(bₖ)`, so by
monotonicity under the kernels `d_{W₁}(ν_{aₖ;s}, ν_{bₖ;s}) ≤ d_{W₁}(ν_{aₖ;𝔱bₖ}, δ_{bₖ})`; along
a subsequence realizing the `liminf` and time-wise at almost every time
(`Thm_tdmu_convergence_reverse`(a), l.3737), at such a time `s` the embedded `ν_{aₖ;s}`,
`ν_{bₖ;s}` converge to `ν_{z;s}`, `ν_{x;s}` (`Thm_ConvImpliesStrict`), so
`d_{W₁}(ν_{z;s}, ν_{x;s}) ≤ liminf`; these `s` are dense below `t`, and
`s ↦ d_{W₁}(ν_{z;s}, ν_{x;s})` is nondecreasing. At a continuity time `t` the flows `ν_z`,
`ν_x` (both in `𝒞_t`) satisfy `(𝒳_s, ν_{·;s}) → (𝒳_t, ν_{·;t})` jointly in the coupled sense
of `Thm_future_cont_equiv`(e) (l.2247), so `d_{W₁}(ν_{z;s}, ν_{x;s}) → d_{W₁}(ν_{z;t}, δ_x)`
as `s ↗ t`. At a discontinuity time this last step fails (`Ex_neckpinch_continuity`, l.2309),
which is why `Thm1560KernelTransportLiminfStatement` is not used. -/
def Thm1560KernelTransportGoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z : R.flow.regularPart) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
        LimitRowPointConverges C (z : R.flow.SpaceTime) a →
        ∃ (N : Set ℝ) (ψ : ℕ → ℕ), volume N = 0 ∧ StrictMono ψ ∧
        ∀ (x : R.flow.regularPart)
          (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time),
          ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ) →
          ((x : R.flow.SpaceTime).time : ℝ) ∉ N →
        ∀ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time),
          LimitRowPointConverges C (x : R.flow.SpaceTime) b →
          wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
            liminf (fun k => wassersteinOnePrimal
              ((Z (φ (ψ k))).slabPair.flow.kernelProbability _ _ (hab (ψ k))
                    (a (ψ k)).point)
              (Measure.dirac (b (ψ k)).point).toProbabilityMeasure) atTop

/-! ## The frozen targets from the good siblings -/

/-- **`Thm1560LimitGaussianUpperStatement` over the slab Gaussian, the good-time row
approximation and the chart concentration children**, with `C₁ = C e^{Y'}`. At good times the
bound is `limitGaussianUpper_of_rowData` along `φ ∘ ψ`; `gaussianUpper_extend_of_good` extends
it to all regular `x`. -/
theorem thm1560LimitGaussianUpper_of_good (hrow : LimitRowSlabGaussianStatement.{u} E)
    (happrox : Thm1560RowApproximationGoodStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁
  obtain ⟨C₀, hC₀, hrowb⟩ := hrow
  obtain ⟨N, ψ, Y', a, hN, hψ, ha, hNash, hx⟩ := happrox Y Z hlim φ R C hZ z t₁
  refine ⟨C₀ * Real.exp Y', fun x hxz hx1 hx2 d hd hdL => ?_⟩
  refine gaussianUpper_extend_of_good hZ.2.1 (hconc Y Z hlim φ R C hZ)
    (mul_nonneg hC₀ (Real.exp_pos _).le) hN z ?_ x hxz hx1 hx2 hd hdL
  intro x hxz hx1 hx2 hxN d hd hdL
  obtain ⟨b, hab, hb, hK, hW⟩ := hx x hxz hx1 hx2
  exact limitGaussianUpper_of_rowData (φ := φ ∘ ψ) hC₀ hrowb hlim (hZ.1.comp hψ)
    (fun k => a (ψ k)) (fun k => b (ψ k)) (fun k => hab (ψ k))
    (ha.comp hψ.tendsto_atTop) (hb.comp hψ.tendsto_atTop) (hK.comp hψ.tendsto_atTop)
    (hW hxN) (hψ.tendsto_atTop.eventually hNash) (sub_pos.2 hx2) (by linarith) hd hdL

/-- **`Thm1560LimitGaussianUpperPStarStatement` over the slab Gaussian, the good-time uniform
row approximation and the chart concentration children**, with `C₁ = C e^{Y'}`. -/
theorem thm1560LimitGaussianUpperPStar_of_good (hrow : LimitRowSlabGaussianStatement.{u} E)
    (happrox : Thm1560RowApproximationPStarGoodStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨C₀, hC₀, hrowb⟩ := hrow
  obtain ⟨Y', hz⟩ := happrox Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  refine ⟨C₀ * Real.exp Y', fun z hzP x hxz hx1 hx2 d hd hdL => ?_⟩
  obtain ⟨N, ψ, a, hN, hψ, ha, hNash, hx⟩ := hz z hzP
  have hzt0 : ((z : R.flow.SpaceTime).time : ℝ) ≤ 0 :=
    (Set.ext_iff.1 hZ.2.1 _).1 ((z : R.flow.SpaceTime).time).2
  refine gaussianUpper_extend_of_good hZ.2.1 (hconc Y Z hlim φ R C hZ)
    (mul_nonneg hC₀ (Real.exp_pos _).le) hN z ?_ x hxz hx1 hx2 hd hdL
  intro x hxz hx1 hx2 hxN d hd hdL
  obtain ⟨b, hab, hb, hK, hW⟩ := hx x hxz hx1 hx2
  exact limitGaussianUpper_of_rowData (φ := φ ∘ ψ) hC₀ hrowb hlim (hZ.1.comp hψ)
    (fun k => a (ψ k)) (fun k => b (ψ k)) (fun k => hab (ψ k))
    (ha.comp hψ.tendsto_atTop) (hb.comp hψ.tendsto_atTop) (hK.comp hψ.tendsto_atTop)
    (hW hxN) (hψ.tendsto_atTop.eventually hNash) (sub_pos.2 hx2) (by linarith) hd hdL

/-! ## The good siblings -/

/-- **The good sibling is weaker than `Thm1560RowApproximationStatement`** (`N = ∅`,
`ψ = id`). -/
theorem thm1560RowApproximationGood_of_rowApproximation
    (h : Thm1560RowApproximationStatement.{u} E) :
    Thm1560RowApproximationGoodStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁
  obtain ⟨Y', a, ha, hNash, hx⟩ := h Y Z hlim φ R C hZ z t₁
  refine ⟨∅, id, Y', a, measure_empty, strictMono_id, ha, hNash, fun x hxz hx1 hx2 => ?_⟩
  obtain ⟨b, hab, hb, hK, hW⟩ := hx x hxz hx1 hx2
  exact ⟨b, hab, hb, hK, fun _ => hW⟩

/-- **`Thm1560RowApproximationGoodStatement` over the kernel, Nash-floor and good transport
children.** The row points `aₖ` are those of the kernel child; `N`, `ψ`, the floor and the
transport bound are read at them. -/
theorem thm1560RowApproximationGood_of_children
    (hK : Thm1560RegularKernelApproxStatement.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorStatement.{u} E) :
    Thm1560RowApproximationGoodStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z t₁
  obtain ⟨a, ha, hx⟩ := hK Y Z hlim φ R C hZ z
  obtain ⟨Y', hY'⟩ := hN Y Z hlim φ R C hZ z a ha t₁
  obtain ⟨N, ψ, hN0, hψ, hW'⟩ := hW Y Z hlim φ R C hZ z a ha
  refine ⟨N, ψ, Y', a, hN0, hψ, ha.tendsto_time, hY', fun x hxz _ hxlt => ?_⟩
  obtain ⟨b, hab, hb, hKb⟩ := hx x hxlt
  exact ⟨b, hab, hb.tendsto_time, hKb, fun hxN => hW' x hxz hxlt hxN b hab hb⟩

/-- **`Thm1560RowApproximationPStarGoodStatement` over the kernel, uniform Nash-floor and good
transport children.** -/
theorem thm1560RowApproximationPStarGood_of_children
    (hK : Thm1560RegularKernelApproxStatement.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorPStarStatement.{u} E) :
    Thm1560RowApproximationPStarGoodStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨Y', hY'⟩ := hN Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  refine ⟨Y', fun z hzP => ?_⟩
  obtain ⟨a, ha, hx⟩ := hK Y Z hlim φ R C hZ z
  obtain ⟨N, ψ, hN0, hψ, hW'⟩ := hW Y Z hlim φ R C hZ z a ha
  refine ⟨N, ψ, a, hN0, hψ, ha.tendsto_time, hY' z hzP a ha, fun x hxz _ hxlt => ?_⟩
  obtain ⟨b, hab, hb, hKb⟩ := hx x hxlt
  exact ⟨b, hab, hb.tendsto_time, hKb, fun hxN => hW' x hxz hxlt hxN b hab hb⟩

/-! ## The full composition -/

/-- **`Thm1560LimitGaussianUpperStatement` over the five good-route children**: the slab
Gaussian, the kernel approximation, the good-time transport, the Nash floor and the chart
concentration. -/
theorem thm1560LimitGaussianUpper_of_goodChildren (hrow : LimitRowSlabGaussianStatement.{u} E)
    (hK : Thm1560RegularKernelApproxStatement.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E :=
  thm1560LimitGaussianUpper_of_good hrow (thm1560RowApproximationGood_of_children hK hW hN) hconc

/-- **`Thm1560LimitGaussianUpperPStarStatement` over the five good-route children** (with the
uniform Nash floor). -/
theorem thm1560LimitGaussianUpperPStar_of_goodChildren
    (hrow : LimitRowSlabGaussianStatement.{u} E)
    (hK : Thm1560RegularKernelApproxStatement.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorPStarStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E :=
  thm1560LimitGaussianUpperPStar_of_good hrow
    (thm1560RowApproximationPStarGood_of_children hK hW hN) hconc

/-- **`Thm1560LimitGaussianUpperStatement` with the kernel child discharged**
(`thm1560RegularKernelApprox_of_regularStar`): over `ℛ ⊆ ℛ*`, the slab Gaussian, the good-time
transport, the Nash floor and the chart concentration. -/
theorem thm1560LimitGaussianUpper_of_goodStar (hrow : LimitRowSlabGaussianStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperStatement.{u} E :=
  thm1560LimitGaussianUpper_of_goodChildren hrow
    (thm1560RegularKernelApprox_of_regularStar hstar) hW hN hconc

/-- **`Thm1560LimitGaussianUpperPStarStatement` with the kernel child discharged**
(`thm1560RegularKernelApprox_of_regularStar`). -/
theorem thm1560LimitGaussianUpperPStar_of_goodStar
    (hrow : LimitRowSlabGaussianStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hW : Thm1560KernelTransportGoodStatement.{u} E)
    (hN : Thm1560RowNashFloorPStarStatement.{u} E)
    (hconc : Thm1560ChartKernelConcentrationStatement.{u} E) :
    Thm1560LimitGaussianUpperPStarStatement.{u} E :=
  thm1560LimitGaussianUpperPStar_of_goodChildren hrow
    (thm1560RegularKernelApprox_of_regularStar hstar) hW hN hconc

end RicciFlow.Bamler.Structure
