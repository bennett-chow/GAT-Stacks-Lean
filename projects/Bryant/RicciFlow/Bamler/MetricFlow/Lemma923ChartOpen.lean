/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartIsometry
import RicciFlow.Bamler.MetricFlow.NaturalConvergence

/-!
# Claim 9.23.7: `φ_∞` is an open embedding into the natural topology

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.7 (`Cl_chi_infty_homeo`, arXiv v2 `synthflow31-arxiv-2.tex`,
l.5876–5912):

* (a) the family `(φ_{∞,t})_{t ∈ I'}`, viewed as a map `φ_∞ : M' × I' → X^∞`, is a homeomorphism
  onto its image, and `φ_∞(M' × I')` is open;
* (b) for all `t ∈ I'` the map `φ_{∞,t} : (M', d_{g'_t}) → (X^∞_t, d^∞_t)` is a local isometry.

The data are a realization `D` (`Lemma923Map.Realization`), its limit maps `Φ : LimitMap D` on the
countable dense set `Q` of good times (Claim 9.23.3) and their extension `X : KernelExtension Φ Cs`
to every time of the window (Claim 9.23.5(a)). This is checkpoint CP-B of the plan for Claims
9.23.6–9.23.7 and `φ_∞` as a regular chart.

## Corrected statement

* The domain is that of `LimitMap`: `I'` is the window `(lo, hi)` of `D`, `M'` is `D.space`,
  `g'_t` is `D.limitMetric t`; `φ_∞(p, w) = (w, φ_{∞,w}(p))` is `KernelExtension.toSpaceTime`.
* The topology of `X^∞` is the natural topology (journal Definition 3.32, `naturalTopology`);
  `M' × I'` carries the product topology. (a) is `KernelExtension.isOpenEmbedding_toSpaceTime`;
  it is also stated in the shape of the field `RegularChart.isOpenEmbedding`
  (`KernelExtension.isOpenEmbedding_ulift_spaceOpens`, carrier `ULift M'`).
* (b) is read as: `φ_{∞,t}` is an open embedding into the slice `X^∞_t`
  (`KernelExtension.isOpenEmbedding_map`), and every point of `M'` has a neighbourhood on which
  `φ_{∞,t}` preserves distances (`KernelExtension.exists_mem_nhds_edist_eq`, Claim 9.23.6).

## Proofs, and where they differ from the paper

* **Openness.** The paper takes, for `y₂ ∈ P^*(φ_∞(y', t); r')`, an `H`-centre `y^*_1` of `y₂` at
  `t - r'^2` and asserts that `y^*_1 = φ_∞(y'_1, t - r'^2)` "for small `r'`". This needs
  `φ_{∞, t - r'^2}(M')` to contain a `d^∞`-ball about `φ_∞(y', t - r'^2)` (openness of the
  slice image), with a radius uniform as the time approaches `t`; the printed proofs never show
  this (TeX l.5894), and slice openness is an output of Claim 9.23.7 itself. This gap in the
  printed proof is repaired here, and slice openness is not used: with
  `s = t - 4 r'^2`, the point `φ_∞(y', s)` **itself** is an `H'`-centre of `y₂`,
  `H' = (2 |C^*| + 1 + 2 √H)^2`: by Claim 9.23.5(a) and the monotonicity of kernels,
  `d_{W₁}(δ_{φ_∞(y', s)}, ν_{y₂; s}) ≤ (2 |C^*| + 1) r' ≤ (2 |C^*| + 1) √(t(y₂) - s)`, and the
  transport of `H`-centres (`MetricFlow.isHCenter_of_wassersteinOnePrimal_le`) applies. Claim
  9.23.5(b) for `H'`-centres (`KernelExtension.exists_map_eq_of_isHCenter_of_le`) then gives
  `y₂ = φ_∞(y'_2, t(y₂))` with `d_{g'_{t(y₂)}}(y', y'_2) ≤ 3 C r'`, and the time-local comparison
  of `g'_{t(y₂)}` with `g'_t` (`Realization.exists_eventually_limitMetric_comparison`) bounds
  `d_{g'_t}(y', y'_2)` (`KernelExtension.exists_parabolicBall_subset_image`). The paper's base time
  `t - r'^2` cannot be used directly: `t(y₂) - (t - r'^2)` may be `0`. Proposition 9.17(b) is not
  used.
* **Continuity** (`KernelExtension.continuous_toSpaceTime`), through the convergence criterion of
  Proposition 3.34(c) (`MetricFlow.tendsto_iff_time_and_pastKernels`); every time of the window is
  a left-accumulation time (`Realization.isLeftAccumulationTime`). The paper bounds the kernel
  distance at `t'' = min(t, t₁)` by `C^* √|t - t₁| + d_{g'_{t''}}(y', y'_1)`, which needs `g'_{t''}`
  to be comparable with `g'_t` uniformly; here the second term is taken at the fixed time `t`
  (`KernelExtension.wassersteinOnePrimal_kernelProbability_map_le`): the kernels of
  `φ_∞(y'_1, t₁)` and `φ_∞(y'_1, t)` are compared at `t''` by Claim 9.23.5(a), those of
  `φ_∞(y'_1, t)` and `φ_∞(y', t)` by the contraction of kernels and the `1`-Lipschitz bound.
* **Injectivity** from Claim 9.23.6 (`KernelExtension.injective_map`); (a) then follows from
  continuity, injectivity and openness.
* (b): the slice inclusion `X^∞_t → X^∞` is continuous at left-accumulation times (Proposition
  3.34(b), `MetricFlow.continuous_sliceInclusion`), and the image of `φ_{∞,t}` is the preimage of
  the open image of `φ_∞` (as in the paper).
* The "every preimage" form of Claim 9.23.5(b), as printed, follows from the existential form and
  the injectivity of `φ_{∞,t}` (`KernelExtension.exists_map_eq_of_isHCenter_of_le_forall`,
  `KernelExtension.exists_map_eq_of_isHCenter_forall`, and `Extension.hcenter_forall` for the
  constants of an `Extension`).

## Labels

Claim 9.23.7 (`KernelExtension.isOpenEmbedding_toSpaceTime`, `KernelExtension.isOpenEmbedding_map`
and their components) is **C** because of the corrected domain (the open window `(lo, hi)` and
`M' = D.space`; the printed `I'` may contain `t_max`) and its dependence on `Φ`. The openness step
through `H'`-centres repairs a gap in the printed proof (it is a proof repair, not a statement
correction); the natural topology is the one fixed by Definition 9.11(2) (a reading, not a
correction). The chart forms of Proposition 9.16(a), (b) it uses through Claims 9.23.5 and 9.23.6
are **P** (IC-55, IC-64). The statements quantify over `Φ : LimitMap D`, which exists under
`Realization.MassPos` (`Realization.exists_limitMap`, **C on `MassPos`**). The printed "every
preimage" form of Claim 9.23.5(b) is **C** for the same reasons (corrected domain, short time).
`Realization.isLeftAccumulationTime`, `Realization.exists_subset_of_mem_nhds` and the composition
with a homeomorphism of the carrier are **P**. Given `Φ`, nothing here uses `MassPos`, `n ≠ 0` or a
new hypothesis; there is no new K.

## Main definitions

* `Lemma923Map.KernelExtension.toSpaceTime`: `φ_∞ : M' × I' → X^∞`, `(p, w) ↦ (w, φ_{∞,w}(p))`.

## Main results

* `Lemma923Map.Realization.isLeftAccumulationTime`: times of the window are left-accumulation
  times of `X^∞`; `Lemma923Map.Realization.exists_subset_of_mem_nhds`: product neighbourhoods
  of `M' × I'` contain `d_{g'_w}`-balls times intervals.
* `KernelExtension.wassersteinOnePrimal_kernelProbability_map_le`: the kernel estimate behind
  continuity; `KernelExtension.continuous_toSpaceTime`, `KernelExtension.injective_toSpaceTime`.
* `KernelExtension.isHCenter_map_of_mem_parabolicBall`: `φ_∞(p, w - 4ρ²)` is an `H'`-centre of
  every point of `P^*(φ_∞(p, w); ρ)`; `KernelExtension.exists_parabolicBall_subset_image`: small
  parabolic balls lie in the image of small product neighbourhoods;
  `KernelExtension.isOpenMap_toSpaceTime`, `KernelExtension.isOpen_range_toSpaceTime`.
* `KernelExtension.isOpenEmbedding_toSpaceTime`: **Claim 9.23.7(a)**;
  `KernelExtension.isOpenEmbedding_toSpaceTime_homeomorph`,
  `KernelExtension.isOpenEmbedding_ulift_spaceOpens`: the same on a homeomorphic carrier, and in
  the shape of the field `RegularChart.isOpenEmbedding`.
* `KernelExtension.isOpenEmbedding_map`: **Claim 9.23.7(b)**, slice form.
* `KernelExtension.toSpaceTime_center`, `KernelExtension.range_toSpaceTime_mem_nhds`: the image of
  `φ_∞` is a neighbourhood of `x_∞`.
* `KernelExtension.exists_map_eq_of_isHCenter_of_le_forall`,
  `KernelExtension.exists_map_eq_of_isHCenter_forall`, `Extension.hcenter_forall`: Claim 9.23.5(b)
  in the printed "every preimage" form at every time of the window.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w u'

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

variable (D : Realization P C J H L τ xInf xs)

/-- **Times of the window are left-accumulation times of `X^∞`**: the window is an open interval
of times of `X^∞` (the hypothesis of the natural-topology criteria, Proposition 3.34(b), (c)). -/
theorem isLeftAccumulationTime {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    MetricFlow.IsLeftAccumulationTime (P none).times w := by
  intro ε hε
  refine ⟨max (w - ε / 2) ((D.lo + w) / 2), D.times_none ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (show D.lo < (D.lo + w) / 2 by linarith [hw.1]).trans_le (le_max_right _ _)
  · exact (max_lt (by linarith) (by linarith [hw.1])).trans hw.2
  · exact (show w - ε < w - ε / 2 by linarith).trans_le (le_max_left _ _)
  · exact max_lt (by linarith) (by linarith [hw.1])

/-- **Product neighbourhoods in `M' × I'`**: every neighbourhood of `(p, w)` contains the set of
`(q, w')` with `d_{g'_w}(p, q) < ε` and `|w' - w| < ε`, for some `ε > 0`. -/
theorem exists_subset_of_mem_nhds {p : D.space} {w : Ioo D.lo D.hi}
    {N : Set (D.space × Ioo D.lo D.hi)} (hN : N ∈ 𝓝 (p, w)) :
    ∃ ε : ℝ, 0 < ε ∧ {q : D.space × Ioo D.lo D.hi |
      riemannianEDistOf (D.limitMetric w) (p : L.domain) (q.1 : L.domain) < ENNReal.ofReal ε ∧
        |(q.2 : ℝ) - w| < ε} ⊆ N := by
  rw [nhds_prod_eq] at hN
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hN
  obtain ⟨U', hU', hU'U⟩ := (mem_nhds_subtype D.space p U).1 hU
  obtain ⟨r', hr', hrU⟩ :=
    exists_pos_riemannianClosedBallOf_subset_of_mem_nhds (D.limitMetric w) (p : L.domain) hU'
  obtain ⟨ε', hε', hV'⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min r' ε', lt_min hr' hε', fun q hq => hUV ⟨hU'U (hrU ?_), hV' ?_⟩⟩
  · change riemannianEDistOf (D.limitMetric w) (p : L.domain) q.1 ≤ ENNReal.ofReal r'
    exact hq.1.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hq.2.trans_le (min_le_right _ _)

end Realization

namespace KernelExtension

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **The space-time map `φ_∞ : M' × I' → X^∞`**, `(p, w) ↦ (w, φ_{∞,w}(p))`. -/
def toSpaceTime (X : KernelExtension Φ Cs) (q : D.space × Ioo D.lo D.hi) :
    (P none).flow.SpaceTime :=
  ⟨⟨q.2, D.times_none q.2.2⟩, X.map q.2 q.2.2 q.1⟩

/-- The time of `φ_∞(p, w)` is `w`. -/
@[simp] theorem toSpaceTime_time (X : KernelExtension Φ Cs) (q : D.space × Ioo D.lo D.hi) :
    ((X.toSpaceTime q).time : ℝ) = q.2 :=
  rfl

/-- The point of `φ_∞(p, w)` in the slice `X^∞_w` is `φ_{∞,w}(p)`. -/
theorem toSpaceTime_point (X : KernelExtension Φ Cs) (q : D.space × Ioo D.lo D.hi) :
    (X.toSpaceTime q).point = X.map q.2 q.2.2 q.1 :=
  rfl

/-! ### Continuity -/

/-- **The kernel estimate for the continuity of `φ_∞`**: for `σ ≤ w, w'`,
`d_{W₁}(ν_{φ_∞(p', w'); σ}, ν_{φ_∞(p, w); σ}) ≤ 2 |Cs| √|w' - w| + d_{g'_w}(p, p')`. The kernels of
`φ_∞(p', w')` and `φ_∞(p', w)` are compared at `min w w'` by Claim 9.23.5(a), those of
`φ_∞(p', w)` and `φ_∞(p, w)` by the contraction of kernels and the `1`-Lipschitz bound. -/
theorem wassersteinOnePrimal_kernelProbability_map_le (X : KernelExtension Φ Cs)
    (p p' : D.space) {w w' : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hw' : w' ∈ Ioo D.lo D.hi)
    (σ : (P none).times) (hσw : (σ : ℝ) ≤ w) (hσw' : (σ : ℝ) ≤ w') :
    wassersteinOnePrimal
        ((P none).flow.kernelProbability σ ⟨w', D.times_none hw'⟩ hσw' (X.map w' hw' p'))
        ((P none).flow.kernelProbability σ ⟨w, D.times_none hw⟩ hσw (X.map w hw p)) ≤
      ENNReal.ofReal (2 * |Cs| * Real.sqrt |w' - w|) +
        riemannianEDistOf (D.limitMetric w) (p : L.domain) p' := by
  have hmI : min w w' ∈ Ioo D.lo D.hi := ⟨lt_min hw.1 hw'.1, (min_le_left _ _).trans_lt hw.2⟩
  have hσm : (σ : ℝ) ≤ min w w' := le_min hσw hσw'
  have hmw : min w w' ≤ w := min_le_left _ _
  have hmw' : min w w' ≤ w' := min_le_right _ _
  have hd₁ : w' - min w w' ≤ |w' - w| := by
    rcases le_total w w' with h | h
    · rw [min_eq_left h]
      exact le_abs_self _
    · rw [min_eq_right h, sub_self]
      exact abs_nonneg _
  have hd₂ : w - min w w' ≤ |w' - w| := by
    rcases le_total w w' with h | h
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h, abs_sub_comm]
      exact le_abs_self _
  have hCs : ∀ a : ℝ, a ≤ |w' - w| →
      ENNReal.ofReal (Cs * Real.sqrt a) ≤ ENNReal.ofReal (|Cs| * Real.sqrt |w' - w|) := by
    intro a ha
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_abs_self Cs)
      (Real.sqrt_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) (abs_nonneg Cs)
  -- the same point at the two times, compared at `min w w'`
  have h₁ : wassersteinOnePrimal
      ((P none).flow.kernelProbability σ ⟨w', D.times_none hw'⟩ hσw' (X.map w' hw' p'))
      ((P none).flow.kernelProbability σ ⟨w, D.times_none hw⟩ hσw (X.map w hw p')) ≤
      ENNReal.ofReal (|Cs| * Real.sqrt |w' - w|) + ENNReal.ofReal (|Cs| * Real.sqrt |w' - w|) := by
    refine ((P none).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times σ
      ⟨min w w', D.times_none hmI⟩ ⟨w', D.times_none hw'⟩ ⟨w, D.times_none hw⟩ hσm hmw' hmw
      (X.map w' hw' p') (X.map w hw p')).trans ?_
    refine (wassersteinOnePrimal_triangle _
      (Measure.dirac (X.map (min w w') hmI p')).toProbabilityMeasure _).trans
        (add_le_add ?_ ?_)
    · rw [wassersteinOnePrimal_comm]
      exact (X.kernel_le p' (min w w') hmI w' hw' hmw').trans (hCs _ hd₁)
    · exact (X.kernel_le p' (min w w') hmI w hw hmw).trans (hCs _ hd₂)
  -- the two points at the time `w`
  have h₂ : wassersteinOnePrimal
      ((P none).flow.kernelProbability σ ⟨w, D.times_none hw⟩ hσw (X.map w hw p'))
      ((P none).flow.kernelProbability σ ⟨w, D.times_none hw⟩ hσw (X.map w hw p)) ≤
      riemannianEDistOf (D.limitMetric w) (p : L.domain) p' := by
    refine ((P none).flow.wassersteinOnePrimal_kernel_le_edist σ ⟨w, D.times_none hw⟩ hσw _
      _).trans ?_
    rw [edist_comm]
    exact X.edist_le hw p p'
  refine (wassersteinOnePrimal_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- **`φ_∞` is continuous for the natural topology** (Claim 9.23.7(a), continuity): by the
convergence criterion of Proposition 3.34(c) at the left-accumulation time `w`, through the kernel
estimate `wassersteinOnePrimal_kernelProbability_map_le`. -/
theorem continuous_toSpaceTime (X : KernelExtension Φ Cs) : Continuous X.toSpaceTime := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, w⟩
  have h2 : Continuous fun q : D.space × Ioo D.lo D.hi => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine ((P none).flow.tendsto_iff_time_and_pastKernels X.toSpaceTime (𝓝 (p, w)) _
    (D.isLeftAccumulationTime w.2)).2 ⟨h2.continuousAt, fun σ hσ ε hε => ?_⟩
  have hσ' : (σ : ℝ) < w := hσ
  have hc : Continuous fun q : D.space × Ioo D.lo D.hi =>
      ENNReal.ofReal (2 * |Cs| * Real.sqrt |(q.2 : ℝ) - w|) +
        riemannianEDistOf (D.limitMetric w) (p : L.domain) (q.1 : L.domain) := by
    have hd : Continuous fun x : L.domain => riemannianEDistOf (D.limitMetric w) (p : L.domain) x :=
      continuous_riemannianEDist _ _
    exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_abs.comp (h2.sub continuous_const))))).add
        (hd.comp (continuous_subtype_val.comp continuous_fst))
  have hA := hc.tendsto (p, w)
  simp only [sub_self, abs_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero,
    riemannianEDistOf_self, add_zero] at hA
  filter_upwards [h2.continuousAt.eventually (Ioi_mem_nhds hσ'),
    hA.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε))] with q hq₁ hq₂
  have hq₁' : (σ : ℝ) < q.2 := hq₁
  exact ⟨hq₁'.le, (X.wassersteinOnePrimal_kernelProbability_map_le p q.1 w.2 q.2.2 σ hσ'.le
    hq₁'.le).trans_lt hq₂⟩

/-! ### Injectivity -/

/-- **`φ_∞` is injective** (Claim 9.23.6: each `φ_{∞,w}` is injective). -/
theorem injective_toSpaceTime (X : KernelExtension Φ Cs) : Function.Injective X.toSpaceTime := by
  rintro ⟨p, w⟩ ⟨p', w'⟩ h
  have hw : w = w' :=
    Subtype.ext (congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) h)
  subst hw
  simp only [toSpaceTime, MetricFlow.SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
  exact Prod.ext (X.injective_map w.2 h) rfl

/-! ### Openness -/

/-- **`φ_∞(p, w - 4ρ²)` is an `H'`-centre of every point of `P^*(φ_∞(p, w); ρ)`**, for
`H' ≥ (2 |Cs| + 1 + 2 √H)²` (the corrected openness step of Claim 9.23.7(a)): a point `z` of the
parabolic ball has time `T ∈ [w - ρ², w + ρ²]`, and by Claim 9.23.5(a) and the monotonicity of
kernels, with `s = w - 4ρ²`,
`d_{W₁}(δ_{φ_∞(p, s)}, ν_{z; s}) ≤ (2 |Cs| + 1) ρ ≤ (2 |Cs| + 1) √(T - s)`.
No `H`-centre of `z` at `w - ρ²` and no openness of the slice image is used. -/
theorem isHCenter_map_of_mem_parabolicBall (X : KernelExtension Φ Cs) (p : D.space) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hb : w - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times) (hs : w - 4 * (ρ : ℝ) ^ 2 ∈ Ioo D.lo D.hi)
    {H' : ℝ≥0} (hH' : (2 * |Cs| + 1 + 2 * Real.sqrt H) ^ 2 ≤ H')
    {z : (P none).flow.SpaceTime}
    (hz : z ∈ (P none).flow.parabolicBall (X.toSpaceTime (p, ⟨w, hw⟩)) ρ hb) :
    w - (ρ : ℝ) ^ 2 ≤ z.time ∧ (z.time : ℝ) ≤ w + (ρ : ℝ) ^ 2 ∧
      ∃ hsz : w - 4 * (ρ : ℝ) ^ 2 ≤ z.time,
        (P none).flow.IsHCenter H' ⟨w - 4 * (ρ : ℝ) ^ 2, D.times_none hs⟩ z.time hsz z.point
          (X.map _ hs p) := by
  have hH := D.isHConcentrated_none
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hsq : ((ρ ^ 2 : ℝ≥0) : ℝ) = (ρ : ℝ) ^ 2 := NNReal.coe_pow ρ 2
  have hρ2 : 0 ≤ (ρ : ℝ) ^ 2 := sq_nonneg _
  obtain ⟨⟨T, hTI⟩, y₂⟩ := z
  obtain ⟨hy, hTu, hcost⟩ := hz
  have hTlo : w - (ρ : ℝ) ^ 2 ≤ T := by
    have h' : w - ((ρ ^ 2 : ℝ≥0) : ℝ) ≤ T := hy
    rwa [hsq] at h'
  have hThi : T ≤ w + (ρ : ℝ) ^ 2 := by
    have h' : T ≤ w + ((ρ ^ 2 : ℝ≥0) : ℝ) := hTu
    rwa [hsq] at h'
  have hsT : w - 4 * (ρ : ℝ) ^ 2 ≤ T := by linarith only [hTlo, hρ2]
  have hsw : w - 4 * (ρ : ℝ) ^ 2 ≤ w := by linarith only [hρ2]
  refine ⟨hTlo, hThi, hsT, ?_⟩
  -- the kernels at `w - 4ρ²` are at least as close as those at `w - ρ²`
  have hmono := (P none).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times
    ⟨w - 4 * (ρ : ℝ) ^ 2, D.times_none hs⟩ ⟨w - ((ρ ^ 2 : ℝ≥0) : ℝ), hb⟩ ⟨w, D.times_none hw⟩
    ⟨T, hTI⟩ (show w - 4 * (ρ : ℝ) ^ 2 ≤ w - ((ρ ^ 2 : ℝ≥0) : ℝ) by rw [hsq]; linarith only [hρ2])
    (show w - ((ρ ^ 2 : ℝ≥0) : ℝ) ≤ w from sub_le_self _ (NNReal.coe_nonneg _)) hy
    (X.map w hw p) y₂
  have hsqrt : Real.sqrt (w - (w - 4 * (ρ : ℝ) ^ 2)) = 2 * ρ := by
    rw [show w - (w - 4 * (ρ : ℝ) ^ 2) = (2 * (ρ : ℝ)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hρT : (ρ : ℝ) ≤ Real.sqrt (T - (w - 4 * (ρ : ℝ) ^ 2)) :=
    (Real.sqrt_sq hρ0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith only [hTlo, hρ2]))
  have h₁ : ENNReal.ofReal (Cs * Real.sqrt (w - (w - 4 * (ρ : ℝ) ^ 2))) ≤
      ENNReal.ofReal (2 * |Cs| * ρ) := by
    rw [hsqrt]
    have h := mul_le_mul_of_nonneg_right (le_abs_self Cs) hρ0.le
    exact ENNReal.ofReal_le_ofReal (by linarith only [h])
  have hW₁ : wassersteinOnePrimal (Measure.dirac (X.map _ hs p)).toProbabilityMeasure
      ((P none).flow.kernelProbability ⟨w - 4 * (ρ : ℝ) ^ 2, D.times_none hs⟩ ⟨T, hTI⟩ hsT y₂) ≤
      ENNReal.ofReal ((2 * |Cs| + 1) * Real.sqrt (T - (w - 4 * (ρ : ℝ) ^ 2))) := by
    refine (wassersteinOnePrimal_triangle _ ((P none).flow.kernelProbability
      ⟨w - 4 * (ρ : ℝ) ^ 2, D.times_none hs⟩ ⟨w, D.times_none hw⟩ hsw (X.map w hw p)) _).trans ?_
    refine (add_le_add ((X.kernel_le p _ hs w hw hsw).trans h₁)
      ((hmono.trans hcost.le).trans_eq ENNReal.ofReal_coe_nnreal.symm)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hρ0.le]
    have h := mul_le_mul_of_nonneg_left hρT (show 0 ≤ 2 * |Cs| + 1 by positivity)
    exact ENNReal.ofReal_le_ofReal (by linarith only [h])
  have h₂ : wassersteinOnePrimal (Measure.dirac y₂).toProbabilityMeasure
      ((P none).flow.kernelProbability ⟨T, hTI⟩ ⟨T, hTI⟩ le_rfl y₂) ≤
      ENNReal.ofReal (0 * Real.sqrt (T - (w - 4 * (ρ : ℝ) ^ 2))) := by
    rw [(P none).flow.kernelProbability_self, wassersteinOnePrimal_self]
    exact bot_le
  exact (P none).flow.isHCenter_of_wassersteinOnePrimal_le hH
    (s := ⟨w - 4 * (ρ : ℝ) ^ 2, D.times_none hs⟩) (t := ⟨T, hTI⟩) (T := ⟨T, hTI⟩) hsT le_rfl
    (x := y₂) (y := y₂) (z := X.map _ hs p) (by positivity) le_rfl hW₁ h₂ (by rwa [add_zero])

/-- **Small parabolic balls about `φ_∞(p, w)` lie in the image of a small product neighbourhood**
(Claim 9.23.7(a), openness; corrected route): for every `ε > 0` there is `r > 0` such that for
`0 < ρ ≤ r` every point `y₂` of `P^*(φ_∞(p, w); ρ)` is `φ_∞(p₂, T)` with `d_{g'_w}(p, p₂) < ε` and
`|T - w| < ε`. The point `φ_∞(p, w - 4ρ²)` is an `H'`-centre of `y₂`
(`isHCenter_map_of_mem_parabolicBall`), so Claim 9.23.5(b) for `H'`-centres gives `p₂` with
`d_{g'_T}(p, p₂) ≤ 3 C ρ`, and the time-local comparison of `g'_T` with `g'_w` bounds
`d_{g'_w}(p, p₂)`. -/
theorem exists_parabolicBall_subset_image (X : KernelExtension Φ Cs) (p : D.space) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ ρ : ℝ≥0, 0 < ρ → ρ ≤ r →
      ∀ hb : w - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times,
        (P none).flow.parabolicBall (X.toSpaceTime (p, ⟨w, hw⟩)) ρ hb ⊆
          X.toSpaceTime '' {q | riemannianEDistOf (D.limitMetric w) (p : L.domain)
            (q.1 : L.domain) < ENNReal.ofReal ε ∧ |(q.2 : ℝ) - w| < ε} := by
  -- the concentration constant of the transported centres
  have hH₅ : (2 * |Cs| + 1 + 2 * Real.sqrt H) ^ 2 ≤
      ((Real.toNNReal ((2 * |Cs| + 1 + 2 * Real.sqrt H) ^ 2) : ℝ≥0) : ℝ) :=
    Real.le_coe_toNNReal _
  have hHH₅ : H ≤ Real.toNNReal ((2 * |Cs| + 1 + 2 * Real.sqrt H) ^ 2) := by
    rw [← NNReal.coe_le_coe]
    refine le_trans ?_ hH₅
    nlinarith [Real.sq_sqrt (NNReal.coe_nonneg H), Real.sqrt_nonneg (H : ℝ), abs_nonneg Cs]
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hcen⟩ := X.exists_map_eq_of_isHCenter_of_le hHH₅
  obtain ⟨r₀, hr₀, hball⟩ := D.exists_closure_riemannianBallOf_subset_nhds hw p.2
  obtain ⟨η₁, hη₁, hball'⟩ := Metric.eventually_nhds_iff.1 hball
  obtain ⟨R₀, hR₀, hlow, -⟩ := D.exists_eventually_limitMetric_comparison hw
  obtain ⟨η₂, hη₂, hlow'⟩ :=
    Metric.eventually_nhds_iff.1 (hlow (1 / 2) (by norm_num) (by norm_num))
  clear hball hlow
  have hlo : 0 < w - D.lo := sub_pos.2 hw.1
  have hhi : 0 < D.hi - w := sub_pos.2 hw.2
  -- the bounds on `ρ²` and on `ρ`
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ min (min (min ((w - D.lo) / 8) ((D.hi - w) / 2))
      (min (δ₂ / 10) (η₁ / 8))) (min (η₂ / 2) (ε / 2)) := ⟨_, by positivity, le_rfl⟩
  simp only [le_min_iff] at ha'
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₃, ha₄⟩, ha₅, ha₆⟩ := ha'
  obtain ⟨b, hb₀, hb'⟩ : ∃ b : ℝ, 0 < b ∧
      b ≤ min (r₀ / (3 * C₂)) (min (R₀ / (12 * C₂)) (ε / (12 * C₂))) :=
    ⟨_, by positivity, le_rfl⟩
  simp only [le_min_iff] at hb'
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb'
  have hb₁' := (le_div_iff₀ (by positivity)).1 hb₁
  have hb₂' := (le_div_iff₀ (by positivity)).1 hb₂
  have hb₃' := (le_div_iff₀ (by positivity)).1 hb₃
  have hab : 0 < min (Real.sqrt a) b := lt_min (Real.sqrt_pos.2 ha) hb₀
  refine ⟨Real.toNNReal (min (Real.sqrt a) b), Real.toNNReal_pos.2 hab,
    fun ρ hρ hρr hb => ?_⟩
  have hρ' : (ρ : ℝ) ≤ min (Real.sqrt a) b := (Real.le_toNNReal_iff_coe_le hab.le).1 hρr
  have hρa : (ρ : ℝ) ^ 2 ≤ a :=
    (pow_le_pow_left₀ ρ.coe_nonneg (hρ'.trans (min_le_left _ _)) 2).trans_eq (Real.sq_sqrt ha.le)
  have hρb : (ρ : ℝ) ≤ b := hρ'.trans (min_le_right _ _)
  have hρ2 : 0 ≤ (ρ : ℝ) ^ 2 := sq_nonneg _
  have hs : w - 4 * (ρ : ℝ) ^ 2 ∈ Ioo D.lo D.hi :=
    ⟨by linarith only [hρa, ha₁, hlo], by linarith only [hρ2, hw.2]⟩
  rintro ⟨⟨T, hTI⟩, y₂⟩ hz
  -- `φ_∞(p, w - 4ρ²)` is an `H₅`-centre of `y₂`
  obtain ⟨hTlo, hThi, hsT, hcenter⟩ := X.isHCenter_map_of_mem_parabolicBall p hw hρ hb hs hH₅ hz
  have hTlo' : w - (ρ : ℝ) ^ 2 ≤ T := hTlo
  have hThi' : T ≤ w + (ρ : ℝ) ^ 2 := hThi
  have hTw : T ∈ Ioo D.lo D.hi :=
    ⟨by linarith only [hTlo', hρa, ha₁, hlo], by linarith only [hThi', hρa, ha₂, hhi]⟩
  -- Claim 9.23.5(b) for `H₅`-centres from the time `w - 4ρ²`
  have hsqrt : Real.sqrt (T - (w - 4 * (ρ : ℝ) ^ 2)) ≤ 3 * ρ :=
    (Real.sqrt_le_sqrt (by linarith only [hThi', hρ2])).trans_eq (Real.sqrt_sq (by positivity))
  have hC₂s : C₂ * Real.sqrt (T - (w - 4 * (ρ : ℝ) ^ 2)) ≤ 3 * C₂ * b := by
    have h₁ := mul_le_mul_of_nonneg_left hsqrt hC₂.le
    have h₂ := mul_le_mul_of_nonneg_left hρb hC₂.le
    linarith only [h₁, h₂]
  have hsη : dist (w - 4 * (ρ : ℝ) ^ 2) w < η₁ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hρa, ha₄, hη₁, hρ2]
  obtain ⟨hK, hKs⟩ :=
    hball' hsη (C₂ * Real.sqrt (T - (w - 4 * (ρ : ℝ) ^ 2))) (by linarith only [hC₂s, hb₁'])
  obtain ⟨p₂, hp₂, hd⟩ := hcen _ hs T hTw hsT (by linarith only [hThi', hρa, ha₃, hδ₂]) p hK hKs
    y₂ hcenter
  -- the distance at the time `w`
  have hTη : dist T w < η₂ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hTlo', hThi', hρa, ha₅, hη₂, hρ2]
  have hdT : riemannianEDistOf (D.limitMetric T) (p : L.domain) p₂ <
      ENNReal.ofReal (1 / 2 * R₀) :=
    hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by linarith only [hC₂s, hb₂', hR₀]))
  have hdw : riemannianEDistOf (D.limitMetric w) (p : L.domain) p₂ ≤ ENNReal.ofReal (ε / 2) := by
    have h2 : ENNReal.ofReal (1 / 2) * riemannianEDistOf (D.limitMetric w) (p : L.domain) p₂ ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ε / 2) := by
      refine (hlow' hTη p (subset_closure p.2) p₂ hdT).trans (hd.trans ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hC₂s, hb₃'])
    exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h2
  refine ⟨(p₂, ⟨T, hTw⟩), ⟨hdw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2
    (by linarith only [hε])), ?_⟩,
    congrArg (fun z => (⟨⟨T, hTI⟩, z⟩ : (P none).flow.SpaceTime)) hp₂⟩
  change |T - w| < ε
  rw [abs_lt]
  constructor <;> linarith only [hTlo', hThi', hρa, ha₆, hε, hρ2]

/-- **`φ_∞` is an open map for the natural topology** (Claim 9.23.7(a), openness): the image of
an open set contains all small parabolic balls about each of its points
(`exists_parabolicBall_subset_image`), which is the openness rule of Definition 3.32. -/
theorem isOpenMap_toSpaceTime (X : KernelExtension Φ Cs) : IsOpenMap X.toSpaceTime := by
  intro N hN
  refine ((P none).flow.isOpen_natural_iff _).2 ?_
  rintro _ ⟨⟨p, w⟩, hpw, rfl⟩
  obtain ⟨ε, hε, hεN⟩ := D.exists_subset_of_mem_nhds (hN.mem_nhds hpw)
  obtain ⟨r, hr, hsub⟩ := X.exists_parabolicBall_subset_image p w.2 hε
  exact ⟨r, hr, fun ρ hρ hρr hb => (hsub ρ hρ hρr hb).trans (image_mono hεN)⟩

/-! ### Claim 9.23.7 -/

/-- **Claim 9.23.7(a)** (`Cl_chi_infty_homeo`, corrected): `φ_∞ : M' × I' → X^∞` is a
homeomorphism onto an open subset of `X^∞` with its natural topology. **C**. -/
theorem isOpenEmbedding_toSpaceTime (X : KernelExtension Φ Cs) :
    IsOpenEmbedding X.toSpaceTime :=
  .of_continuous_injective_isOpenMap X.continuous_toSpaceTime X.injective_toSpaceTime
    X.isOpenMap_toSpaceTime

/-- **The image of `φ_∞` is open** in the natural topology of `X^∞`. -/
theorem isOpen_range_toSpaceTime (X : KernelExtension Φ Cs) : IsOpen (range X.toSpaceTime) :=
  X.isOpenEmbedding_toSpaceTime.isOpen_range

/-- **Claim 9.23.7(a) on a homeomorphic carrier**: for a homeomorphism `e : Y ≃ₜ M'`,
`(y, w) ↦ (w, φ_{∞,w}(e y))` is an open embedding. -/
theorem isOpenEmbedding_toSpaceTime_homeomorph (X : KernelExtension Φ Cs) {Y : Type*}
    [TopologicalSpace Y] (e : Y ≃ₜ D.space) :
    IsOpenEmbedding fun q : Y × Ioo D.lo D.hi =>
      (⟨⟨q.2, D.times_none q.2.2⟩, X.map q.2 q.2.2 (e q.1)⟩ : (P none).flow.SpaceTime) :=
  X.isOpenEmbedding_toSpaceTime.comp (e.prodCongr (Homeomorph.refl _)).isOpenEmbedding

/-- **Claim 9.23.7(a) in the shape of the field `RegularChart.isOpenEmbedding`**, for the carrier
`ULift M'` (`M' = D.spaceOpens`) and the slices `w q ↦ φ_{∞,w}(q.down)`. -/
theorem isOpenEmbedding_ulift_spaceOpens (X : KernelExtension Φ Cs) :
    IsOpenEmbedding fun q : ULift.{u'} D.spaceOpens × Ioo D.lo D.hi =>
      (⟨⟨q.2, D.times_none q.2.2⟩, X.map q.2 q.2.2 ⟨q.1.down.1, q.1.down.2⟩⟩ :
        (P none).flow.SpaceTime) :=
  X.isOpenEmbedding_toSpaceTime_homeomorph (Homeomorph.ulift.trans (Homeomorph.setCongr rfl))

/-- **Claim 9.23.7(b)**, slice form: every `φ_{∞,w}` is an open embedding into the slice
`X^∞_w`. Its image is the preimage of the open image of `φ_∞` under the slice inclusion, which is
continuous at the left-accumulation time `w` (Proposition 3.34(b)). With Claim 9.23.6
(`exists_mem_nhds_edist_eq`) `φ_{∞,w}` is a local isometry onto an open subset. **C**. -/
theorem isOpenEmbedding_map (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    IsOpenEmbedding (X.map w hw) := by
  refine ⟨X.isEmbedding_map hw, ?_⟩
  have heq : range (X.map w hw) =
      (fun z => (⟨⟨w, D.times_none hw⟩, z⟩ : (P none).flow.SpaceTime)) ⁻¹'
        range X.toSpaceTime := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p, ⟨w, hw⟩), rfl⟩
    · rintro ⟨⟨p, ⟨w', hw'⟩⟩, hpw⟩
      have hww : w' = w := congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpw
      subst hww
      simp only [toSpaceTime, MetricFlow.SpaceTime.mk.injEq, heq_eq_eq, true_and] at hpw
      exact ⟨p, hpw⟩
  rw [heq]
  exact X.isOpen_range_toSpaceTime.preimage
    ((P none).flow.continuous_sliceInclusion ⟨w, D.times_none hw⟩ (D.isLeftAccumulationTime hw))

/-! ### The centre -/

/-- **`φ_∞` passes through `x_∞`**: `φ_∞(x', t(x_∞)) = x_∞` (Claim 9.23.5(c)). -/
theorem toSpaceTime_center (X : KernelExtension Φ Cs) :
    X.toSpaceTime (⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩,
      ⟨(xInf.time : ℝ), D.time_mem⟩) = xInf := by
  have h := X.map_center
  cases xInf with
  | mk tt pt => exact congrArg (fun z => (⟨tt, z⟩ : (P none).flow.SpaceTime)) h

/-- **The image of `φ_∞` is a neighbourhood of `x_∞`** in the natural topology. -/
theorem range_toSpaceTime_mem_nhds (X : KernelExtension Φ Cs) : range X.toSpaceTime ∈ 𝓝 xInf :=
  X.isOpen_range_toSpaceTime.mem_nhds ⟨_, X.toSpaceTime_center⟩

/-! ### Claim 9.23.5(b) in the printed form -/

/-- **Claim 9.23.5(b) for `H'`-centres in the printed "every preimage" form**, `H' ≥ H`: under the
hypotheses of `exists_map_eq_of_isHCenter_of_le`, `y₂` lies in the image of `φ_{∞,w₂}` and **every**
preimage `p₂` of `y₂` has `d_{g'_{w₂}}(p₁, p₂) ≤ C₂ √(w₂ - w₁)` (the preimage is unique, Claim
9.23.6). -/
theorem exists_map_eq_of_isHCenter_of_le_forall (X : KernelExtension Φ Cs) {H' : ℝ≥0}
    (hHH' : H ≤ H') :
    ∃ C₂ δ₂ : ℝ, 0 < C₂ ∧ 0 < δ₂ ∧ ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < δ₂ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (C₂ * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₂ * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
          (X.map w₁ h₁ p₁) →
        y₂ ∈ range (X.map w₂ h₂) ∧ ∀ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ →
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (C₂ * Real.sqrt (w₂ - w₁)) := by
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hb⟩ := X.exists_map_eq_of_isHCenter_of_le hHH'
  refine ⟨C₂, δ₂, hC₂, hδ₂, fun w₁ h₁ w₂ h₂ hle hδ p₁ hK hKs y₂ hy => ?_⟩
  obtain ⟨p₂, hp₂, hd⟩ := hb w₁ h₁ w₂ h₂ hle hδ p₁ hK hKs y₂ hy
  refine ⟨⟨p₂, hp₂⟩, fun p₂' hp₂' => ?_⟩
  rwa [X.injective_map h₂ (hp₂'.trans hp₂.symm)]

/-- **Claim 9.23.5(b) in the printed "every preimage" form** (`H`-centres). **C**. -/
theorem exists_map_eq_of_isHCenter_forall (X : KernelExtension Φ Cs) :
    ∃ C₂ δ₂ : ℝ, 0 < C₂ ∧ 0 < δ₂ ∧ ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < δ₂ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (C₂ * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₂ * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
          (X.map w₁ h₁ p₁) →
        y₂ ∈ range (X.map w₂ h₂) ∧ ∀ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ →
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (C₂ * Real.sqrt (w₂ - w₁)) :=
  X.exists_map_eq_of_isHCenter_of_le_forall le_rfl

end KernelExtension

namespace Extension

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs δ : ℝ}

/-- **Claim 9.23.5(b) in the printed "every preimage" form, for an `Extension`** (its own
constants `Cs`, `δ`): from the field `hcenter` (existential form) and the injectivity of the
extended maps (Claim 9.23.6, `KernelExtension.injective_map`), `y₂` lies in the image of
`φ_{∞,w₂}` and **every** preimage `p₂` of `y₂` has `d_{g'_{w₂}}(p₁, p₂) ≤ Cs √(w₂ - w₁)`. **C**. -/
theorem hcenter_forall (X : Extension Φ Cs δ) :
    ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi) (h : w₁ ≤ w₂),
      w₂ - w₁ < δ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (Cs * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (Cs * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
          (X.map w₁ h₁ p₁) →
        y₂ ∈ range (X.map w₂ h₂) ∧ ∀ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ →
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (Cs * Real.sqrt (w₂ - w₁)) := by
  intro w₁ h₁ w₂ h₂ h hδ p₁ hK hKs y₂ hy
  obtain ⟨p, hp, hd⟩ := X.hcenter w₁ h₁ w₂ h₂ h hδ p₁ hK hKs y₂ hy
  refine ⟨⟨p, hp⟩, fun p₂ hp₂ => ?_⟩
  rwa [X.toKernelExtension.injective_map h₂ (hp₂.trans hp.symm)]

end Extension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
