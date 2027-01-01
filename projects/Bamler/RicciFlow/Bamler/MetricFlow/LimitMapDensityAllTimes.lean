/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen
import RicciFlow.Bamler.MetricFlow.Lemma923ChartFields
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitDensityIdentity

/-!
# Claim 9.23.8(a): the density identity from the times of `Q` to every time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.8(a) (the eighth claim environment, `Cl_chi_chart_a`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5922–5966), the step "we claim that the same holds for all
`t ∈ Ĩ`": a density field `v` on `M'` with `d((φ_{∞,t})^* μ_t) = v_t dg'_t` at the times of the
dense set `Q` has it at every time. This is step S5 of lane L6c (scout S-L6C); with S4 (the
identity on `Q`) it gives Air's `KernelExtension.ConjugateField` for `n ≠ 0` (step S6).

The data are those of Claims 9.23.3 and 9.23.5, with the openness of Claim 9.23.7: a realization
`D`, its limit maps `Φ : LimitMap D` on `Q`, and their extension `X : KernelExtension Φ Cs` to
every time of the window; `M'` is `D.spaceOpens`, `g'_t` is `D.limitMetric t` restricted to `M'`,
and measures on `M'` carry the Borel structure `borelOf` (the `Subtype` structure is erased
locally, as in `Lemma923ChartFields`).

## Main results

* `ProbabilityMeasure.abs_integral_sub_le_of_wassersteinOnePrimal_dirac_le`: integrating a bounded
  function with modulus `ε` on `B(z, δ)` against `ν` differs from its value at `z` by at most
  `ε + 2 B W₁(δ_z, ν)/δ` (Markov's inequality for the first moment).
* `Realization.metricCPConvergenceOn_limitMetric_restrictOpen`: `g'_{σ_k}|U → g'_w|U` in `C⁰` on
  compacts as `σ_k → w` in the window.
* `KernelExtension.isOpenEmbedding_map_spaceOpens`: `φ_{∞,w}` on the carrier `D.spaceOpens`.
* `KernelExtension.exists_forall_mem_range_map_of_wassersteinOnePrimal_lt`: Claim 9.23.7(a)
  uniformly over a compact subset `S` of `φ_{∞,t₀}(M')`: a point of `X^∞_t`, `t - t₀` small, whose
  kernel at `t₀` is `W₁`-close to a Dirac mass at a point of `S` lies in `φ_{∞,t}(M')`.
* `KernelExtension.exists_forall_abs_integral_kernel_sub_le`: for `u = f ∘ φ_{∞,t₀}⁻¹` (`f`
  continuous with compact support on `M'`, extended by zero) the heat flow
  `ũ_t(x) = ∫ u dν_{x;t₀}` is uniformly close on all of `X^∞_t` to `f ∘ φ_{∞,t}⁻¹` (extended by
  zero) for `t ↘ t₀`; this contains the paper's `sup_{X^∞_t \ φ_{∞,t}(M')} ũ_t → 0`.
* `KernelExtension.comap_eq_withDensity_of_forall_mem_Q_of_continuousOn`: **S5, local form**: the
  identity at `t₀ ∈ J'` from the identity at the times of `Q ∩ (t₀, t')`, `[t₀, t'] ⊆ J'`, and the
  joint continuity of `v` on `[t₀, t'] × M'`.
* `KernelExtension.comap_eq_withDensity_of_forall_mem_Q`: **S5** in the form of the scout's probe
  (S-L6C `L6cProbe.lean` l.425), without its unused hypothesis `v ≥ 0`.

## Proof, and where it differs from the paper

The paper fixes `t₀ ∉ Q` and a test function `u' ≥ 0` with `u = u' ∘ φ_{∞,t₀}⁻¹` 1-Lipschitz,
shows (i) `sup ũ_t → 0` off `φ_{∞,t}(M')` as `t ↘ t₀`, by contradiction (H-centres `z_j` of
points `x_j` off the image, `Lem_nu_BA_bound`, a limit `z_∞`, and `x_j ∈ P^*(z_∞; r')` against
Claim 9.23.7(a)), and (ii) passes to the limit along `t ∈ Q`, `t ↘ t₀`, in
`∫ u dμ_{t₀} = ∫ ũ_t dμ_t = ∫_{M'} (ũ_t ∘ φ_{∞,t}) v_t dg'_t`. Here:

* **Identification.** The identity at `t₀` is Q2's density identity
  (`comap_eq_withDensity_of_tendsto_integral`) along `t_k ∈ Q`, `t_k ↘ t₀`
  (`LimitMap.exists_seq_right`; this is where the density of `Q` enters), tested against every
  continuous compactly supported `f ≥ 0` on `M'`, not only those with `f ∘ φ⁻¹` Lipschitz. Q2
  passes to the limit in `v_{t_k} dg'_{t_k}`; it needs only `C⁰` convergence of the metrics and
  locally uniform convergence of the densities, so of `v` only the joint continuity on
  `[t₀, t'] × M'` is used, not the conjugate heat equation and not `v ≥ 0`.
* **Duality.** `∫ u dμ_{t₀} = ∫ ũ_{t_k} dμ_{t_k}` is the reproduction field of
  `ConjugateHeatFlow` (`Measure.integral_kernel_comp`).
* **In the image** the continuity of `ũ` at the initial time is replaced by Claim 9.23.5(a)
  (`KernelExtension.kernel_le`, `W₁(δ_{φ_{t₀}(p)}, ν_{φ_t(p);t₀}) ≤ C^* √(t - t₀)`), the uniform
  continuity of `u` and Markov's inequality.
* **Off the image** (step (i)) the argument is quantitative instead of by contradiction. A finite
  cover of the compact support of `u` by balls `B(z, ρ_z/2)`, `ρ_z` from Air's
  `KernelExtension.exists_parabolicBall_subset_image` (Claim 9.23.7(a) as the paper uses it;
  Air's corrected base time `t₀ - 4ρ²` is internal to that lemma), and the monotonicity of kernel
  distances place every point whose kernel at `t₀` is `W₁`-close to a Dirac mass on the support in
  the image. An `H`-centre `z` of a point `x` off the image has `W₁(δ_z, ν_{x;t₀}) ≤ √(H(t - t₀))`,
  so `u` vanishes on a fixed ball about `z`, and Markov's inequality for the first moment (in
  place of the paper's second-moment `Lem_nu_BA_bound`) bounds `|ũ_t(x)|` by `C √(t - t₀)`.

## Labels

The generic estimate and the continuity of the limit metrics are **P**. The results on `X` are
**C** on statement-level grounds: they are stated for `X`, that is on the corrected domain of
Claims 9.23.5 and 9.23.7 (the realization's window `(lo, hi)`, `M' = D.space`), and through `Φ`
on `MassPos` (`Φ : LimitMap D` exists under `Realization.MassPos`). The repaired openness step of
Claim 9.23.7, which (C) uses through `exists_parabolicBall_subset_image`, is a proof route, not a
ground for C. Given `X`, nothing here uses `MassPos`, `n ≠ 0` or a new hypothesis; there is no new
K. The hypotheses of the probe are
weakened (joint continuity on one slab in place of the conjugate heat equation, `v ≥ 0` dropped,
one later time of `J'` in place of right-openness).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v w

namespace MeasureTheory.ProbabilityMeasure

/-- **Test integrals against a measure `W₁`-close to a Dirac mass.** Let `F` be measurable with
`|F| ≤ B`, and `|F y - F z| ≤ ε` whenever `d(z, y) < δ`. If `W₁(δ_z, ν) ≤ a`, then
`|∫ F dν - F z| ≤ ε + 2 B a / δ`: by Markov's inequality for the first moment
`W₁(δ_z, ν) = ∫ d(z, ·) dν`, the mass of `ν` outside `B(z, δ)` is at most `a / δ`. -/
theorem abs_integral_sub_le_of_wassersteinOnePrimal_dirac_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : ProbabilityMeasure X) (z : X) {F : X → ℝ} (hF : Measurable F) {B ε δ a : ℝ}
    (hB : ∀ y, |F y| ≤ B) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hFz : ∀ y, dist z y < δ → |F y - F z| ≤ ε)
    (hW : wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure ν ≤ ENNReal.ofReal a) :
    |∫ y, F y ∂(ν : Measure X) - F z| ≤ ε + 2 * B * (a / δ) := by
  set A : Set X := {y | δ ≤ dist z y} with hAdef
  have hAm : MeasurableSet A :=
    (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet
  have hε : 0 ≤ ε := by simpa using hFz z (by simpa using hδ)
  -- Markov's inequality for the first moment
  have hmark : (ν : Measure X) A ≤ ENNReal.ofReal (a / δ) := by
    have hsub : A ⊆ {y | ENNReal.ofReal δ ≤ edist z y} := fun y (hy : δ ≤ dist z y) =>
      show ENNReal.ofReal δ ≤ edist z y by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hy
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
      (measurable_edist_right (x := z)).aemeasurable (ENNReal.ofReal_pos.2 hδ).ne'
      ENNReal.ofReal_ne_top).trans ?_)
    rw [← wassersteinOnePrimal_dirac, ENNReal.ofReal_div_of_pos hδ]
    exact ENNReal.div_le_div_right hW _
  have hmark' : (ν : Measure X).real A ≤ a / δ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg ha hδ.le) hmark
  have hFi : Integrable F (ν : Measure X) :=
    Integrable.of_bound hF.aestronglyMeasurable B
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hB y)
  have hI2 : Integrable (fun y => 2 * B * A.indicator 1 y) (ν : Measure X) :=
    ((integrable_const (1 : ℝ)).indicator hAm).const_mul (2 * B)
  have hIi : Integrable (fun y => ε + 2 * B * A.indicator 1 y) (ν : Measure X) :=
    (integrable_const ε).add hI2
  have hpt : ∀ y, |F y - F z| ≤ ε + 2 * B * A.indicator 1 y := fun y => by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      have h1 := abs_sub (F y) (F z)
      linarith [hB y, hB z]
    · rw [indicator_of_notMem hy, mul_zero, add_zero]
      exact hFz y (not_le.1 hy)
  calc |∫ y, F y ∂(ν : Measure X) - F z|
      = |∫ y, (F y - F z) ∂(ν : Measure X)| := by
        rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ y, |F y - F z| ∂(ν : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ε + 2 * B * A.indicator 1 y) ∂(ν : Measure X) :=
        integral_mono (hFi.sub (integrable_const _)).abs hIi hpt
    _ = ε + 2 * B * (ν : Measure X).real A := by
        rw [integral_add (integrable_const _) hI2, integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_indicator_one hAm]
    _ ≤ ε + 2 * B * (a / δ) := by
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z)
        gcongr

end MeasureTheory.ProbabilityMeasure

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

namespace Realization

/-- **The restricted limit metrics converge in `C⁰` on compacts at a time of the window**: for an
open `U` of the limit domain and times `σ_k → w` of the window,
`g'_{σ_k}|U → g'_w|U` in the `C⁰` norm on every compact `K ⊆ U` (reference metric `L.metric`
restricted to `U`). The re-centred time `w - t(x_∞)` is interior to the window of the local flow
limit (`Realization.sub_time_mem_Ioo`), where the limit flow is uniformly continuous in time
(`LocalFlowLimit.exists_limit_dist_lt`); the restriction to `U` does not change the norms
(`metricDerivNormSupOn_restrictOpen`). -/
theorem metricCPConvergenceOn_limitMetric_restrictOpen (D : Realization P C J H L τ xInf xs)
    (U : TopologicalSpace.Opens L.domain) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) {σs : ℕ → ℝ}
    (hσs : Tendsto σs atTop (𝓝 w)) {K : Set U} (hK : IsCompact K) :
    MetricCPConvergenceOn K 0 (fun k => (D.limitMetric (σs k)).restrictOpen U)
      ((D.limitMetric w).restrictOpen U) ((L.metric.restrictOpen L.domain).restrictOpen U) := by
  intro ε hε
  have ha := D.sub_time_mem_Ioo hw
  set c := ((s + t) / 2 + (w - (xInf.time : ℝ))) / 2 with hc
  have hac : (s + t) / 2 < c := by linarith [ha.1]
  have hct : c < t := by linarith [ha.1, ha.2]
  obtain ⟨η, hη, hη'⟩ :=
    L.exists_limit_dist_lt hac hct (hK.image continuous_subtype_val) 0 hε
  have h₁ : 0 < min η (w - (xInf.time : ℝ) - c) := lt_min hη (by linarith [ha.1])
  have h₂ : 0 < min η (t - (w - (xInf.time : ℝ))) := lt_min hη (by linarith [ha.2])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hσs.eventually (Ioo_mem_nhds
    (show w - min η (w - (xInf.time : ℝ) - c) < w by linarith)
    (show w < w + min η (t - (w - (xInf.time : ℝ))) by linarith)))
  refine ⟨N, fun k hk => ?_⟩
  rw [metricDerivNormSupOn_restrictOpen]
  have hxk := hN k hk
  have m₁ := min_le_left η (w - (xInf.time : ℝ) - c)
  have m₂ := min_le_right η (w - (xInf.time : ℝ) - c)
  have m₃ := min_le_left η (t - (w - (xInf.time : ℝ)))
  have m₄ := min_le_right η (t - (w - (xInf.time : ℝ)))
  exact hη' (σs k - xInf.time) ⟨by linarith [hxk.1], by linarith [hxk.2]⟩ (w - xInf.time)
    ⟨by linarith, by linarith [ha.2]⟩ (by rw [abs_lt]; constructor <;> linarith [hxk.1, hxk.2])

end Realization

namespace KernelExtension

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **`φ_{∞,w}` on the carrier `M' = D.spaceOpens` is an open embedding** into the slice `X^∞_w`
(Claim 9.23.7(b), slice form, `KernelExtension.isOpenEmbedding_map`, composed with
`D.spaceOpens ≃ₜ D.space`). -/
theorem isOpenEmbedding_map_spaceOpens (X : KernelExtension Φ Cs) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) : IsOpenEmbedding fun y : D.spaceOpens => X.map w hw ⟨y.1, y.2⟩ :=
  (X.isOpenEmbedding_map hw).comp (Homeomorph.setCongr rfl).isOpenEmbedding

/-- **Claim 9.23.7(a) uniformly over a compact subset of the image** (the contradiction step of
the proof of Claim 9.23.8(a), made quantitative). Let `S ⊆ φ_{∞,t₀}(M')` be compact. There are
`η, δ > 0` such that every `x ∈ X^∞_t`, `t₀ ≤ t < t₀ + δ`, with `W₁(δ_z, ν_{x;t₀}) < η` for some
`z ∈ S` lies in `φ_{∞,t}(M')`. Each `z = φ_{∞,t₀}(p_z) ∈ S` has a radius `ρ_z` with
`P^*(φ_∞(p_z, t₀); ρ_z) ⊆ φ_∞(M' × I')` (`exists_parabolicBall_subset_image`); finitely many balls
`B(z, ρ_z/2)` cover `S`, and the monotonicity of kernel distances puts `x` in one of the parabolic
balls. -/
theorem exists_forall_mem_range_map_of_wassersteinOnePrimal_lt (X : KernelExtension Φ Cs)
    {t₀ : ℝ} (h₀ : t₀ ∈ Ioo D.lo D.hi) {S : Set ((P none).flow.Slice ⟨t₀, D.times_none h₀⟩)}
    (hS : IsCompact S) (hSr : S ⊆ range (X.map t₀ h₀)) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ t (ht : t ∈ Ioo D.lo D.hi) (h : t₀ ≤ t), t - t₀ < δ →
      ∀ x : (P none).flow.Slice ⟨t, D.times_none ht⟩, ∀ z ∈ S,
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          ((P none).flow.kernelProbability ⟨t₀, D.times_none h₀⟩ ⟨t, D.times_none ht⟩ h x) <
            ENNReal.ofReal η → x ∈ range (X.map t ht) := by
  -- a radius bound keeping the base times `t₀ - ρ²` in the window
  set c : ℝ≥0 := Real.toNNReal (min 1 ((t₀ - D.lo) / 2)) with hcdef
  have hlo : 0 < t₀ - D.lo := sub_pos.2 h₀.1
  have hc0 : 0 < c := Real.toNNReal_pos.2 (lt_min one_pos (by linarith))
  have hc1 : (c : ℝ) ≤ min 1 ((t₀ - D.lo) / 2) := by
    rw [hcdef, Real.coe_toNNReal _ (lt_min one_pos (by linarith)).le]
  choose p hp using fun z : S => hSr z.2
  choose r hr0 hr using fun z : S => X.exists_parabolicBall_subset_image (p z) h₀ one_pos
  set ρ : S → ℝ≥0 := fun z => min (r z) c with hρdef
  have hρ0 : ∀ z, 0 < ρ z := fun z => lt_min (hr0 z) hc0
  have hρc : ∀ z, (ρ z : ℝ) ≤ min 1 ((t₀ - D.lo) / 2) := fun z =>
    (NNReal.coe_le_coe.2 (min_le_right _ _)).trans hc1
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun z : S => Metric.ball z.1 ((ρ z : ℝ) / 2))
    (fun _ => Metric.isOpen_ball) fun z hz =>
      mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (by have := hρ0 ⟨z, hz⟩; positivity)⟩
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · refine ⟨1, 1, one_pos, one_pos, fun t ht h _ x z hz _ => ?_⟩
    have := hT hz
    simp [hTe] at this
  obtain ⟨i₀, -, hmin⟩ := T.exists_min_image (fun i => (ρ i : ℝ)) hTn
  set m : ℝ := (ρ i₀ : ℝ) with hmdef
  have hm : 0 < m := hρ0 i₀
  refine ⟨m / 2, m ^ 2, half_pos hm, pow_pos hm 2, fun t ht h hδ x z hz hW => ?_⟩
  obtain ⟨i, hiT, hzi⟩ : ∃ i ∈ T, z ∈ Metric.ball i.1 ((ρ i : ℝ) / 2) := by
    simpa only [mem_iUnion, exists_prop] using hT hz
  have hmi : m ≤ ρ i := hmin i hiT
  have hρi := hρ0 i
  have hρi1 := hρc i
  have hρ2 : ((ρ i ^ 2 : ℝ≥0) : ℝ) = (ρ i : ℝ) ^ 2 := NNReal.coe_pow _ 2
  have hρsq : (ρ i : ℝ) ^ 2 ≤ ρ i := by
    nlinarith [min_le_left 1 ((t₀ - D.lo) / 2)]
  -- the base time `t₀ - ρ_i²` lies in the window
  have hbw : t₀ - ((ρ i ^ 2 : ℝ≥0) : ℝ) ∈ Ioo D.lo D.hi := by
    rw [hρ2]
    constructor
    · nlinarith [min_le_right 1 ((t₀ - D.lo) / 2)]
    · nlinarith [h₀.2, sq_nonneg (ρ i : ℝ)]
  have hb : t₀ - ((ρ i ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times := D.times_none hbw
  -- the kernel of `x` at `t₀` is close to the Dirac mass at `i = φ_{∞,t₀}(p i)`
  have hWi : wassersteinOnePrimal (Measure.dirac i.1).toProbabilityMeasure
      ((P none).flow.kernelProbability ⟨t₀, D.times_none h₀⟩ ⟨t, D.times_none ht⟩ h x) <
        ENNReal.ofReal (ρ i) := by
    refine (wassersteinOnePrimal_triangle _ (Measure.dirac z).toProbabilityMeasure _).trans_lt ?_
    rw [wassersteinOnePrimal_dirac_dirac_of_borel]
    have hd : edist i.1 z <
        ENNReal.ofReal ((ρ i : ℝ) / 2) := by
      rw [edist_dist, dist_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hzi
    calc _ < ENNReal.ofReal ((ρ i : ℝ) / 2) + ENNReal.ofReal (m / 2) := ENNReal.add_lt_add hd hW
      _ = ENNReal.ofReal ((ρ i : ℝ) / 2 + m / 2) := (ENNReal.ofReal_add (by positivity)
          (by positivity)).symm
      _ ≤ ENNReal.ofReal (ρ i) := ENNReal.ofReal_le_ofReal (by linarith)
  -- so `x` lies in the parabolic ball `P^*(φ_∞(p i, t₀); ρ_i)`
  have hmem : (⟨⟨t, D.times_none ht⟩, x⟩ : (P none).flow.SpaceTime) ∈
      (P none).flow.parabolicBall (X.toSpaceTime (p i, ⟨t₀, h₀⟩)) (ρ i) hb := by
    have hsr : t₀ - ((ρ i ^ 2 : ℝ≥0) : ℝ) ≤ t₀ := sub_le_self _ (NNReal.coe_nonneg _)
    refine ⟨show t₀ - ((ρ i ^ 2 : ℝ≥0) : ℝ) ≤ t from hsr.trans h, ?_, ?_⟩
    · change t ≤ t₀ + ((ρ i ^ 2 : ℝ≥0) : ℝ)
      rw [hρ2]
      nlinarith
    · have hmono := (P none).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times
        ⟨t₀ - ((ρ i ^ 2 : ℝ≥0) : ℝ), hb⟩ ⟨t₀, D.times_none h₀⟩ ⟨t₀, D.times_none h₀⟩
        ⟨t, D.times_none ht⟩ hsr le_rfl h (X.map t₀ h₀ (p i)) x
      rw [(P none).flow.kernelProbability_self] at hmono
      rw [← hp i] at hWi
      exact hmono.trans_lt (hWi.trans_eq ENNReal.ofReal_coe_nnreal)
  obtain ⟨⟨q, ⟨w', hw'⟩⟩, -, hq⟩ := hr i (ρ i) hρi (min_le_left _ _) hb hmem
  have hww : w' = t := congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hq
  subst hww
  simp only [toSpaceTime, MetricFlow.SpaceTime.mk.injEq, heq_eq_eq, true_and] at hq
  exact ⟨q, hq⟩

/-- **The heat flow of a chart test function is uniformly close to its transport** (the core of
the proof of Claim 9.23.8(a)). Let `f` be continuous with compact support on `M'` and
`u = f ∘ φ_{∞,t₀}⁻¹`, extended by zero to `X^∞_{t₀}`. For every `ε > 0` there is `δ > 0` with
`|∫ u dν_{x;t₀} - (f ∘ φ_{∞,t}⁻¹)(x)| ≤ ε` for all `x ∈ X^∞_t`, `t₀ ≤ t < t₀ + δ`, where
`f ∘ φ_{∞,t}⁻¹` is extended by zero. In the image this is Claim 9.23.5(a) (`kernel_le`) with the
uniform continuity of `u`; off the image an `H`-centre `z` of `x` at `t₀` is `W₁`-close to
`ν_{x;t₀}`, so `u = 0` near `z` by `exists_forall_mem_range_map_of_wassersteinOnePrimal_lt`, and
the mass of `ν_{x;t₀}` away from `z` is small
(`abs_integral_sub_le_of_wassersteinOnePrimal_dirac_le`). -/
theorem exists_forall_abs_integral_kernel_sub_le (X : KernelExtension Φ Cs) {t₀ : ℝ}
    (h₀ : t₀ ∈ Ioo D.lo D.hi) {f : D.spaceOpens → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t (ht : t ∈ Ioo D.lo D.hi) (h : t₀ ≤ t), t - t₀ < δ →
      ∀ x : (P none).flow.Slice ⟨t, D.times_none ht⟩,
        |∫ z, Function.extend (fun p : D.spaceOpens => X.map t₀ h₀ ⟨p.1, p.2⟩) f 0 z
            ∂(P none).flow.kernel ⟨t₀, D.times_none h₀⟩ ⟨t, D.times_none ht⟩ h x -
          Function.extend (fun p : D.spaceOpens => X.map t ht ⟨p.1, p.2⟩) f 0 x| ≤ ε := by
  have hι₀ := X.isOpenEmbedding_map_spaceOpens h₀
  set F := Function.extend (fun p : D.spaceOpens => X.map t₀ h₀ ⟨p.1, p.2⟩) f 0 with hFdef
  have hFc : Continuous F := continuous_extend_zero_of_isOpenEmbedding hι₀ hf hfc
  have hFcs : HasCompactSupport F := hfc.extend_zero hι₀.continuous
  obtain ⟨B, hB⟩ := hFc.bounded_above_of_compact_support hFcs
  have hB' : ∀ z, |F z| ≤ B := fun z => by simpa only [Real.norm_eq_abs] using hB z
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' (X.map t₀ h₀ ⟨_, D.center_mem_space⟩))
  have hSr : tsupport F ⊆ range (X.map t₀ h₀) := fun z hz => by
    obtain ⟨p, -, rfl⟩ := hfc.tsupport_extend_zero_subset hι₀.continuous hz
    exact ⟨⟨p.1, p.2⟩, rfl⟩
  obtain ⟨η, δ₁, hη, hδ₁, hcap⟩ :=
    X.exists_forall_mem_range_map_of_wassersteinOnePrimal_lt h₀ hFcs hSr
  obtain ⟨δF, hδF, hFu⟩ :=
    Metric.uniformContinuous_iff.1 (hFcs.uniformContinuous_of_continuous hFc) (ε / 2)
      (half_pos hε)
  -- the size `κ` allowed for `|Cs| √(t - t₀)` and `√(H (t - t₀))`
  set κ : ℝ := min (η / 2) (min (ε * δF / (4 * B + 1)) (ε * η / (4 * B + 1))) with hκdef
  have hκ : 0 < κ := lt_min (half_pos hη) (lt_min (by positivity) (by positivity))
  set κ' : ℝ := κ / (|Cs| + Real.sqrt H + 1) with hκ'def
  have hden : 0 < |Cs| + Real.sqrt H + 1 := by positivity
  have hκ' : 0 < κ' := div_pos hκ hden
  have hκκ' : κ' * (|Cs| + Real.sqrt H + 1) = κ := div_mul_cancel₀ κ hden.ne'
  refine ⟨min δ₁ (κ' ^ 2), lt_min hδ₁ (pow_pos hκ' 2), fun t ht h hδ x => ?_⟩
  have hd0 : 0 ≤ t - t₀ := sub_nonneg.2 h
  have hsq : Real.sqrt (t - t₀) ≤ κ' := by
    rw [← Real.sqrt_sq hκ'.le]
    exact Real.sqrt_le_sqrt (hδ.trans_le (min_le_right _ _)).le
  have hsq0 := Real.sqrt_nonneg (t - t₀)
  have hCs : |Cs| * Real.sqrt (t - t₀) ≤ κ := by
    nlinarith [abs_nonneg Cs, Real.sqrt_nonneg (H : ℝ)]
  have hHs : Real.sqrt (H * (t - t₀)) ≤ κ := by
    rw [Real.sqrt_mul H.coe_nonneg]
    nlinarith [abs_nonneg Cs, Real.sqrt_nonneg (H : ℝ)]
  have hκ1 := min_le_left (η / 2) (min (ε * δF / (4 * B + 1)) (ε * η / (4 * B + 1)))
  have hκ2 := (min_le_right (η / 2) (min (ε * δF / (4 * B + 1)) (ε * η / (4 * B + 1)))).trans
    (min_le_left _ _)
  have hκ3 := (min_le_right (η / 2) (min (ε * δF / (4 * B + 1)) (ε * η / (4 * B + 1)))).trans
    (min_le_right _ _)
  have h4B : 0 < 4 * B + 1 := by positivity
  by_cases hx : ∃ p : D.spaceOpens, X.map t ht ⟨p.1, p.2⟩ = x
  · -- in the image: Claim 9.23.5(a) and the uniform continuity of `u`
    obtain ⟨p, rfl⟩ := hx
    rw [(X.isOpenEmbedding_map_spaceOpens ht).injective.extend_apply]
    have hFp : F (X.map t₀ h₀ ⟨p.1, p.2⟩) = f p := hι₀.injective.extend_apply f 0 p
    have hk : wassersteinOnePrimal (Measure.dirac (X.map t₀ h₀ ⟨p.1, p.2⟩)).toProbabilityMeasure
        ((P none).flow.kernelProbability ⟨t₀, D.times_none h₀⟩ ⟨t, D.times_none ht⟩ h
          (X.map t ht ⟨p.1, p.2⟩)) ≤ ENNReal.ofReal (|Cs| * Real.sqrt (t - t₀)) :=
      (X.kernel_le ⟨p.1, p.2⟩ t₀ h₀ t ht h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) hsq0))
    have key := abs_integral_sub_le_of_wassersteinOnePrimal_dirac_le _ _ hFc.measurable hB' hδF
      (by positivity) (fun z hz => by
        have := hFu hz
        rw [Real.dist_eq, abs_sub_comm] at this
        exact this.le) hk
    rw [hFp] at key
    refine key.trans ?_
    have h1 : |Cs| * Real.sqrt (t - t₀) / δF ≤ ε / (4 * B + 1) := by
      rw [div_le_div_iff₀ hδF h4B]
      nlinarith [le_div_iff₀ h4B |>.1 hκ2]
    have h2 : 2 * B * (ε / (4 * B + 1)) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ h4B two_pos]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * B)]
  · -- off the image: an `H`-centre of `x` at `t₀` and the capture lemma
    rw [Function.extend_apply' _ _ _ hx, Pi.zero_apply, sub_zero]
    obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter D.isHConcentrated_none
      ⟨t₀, D.times_none h₀⟩ ⟨t, D.times_none ht⟩ h x
    have hzW := (P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ h hz
    have hF0 : ∀ y, dist z y < η / 2 → F y = 0 := by
      intro y hy
      by_contra hFy
      refine hx ?_
      obtain ⟨q, hq⟩ := hcap t ht h (hδ.trans_le (min_le_left _ _)) x y
        (subset_tsupport F hFy) (by
          refine (wassersteinOnePrimal_triangle _ (Measure.dirac z).toProbabilityMeasure
            _).trans_lt ?_
          rw [wassersteinOnePrimal_dirac_dirac_of_borel]
          calc _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
                refine ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
                  hzW) ?_ (hzW.trans (ENNReal.ofReal_le_ofReal (hHs.trans hκ1)))
                rw [edist_dist, dist_comm]
                exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hη)).2 hy
            _ = ENNReal.ofReal η := by
                rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves])
      exact ⟨⟨q.1, q.2⟩, hq⟩
    have hFz : F z = 0 := hF0 z (by simpa using half_pos hη)
    have key := abs_integral_sub_le_of_wassersteinOnePrimal_dirac_le (ε := 0) _ _ hFc.measurable
      hB' (half_pos hη) (Real.sqrt_nonneg _) (fun y hy => by rw [hF0 y hy, hFz, sub_zero,
        abs_zero]) hzW
    rw [hFz, sub_zero] at key
    refine key.trans ?_
    have h1 : Real.sqrt (H * (t - t₀)) / (η / 2) ≤ 2 * ε / (4 * B + 1) := by
      rw [div_le_div_iff₀ (half_pos hη) h4B]
      nlinarith [le_div_iff₀ h4B |>.1 hκ3]
    have h2 : 2 * B * (2 * ε / (4 * B + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ h4B]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * B)]

/-- **S5, local form: Claim 9.23.8(a) at a time `t₀` from the times of `Q` after it.** Let `μ` be
a conjugate heat flow of `X^∞` over `J'` in the window, `t₀ ∈ J'`, `t₀ < t'` with
`[t₀, t'] ⊆ J'`, and `v` jointly continuous on `[t₀, t'] × M'`. If
`φ_{∞,t}^* μ_t = v_t dg'_t` at every `t ∈ Q ∩ (t₀, t')`, then also at `t₀`. Proof: Q2's density
identity (`comap_eq_withDensity_of_tendsto_integral`) along `t_k ∈ Q`, `t_k ↘ t₀`
(`LimitMap.exists_seq_right`, the density of `Q`); its vague-convergence input is
`∫ u dμ_{t₀} = ∫ ũ_{t_k} dμ_{t_k}` (reproduction) with
`exists_forall_abs_integral_kernel_sub_le`. Neither the conjugate heat equation nor `v ≥ 0` is
used. -/
theorem comap_eq_withDensity_of_forall_mem_Q_of_continuousOn (X : KernelExtension Φ Cs)
    (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi)
    (μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow)
    (v : ℝ → D.spaceOpens → ℝ) {t₀ t' : ℝ} (ht₀ : t₀ ∈ J') (ht' : t₀ < t')
    (hsub : Icc t₀ t' ⊆ J')
    (hvc : ContinuousOn (fun q : ℝ × D.spaceOpens => v q.1 q.2) (Icc t₀ t' ×ˢ univ))
    (hQ : ∀ (t : ℝ) (ht : t ∈ J'), t ∈ Φ.Q → t ∈ Ioo t₀ t' →
      Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
          (μ.probability ⟨t, ht⟩).toMeasure =
        (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
          ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
          fun y => ENNReal.ofReal (v t y)) :
    Measure.comap (fun y : D.spaceOpens => X.map t₀ (hJ ht₀) ⟨y.1, y.2⟩)
        (μ.probability ⟨t₀, ht₀⟩).toMeasure =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric t₀).restrictOpen D.spaceOpens)).withDensity
        fun y => ENNReal.ofReal (v t₀ y) := by
  have : BorelSpace D.spaceOpens := borelSpace_borelOf D.spaceOpens
  have : LocallyCompactSpace D.spaceOpens :=
    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have h₀ : t₀ ∈ Ioo D.lo D.hi := hJ ht₀
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right h₀ ht'
  have hσJ : ∀ k, σs k ∈ J' := fun k => hsub ⟨(hσ k).1.le, (hσ k).2.le⟩
  have hσI : ∀ k, σs k ∈ Icc t₀ t' := fun k => ⟨(hσ k).1.le, (hσ k).2.le⟩
  -- the densities: continuity and locally uniform convergence
  have hw : ∀ k, Continuous (v (σs k)) := fun k =>
    hvc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hσI k, mem_univ _⟩
  have hwlim : TendstoLocallyUniformly (fun k => v (σs k)) (v t₀) atTop := by
    refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK => ?_
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨V, hV, hVε⟩ := hK.mem_uniformity_of_prod (f := v)
      (hvc.mono (prod_mono subset_rfl (subset_univ K))) ⟨le_rfl, ht'.le⟩
      (Metric.dist_mem_uniformity hε)
    have hlim' : Tendsto σs atTop (𝓝[Icc t₀ t'] t₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hσI⟩
    filter_upwards [hlim' hV] with k hk x hx
    rw [dist_comm]
    exact hVε _ hk x hx
  have h1 : (μ.probability ⟨t₀, ht₀⟩).toMeasure univ < ⊤ := measure_lt_top _ _
  set ν₀ : Measure ((P none).flow.Slice ⟨t₀, D.times_none (hJ ht₀)⟩) :=
    (μ.probability ⟨t₀, ht₀⟩).toMeasure with hν₀
  have : IsFiniteMeasure ν₀ := ⟨h1⟩
  refine comap_eq_withDensity_of_tendsto_integral
    (hs := fun k => (D.limitMetric (σs k)).restrictOpen D.spaceOpens)
    (hRef := (L.metric.restrictOpen L.domain).restrictOpen D.spaceOpens)
    (fun K hK => D.metricCPConvergenceOn_limitMetric_restrictOpen D.spaceOpens h₀ hlim hK) hw
    hwlim (fun k (y : D.spaceOpens) => X.map (σs k) (hJ (hσJ k)) ⟨y.1, y.2⟩)
    (fun k => (μ.probability ⟨σs k, hσJ k⟩).toMeasure)
    (fun k => hQ (σs k) (hσJ k) (hσQ k) (hσ k)) (X.isOpenEmbedding_map_spaceOpens h₀) ν₀
    fun f hf hfc _ => ?_
  -- the vague convergence: duality and the uniform estimate
  set F := Function.extend (fun p : D.spaceOpens => X.map t₀ h₀ ⟨p.1, p.2⟩) f 0 with hFdef
  have hι₀ := X.isOpenEmbedding_map_spaceOpens h₀
  have hFc : Continuous F := continuous_extend_zero_of_isOpenEmbedding hι₀ hf hfc
  have hFcs : HasCompactSupport F := hfc.extend_zero hι₀.continuous
  obtain ⟨B, hB⟩ := hFc.bounded_above_of_compact_support hFcs
  rw [← integral_extend_zero_eq_integral_comap hι₀.measurableEmbedding, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := X.exists_forall_abs_integral_kernel_sub_le h₀ hf hfc (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨N, fun k hk => ?_⟩
  have hιk := X.isOpenEmbedding_map_spaceOpens (hJ (hσJ k))
  have htk : σs k - t₀ < δ := by
    have := hN k hk
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]
  set νk : Measure ((P none).flow.Slice ⟨σs k, D.times_none (hJ (hσJ k))⟩) :=
    (μ.probability ⟨σs k, hσJ k⟩).toMeasure with hνk
  have : IsFiniteMeasure νk := ⟨measure_lt_top (μ.probability ⟨σs k, hσJ k⟩).toMeasure univ⟩
  set κk := (P none).flow.kernel ⟨t₀, D.times_none h₀⟩ ⟨σs k, D.times_none (hJ (hσJ k))⟩
    (hσ k).1.le with hκk
  have hrep : ν₀ = κk ∘ₘ νk :=
    μ.reproduction ⟨t₀, ht₀⟩ ⟨σs k, hσJ k⟩ (hσ k).1.le
  have hFi : Integrable F (κk ∘ₘ νk) := by
    rw [← hrep]
    exact hFc.integrable_of_hasCompactSupport hFcs
  have hu : Integrable (fun x => ∫ z, F z ∂κk x) νk :=
    Integrable.of_bound hFc.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        simpa using norm_integral_le_of_norm_le_const (μ := κk x) (Eventually.of_forall hB))
  have hFk : Integrable (Function.extend
      (fun p : D.spaceOpens => X.map (σs k) (hJ (hσJ k)) ⟨p.1, p.2⟩) f 0) νk :=
    (continuous_extend_zero_of_isOpenEmbedding hιk hf hfc).integrable_of_hasCompactSupport
      (hfc.extend_zero hιk.continuous)
  rw [← integral_extend_zero_eq_integral_comap hιk.measurableEmbedding, hrep,
    Measure.integral_kernel_comp _ _ _ hFi, Real.dist_eq, ← integral_sub hFk hu]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have hb := norm_integral_le_of_norm_le_const (μ := νk) (C := ε / 2)
    (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hunif (σs k) (hJ (hσJ k)) (hσ k).1.le htk x)
  have hνk1 : νk.real univ = 1 := probReal_univ (μ := (μ.probability ⟨σs k, hσJ k⟩).toMeasure)
  rw [Real.norm_eq_abs, hνk1, mul_one] at hb
  exact hb

/-- **S5: Claim 9.23.8(a) from the times of `Q` to every time** (the scout's probe statement,
S-L6C `L6cProbe.lean` l.425, without its hypothesis `hv0 : v ≥ 0`, which is not used). For a
right-open order-connected `J'` in the window, a conjugate heat flow `μ` of `X^∞` over `J'`, and a
classical solution `v` of the conjugate heat equation of `g'` on every `[c, d] ⊆ J'` with
`φ_{∞,t}^* μ_t = v_t dg'_t` at the times of `Q ∩ J'`, the identity holds at every `t ∈ J'`. From
`comap_eq_withDensity_of_forall_mem_Q_of_continuousOn` with a later time of `J'` and the joint
continuity of `v` (`IsConjugateHeatOn.jointCont`). -/
theorem comap_eq_withDensity_of_forall_mem_Q (X : KernelExtension Φ Cs)
    (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi) (hJc : J'.OrdConnected)
    (hJr : ∀ s ∈ J', ∃ t ∈ J', s < t)
    (μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow)
    (v : ℝ → D.spaceOpens → ℝ)
    (hvpde : ∀ c ∈ J', ∀ d ∈ J', c ≤ d →
      IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v)
    (hQ : ∀ (t : ℝ) (ht : t ∈ J'), t ∈ Φ.Q →
      Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
          (μ.probability ⟨t, ht⟩).toMeasure =
        (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
          ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
          fun y => ENNReal.ofReal (v t y))
    (t : ℝ) (ht : t ∈ J') :
    Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
        (μ.probability ⟨t, ht⟩).toMeasure =
      (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
        ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
        fun y => ENNReal.ofReal (v t y) := by
  obtain ⟨t', ht', htt'⟩ := hJr t ht
  exact X.comap_eq_withDensity_of_forall_mem_Q_of_continuousOn J' hJ μ v ht htt'
    (hJc.out ht ht') (hvpde t ht t' ht' htt'.le).jointCont fun s hs hsQ _ => hQ s hs hsQ

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
