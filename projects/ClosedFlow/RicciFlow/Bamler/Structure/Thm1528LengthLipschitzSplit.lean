/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528NullConsequences

/-! # Theorem 15.28(c) at `Δ ≥ 4`: the Chen–Wang Lipschitz comparison, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(c), l.5019–5086.
The node is `Thm1528LengthLipschitzOfNullStatement` (`Thm1528NullConsequences.lean`): for
`t < 0`, every `d_{g_t}`-`1`-Lipschitz function on `ℛ_t` is `d_t`-`1`-Lipschitz on `ℛ_t`.

## Route (source)

Write `ū := u χ_{ℛ_t}` for a bounded `d_{g_t}`-`1`-Lipschitz `u` on `ℛ_t`.

* **(A) heat-difference bound** (the Claim, l.5034–5078, and `r → 0`, l.5080–5084): for
  `t < t* < 0` and `x', x'' ∈ X_{t*}`,
  `∫ ū dν_{x';t} - ∫ ū dν_{x'';t} ≤ d_{t*}(x', x'')`.
* **(B) future continuity at two points** (l.5086; Bamler II, Proposition 4.40): for
  `x', x'' ∈ ℛ_t` there are `t < t*_j < 0` and `x'_j, x''_j ∈ X_{t*_j}` with
  `ν_{x'_j;t} → δ_{x'}`, `ν_{x''_j;t} → δ_{x''}` in `W₁` and
  `d_{t*_j}(x'_j, x''_j) → d_t(x', x'')`.
* **(C) evaluation at a regular point** (l.5087): `W₁`-convergence of probability measures to
  `δ_{x'}` with `x' ∈ ℛ_t` gives `∫ ū dμ_j → u(x')`, since `ū` is bounded, Borel and continuous
  at `x'` (`ℛ_t` is open and `d_{g_t}` is locally controlled by the charts).

The glue `thm1528LengthLipschitzOfNull_of_children` truncates `u` to `[-K, K]` with
`K = |u(x')| + |u(x'')|` (the truncation is still `d_{g_t}`-`1`-Lipschitz and agrees with `u`
at `x', x''`) and passes to the limit in (A) along the sequences of (B), using (C).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The function `u χ_{ℛ_t}` on `X_t`: `u` on the regular part of the slice, `0` off it. -/
def thm1528RegularSliceIndicator {I : Set ℝ} (F : MetricFlow.{u} I) (t : I)
    (f : F.Slice t → ℝ) : F.Slice t → ℝ :=
  Set.indicator {y : F.Slice t | (⟨t, y⟩ : F.SpaceTime) ∈ F.regularPart} f

variable (E) in
/-- **Child (A): the heat-difference bound** (Bamler III, the Claim of the proof of Theorem
15.28(c), l.5034–5078, then `r → 0`, l.5080–5084; about 300–500 lines). In the setting of
Theorem 15.28 with `Δ ≥ 4` and (b) at every time: for `t < 0`, a function `f` that is bounded
by `K` on `ℛ_t` and `d_{g_t}`-`1`-Lipschitz on `ℛ_t`, and `t < s < 0`, the heat flow of
`f χ_{ℛ_t}` is `1`-Lipschitz on `X_s`.

*Why true:* the source proves it for almost every `s ∈ (t, 0)` by cutting off with `η_r`
(Lemma 15.27(b): `∫ (|∇u_r| - 1)₊ ≤ C r⁻¹ |{0 < r̃ ≤ 2r} ∩ P*| ≤ C r^{.5}` for `Δ ≥ 4`),
transplanting `u_r` to the rows, `□|∇u*| ≤ 0` with the Bamler I Gaussian bound along
time-`s` geodesics, and letting `i → ∞`, then `r → 0`; `ν_{·;t}(X_t \ ℛ_t) = 0` by (b). For
the remaining `s`, pick an admissible `s' ∈ (t, s)`: by reproduction the left side is the
difference of the integrals of the `d_{s'}`-`1`-Lipschitz function `∫ ū dν_{·;t}` against
`ν_{x';s'}`, `ν_{x'';s'}`, hence at most `d_{W₁}(ν_{x';s'}, ν_{x'';s'}) ≤ d_s(x', x'')`. -/
def Thm1528HeatDifferenceBoundStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∀ (s : R.times) (hts : t < s), (s : ℝ) < 0 → ∀ y' y'' : R.flow.Slice s,
          (∫ z, thm1528RegularSliceIndicator R.flow t f z ∂(R.flow.kernel t s hts.le y')) -
            ∫ z, thm1528RegularSliceIndicator R.flow t f z ∂(R.flow.kernel t s hts.le y'') ≤
            dist y' y''

variable (E) in
/-- **Child (B): future continuity at two regular points** (Bamler III l.5086, citing Bamler II,
Proposition 4.40, `Prop_fut_cont_two_points_approx`; about 150–250 lines). In the setting of
Theorem 15.28: for `t < 0` and `x', x'' ∈ ℛ_t` there are times `t < t*_j < 0` and points
`x'_j, x''_j ∈ X_{t*_j}` with `d_{W₁}(δ_{x'}, ν_{x'_j;t}) = ∫ d_t(·, x') dν_{x'_j;t} → 0`, the
same at `x''`, and `d_{t*_j}(x'_j, x''_j) → d_t(x', x'')`.

*Why true:* `R.flow` is future continuous (`IsLimitRowSlabLimit`) and `H_n`-concentrated (the
compactness bounds); take `t*_j = t + 2^{-j}(-t)/2 ↘ t` and apply Proposition 4.40, whose points
need only lie in `supp X_t`, which contains `ℛ_t` (the conjugate kernels have positive smooth
densities there, Bamler II, Theorem 9.12; check this inclusion for `R.flow` first). -/
def Thm1528FutureTwoPointStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t : R.times), (t : ℝ) < 0 → ∀ (p q : R.flow.Slice t),
        (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        ∃ (τ : ℕ → R.times) (hτ : ∀ j, t < τ j), (∀ j, (τ j : ℝ) < 0) ∧
          ∃ (y' y'' : ∀ j, R.flow.Slice (τ j)),
            Tendsto (fun j => ∫⁻ z, edist z p ∂(R.flow.kernel t (τ j) (hτ j).le (y' j)))
              atTop (𝓝 0) ∧
            Tendsto (fun j => ∫⁻ z, edist z q ∂(R.flow.kernel t (τ j) (hτ j).le (y'' j)))
              atTop (𝓝 0) ∧
            Tendsto (fun j => dist (y' j) (y'' j)) atTop (𝓝 (dist p q))

variable (E) in
/-- **Child (C): evaluation at a regular point** (Bamler III l.5087, "combining this with
(15.39)"; about 80–150 lines). In the setting of Theorem 15.28: for `t < 0`, `f` bounded by `K`
and `d_{g_t}`-`1`-Lipschitz on `ℛ_t`, `x' ∈ ℛ_t`, and probability measures `μ_j` on `X_t` with
`∫ d_t(·, x') dμ_j → 0`, the integrals of `f χ_{ℛ_t}` converge to `f(x')`.

*Why true:* `ℛ_t` is open in `X_t` and, in a regular chart around `x'`, `d_{g_t}(x', ·)` is at
most a constant times the chart distance, so `f χ_{ℛ_t}` is Borel (continuous on the open set
`ℛ_t`, `0` off it) and continuous at `x'`; with `|f χ_{ℛ_t}| ≤ K`, Markov's inequality
`μ_j(X_t \ B(x', δ)) ≤ δ⁻¹ ∫ d_t(·, x') dμ_j → 0` gives the limit. -/
def Thm1528RegularEvaluationStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∀ (p : R.flow.Slice t), (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
        ∀ (μ : ℕ → Measure (R.flow.Slice t)), (∀ j, IsProbabilityMeasure (μ j)) →
          Tendsto (fun j => ∫⁻ z, edist z p ∂(μ j)) atTop (𝓝 0) →
          Tendsto (fun j => ∫ z, thm1528RegularSliceIndicator R.flow t f z ∂(μ j)) atTop
            (𝓝 (f p))

/-- The clamp `max (min x K) (-K)` is monotone and `1`-Lipschitz:
its increments are at most `(x - y)₊`. -/
theorem clamp_sub_clamp_le_ofReal (K x y : ℝ) :
    ENNReal.ofReal (max (min x K) (-K) - max (min y K) (-K)) ≤ ENNReal.ofReal (x - y) := by
  have key : max (min x K) (-K) - max (min y K) (-K) ≤ max (x - y) 0 := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rcases le_total 0 (x - y) with h | h
  · rw [max_eq_left h] at key
    exact ENNReal.ofReal_le_ofReal key
  · rw [max_eq_right h] at key
    rw [ENNReal.ofReal_of_nonpos key]
    exact zero_le

/-- The clamp to `[-K, K]` fixes `x` when `|x| ≤ K`. -/
theorem clamp_eq_self_of_abs_le {K x : ℝ} (h : |x| ≤ K) : max (min x K) (-K) = x := by
  rw [min_eq_left ((le_abs_self x).trans h)]
  exact max_eq_left (neg_le.1 ((neg_le_abs x).trans h))

/-- The clamp to `[-K, K]` lies in `[-K, K]` when `0 ≤ K`. -/
theorem abs_clamp_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |max (min x K) (-K)| ≤ K :=
  abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- **Theorem 15.28(c), the Lipschitz comparison, over children (A), (B), (C).** Truncate `f` to
`[-K, K]` with `K = |f x'| + |f x''|`, take the sequences of (B), evaluate the limits of the
heat flows with (C), and pass to the limit in the bound (A). -/
theorem thm1528LengthLipschitzOfNull_of_children {n Δ : ℕ}
    (hA : Thm1528HeatDifferenceBoundStatement.{u} E n Δ)
    (hB : Thm1528FutureTwoPointStatement.{u} E n Δ)
    (hC : Thm1528RegularEvaluationStatement.{u} E n Δ) :
    Thm1528LengthLipschitzOfNullStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f hf p q hp hq
  set K : ℝ := |f p| + |f q| with hKdef
  have hK0 : 0 ≤ K := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let g : R.flow.Slice t → ℝ := fun y => max (min (f y) K) (-K)
  have hgp : g p = f p :=
    clamp_eq_self_of_abs_le (le_add_of_nonneg_right (abs_nonneg _))
  have hgq : g q = f q :=
    clamp_eq_self_of_abs_le (le_add_of_nonneg_left (abs_nonneg _))
  have hgb : ∀ y : R.flow.Slice t, (⟨t, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      |g y| ≤ K := fun y _ => abs_clamp_le hK0 (f y)
  have hgl : ∀ (y z : R.flow.Slice t) (hy : (⟨t, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
      (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
      ENNReal.ofReal (g y - g z) ≤
        (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, y⟩, hy⟩ ⟨⟨t, z⟩, hz⟩ :=
    fun y z hy hz => (clamp_sub_clamp_le_ofReal K (f y) (f z)).trans (hf y z hy hz)
  obtain ⟨τ, hτ, hτ0, y', y'', h1, h2, h3⟩ :=
    hB hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS t ht p q hp hq
  have hc1 := hC hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht g K hgb hgl p hp
    (fun j => R.flow.kernel t (τ j) (hτ j).le (y' j)) (fun _ => inferInstance) h1
  have hc2 := hC hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht g K hgb hgl q hq
    (fun j => R.flow.kernel t (τ j) (hτ j).le (y'' j)) (fun _ => inferInstance) h2
  have hbd := fun j => hA hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht g K hgb hgl
    (τ j) (hτ j) (hτ0 j) (y' j) (y'' j)
  have hlimle := le_of_tendsto_of_tendsto' (hc1.sub hc2) h3 hbd
  rwa [hgp, hgq] at hlimle

/-! ## Child (C) over a regularity child and a proved evaluation lemma -/

/-- **Evaluation against `W₁`-convergence to a point mass.** On a Borel metric space, if
probability measures `μ_j` satisfy `∫ d(·, p) dμ_j → 0`, then `∫ F dμ_j → F p` for every bounded
measurable `F` continuous at `p`. Pointwise `|F - F p| ≤ ε/2 + (2K/δ) d(·, p)`. -/
theorem tendsto_integral_of_lintegral_edist_tendsto_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (F : X → ℝ) (hFm : Measurable F) {K : ℝ}
    (hK : ∀ z, |F z| ≤ K) {p : X} (hFc : ContinuousAt F p) (μ : ℕ → Measure X)
    (hμp : ∀ j, IsProbabilityMeasure (μ j))
    (hμ : Tendsto (fun j => ∫⁻ z, edist z p ∂(μ j)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, F z ∂(μ j)) atTop (𝓝 (F p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hFc (ε / 2) (by positivity)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK p)
  set c : ℝ := 2 * K / δ with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ z, |F z - F p| ≤ ε / 2 + c * dist z p := by
    intro z
    have hcd : 0 ≤ c * dist z p := mul_nonneg hc0 dist_nonneg
    by_cases hz : dist z p < δ
    · have h := hδF hz
      rw [Real.dist_eq] at h
      linarith
    · have hz' : δ ≤ dist z p := not_lt.1 hz
      have h1 : |F z - F p| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [hK z, hK p])
      have h2 : 2 * K ≤ c * dist z p := by
        rw [hc, div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hz' (by positivity)
      linarith
  have hη : 0 < ε / (2 * (c + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hμ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη)))
  refine ⟨N, fun j hj => ?_⟩
  have hfin := hN j hj
  have hdm : AEStronglyMeasurable (fun z => dist z p) (μ j) :=
    (continuous_id.dist continuous_const).aestronglyMeasurable
  have hint : Integrable (fun z => dist z p) (μ j) := by
    refine ⟨hdm, ?_⟩
    simp only [HasFiniteIntegral, Real.enorm_eq_ofReal dist_nonneg, ← edist_dist]
    exact hfin.trans ENNReal.ofReal_lt_top
  have hFint : Integrable F (μ j) :=
    (integrable_const K).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hK z)
  have hval : ∫ z, dist z p ∂(μ j) < ε / (2 * (c + 1)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => dist_nonneg) hdm]
    simp only [← edist_dist]
    exact ENNReal.toReal_lt_of_lt_ofReal hfin
  have hcη : c * (ε / (2 * (c + 1))) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc dist (∫ z, F z ∂(μ j)) (F p) = |∫ z, (F z - F p) ∂(μ j)| := by
        rw [Real.dist_eq, integral_sub hFint (integrable_const _), integral_const]
        simp
    _ ≤ ∫ z, |F z - F p| ∂(μ j) := abs_integral_le_integral_abs
    _ ≤ ∫ z, (ε / 2 + c * dist z p) ∂(μ j) :=
        integral_mono (hFint.sub (integrable_const _)).abs
          ((integrable_const _).add (hint.const_mul c)) hpt
    _ = ε / 2 + c * ∫ z, dist z p ∂(μ j) := by
        rw [integral_add (integrable_const _) (hint.const_mul c), integral_const,
          integral_const_mul]
        simp
    _ < ε := by
        have := mul_le_mul_of_nonneg_left hval.le hc0
        linarith

variable (E) in
/-- **Child (C1): regularity of `f χ_{ℛ_t}`** (Bamler III l.5087, implicit; about 80–150 lines).
In the setting of Theorem 15.28: for `t < 0` and `f` that is `d_{g_t}`-`1`-Lipschitz on `ℛ_t`,
the function `f χ_{ℛ_t}` on `X_t` is Borel measurable and continuous (for `d_t`) at every point
of `ℛ_t`.

*Why true:* `ℛ_t` is open in `X_t` (Bamler II, Definitions 9.11 and 9.13: a regular chart is a
homeomorphism onto an open set; check this against the fields of `RegularChart`), and on a
chart around `x' ∈ ℛ_t` the function `d_{g_t}(x', ·)` is at most a constant times the chart
distance (straight segments in the chart), so `f` is `d_t`-continuous at `x'` and agrees with
`f χ_{ℛ_t}` near it. Measurability: continuous on the open set `ℛ_t`, `0` on its closed
complement. -/
def Thm1528RegularIndicatorRegularityStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ f : R.flow.Slice t → ℝ,
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        Measurable (thm1528RegularSliceIndicator R.flow t f) ∧
          ∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            ContinuousAt (thm1528RegularSliceIndicator R.flow t f) p

/-- **Child (C) from (C1)** and `tendsto_integral_of_lintegral_edist_tendsto_zero`. -/
theorem thm1528RegularEvaluation_of_regularity {n Δ : ℕ}
    (hC1 : Thm1528RegularIndicatorRegularityStatement.{u} E n Δ) :
    Thm1528RegularEvaluationStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hf p hp μ hμp hμ
  obtain ⟨hm, hcont⟩ := hC1 hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f hf
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hfK p hp)
  have hFp : thm1528RegularSliceIndicator R.flow t f p = f p :=
    Set.indicator_of_mem (s := {y : R.flow.Slice t | (⟨t, y⟩ : R.flow.SpaceTime) ∈
      R.flow.regularPart}) hp f
  have hbd : ∀ z, |thm1528RegularSliceIndicator R.flow t f z| ≤ K := by
    intro z
    by_cases hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
    · rw [thm1528RegularSliceIndicator, Set.indicator_of_mem (s := {y : R.flow.Slice t |
        (⟨t, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}) hz f]
      exact hfK z hz
    · rw [thm1528RegularSliceIndicator, Set.indicator_of_notMem (s := {y : R.flow.Slice t |
        (⟨t, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}) hz f, abs_zero]
      exact hK0
  have h := tendsto_integral_of_lintegral_edist_tendsto_zero _ hm hbd (hcont p hp) μ hμp hμ
  rwa [hFp] at h

/-- **Theorem 15.28(c), the Lipschitz comparison, over children (A), (B), (C1).** -/
theorem thm1528LengthLipschitzOfNull_of_children' {n Δ : ℕ}
    (hA : Thm1528HeatDifferenceBoundStatement.{u} E n Δ)
    (hB : Thm1528FutureTwoPointStatement.{u} E n Δ)
    (hC1 : Thm1528RegularIndicatorRegularityStatement.{u} E n Δ) :
    Thm1528LengthLipschitzOfNullStatement.{u} E n Δ :=
  thm1528LengthLipschitzOfNull_of_children hA hB (thm1528RegularEvaluation_of_regularity hC1)

end RicciFlow.Bamler.Structure
