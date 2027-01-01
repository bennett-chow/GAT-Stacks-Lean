/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapKernel
import RicciFlow.Bamler.MetricFlow.SupportApproximation
import RicciFlow.Bamler.MetricFlow.KernelTimeTransfer

/-!
# Claim 9.23.5: the limit maps `φ_{∞,t}` at every time of the window

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.5 (`Cl_extend_chi`, arXiv v2 `synthflow31-arxiv-2.tex`,
l.5711–5843): the limit maps `(φ_{∞,t})_{t ∈ Q}` of Claim 9.23.3 extend by a unique family
`(φ_{∞,t} : M' → X^∞_t)_{t ∈ I' \ Q}` such that, after possibly adjusting `C^*`,

* (a) `d_{W₁}^{X^∞_{t₁}}(δ_{φ_{∞,t₁}(y)}, ν^∞_{φ_{∞,t₂}(y); t₁}) ≤ C^* √(t₂ - t₁)` for `y ∈ M'`
  and all `t₁ ≤ t₂` in `I'`;
* (b) Claim 9.23.4(g) holds for all `t₁ ≤ t₂` in `I'`: if `φ_{∞,t₁}(y'_1)` is an `H`-center of
  `y₂ ∈ X^∞_{t₂}` and `B_{g'_{t₁}}(y'_1, C^* √(t₂ - t₁)) ⊂ M'` is relatively compact, then
  `y₂ = φ_{∞,t₂}(y'_2)` with `d_{g'_{t₂}}(y'_1, y'_2) ≤ C^* √(t₂ - t₁)`;
* (c) `x_∞ = φ_{∞,t(x_∞)}(x')`.

Everything takes place in `X^∞`. The data are a realization `D` (`Lemma923Map.Realization`,
checkpoint CP-1a), its limit maps `Φ : LimitMap D` on the countable dense set `Q` of good times
(Claim 9.23.3, checkpoint CP-2) and Claim 9.23.4(e)–(g) on `Q` (checkpoint CP-3).

## Corrected statements

* The domain is that of `LimitMap`: `I'` is the window `(lo, hi)` of `D` (all of it; no
  subwindow is needed), `M'` is `D.space`, `g'_t` is `D.limitMetric t`, `x'` is the centre of the
  limit domain.
* (b) is stated for `t₂ - t₁ < δ`, with one `δ > 0` and one `C^*` for all times of the window and
  all points of `M'`, as Claim 9.23.4(g) in CP-3, and in the **existential** form `∃ p₂,
  φ_{∞,t₂}(p₂) = y₂ ∧ d_{g'_{t₂}}(p₁, p₂) ≤ C^* √(t₂ - t₁)`. The printed "every preimage" form
  follows only where `φ_{∞,t₂}` is injective: at the times of `Q` (`LimitMap.isEmbedding`) and at
  every window time after Claim 9.23.6 (`KernelExtension.injective_map`, L6). "Relatively compact in
  `M'`" is read as: the closure of the ball is compact and lies in `D.space`.
* (a) is the structure `KernelExtension Φ Cs`; `Extension Φ Cs δ` adds (b) and (c). The
  constant of `LimitMap.exists_extension` is the larger of those of (a) and (b).
* Uniqueness (`KernelExtension.map_unique`, `Extension.map_unique`) follows from (a) alone, for
  any two constants.

## Proofs, and where they differ from the paper

* Construction (as in the paper): for `t` in the window and `y ∈ M'` the kernels
  `ν^∞_{φ_{∞,t'}(y); t}`, `t' ∈ Q`, `t' ↘ t`, are `W₁`-Cauchy by Claim 9.23.4(e); `H`-centers of
  `φ_{∞,t'}(y)` at `t` form a Cauchy sequence in the complete slice `X^∞_t`, and its limit is the
  Dirac limit (`MetricFlow.exists_wassersteinOnePrimal_dirac_kernel_le_of_le_add`).
* (a): as in the paper, letting `t'' ↘ t₂` in `Q`.
* The extended maps are `1`-Lipschitz for `d_{g'_t}` at every time (`KernelExtension.edist_le`),
  by (a), the contraction of conjugate heat kernels and the upper semicontinuity in time of the
  limit distances.
* (b), case `t₁ ∈ Q` (`KernelExtension.exists_map_eq_of_isHCenter_of_mem`, for `H'`-centers with
  any `H' ≥ H`). The paper applies Claim 9.23.4(g) to `H`-centers `y^*_{1,j}` of the approximants
  `y^*_{2,j}` of `y₂` (Proposition 3.34(f)); these are not known to lie in `φ_{∞,t₁}(M')`. Here
  `φ_{∞,t₁}(y'_1)` itself is an `H''`-center of `y^*_{2,j}`, `H'' = (3 √H' + 1)²`
  (`MetricFlow.isHCenter_of_wassersteinOnePrimal_le`), and Claim 9.23.4(g) is applied for
  `H''`-centers (`LimitMap.exists_map_eq_of_isHCenter_of_le`, through `Realization.mono`). The
  preimages stay in a compact set by the one-sided comparison of `d_{g'_{t₂}}` with `d_{g'_{t₁}}`
  of CP-3, extended to later times outside `Q` (`LimitMap.exists_riemannianEDistOf_le_of_lt`);
  the distance bound passes to the limit by the convergence `g'_{t'} → g'_{t₂}` as quadratic forms
  on compacts (`Realization.eventually_limitMetric_quadratic_bounds`); the cluster point is a
  preimage of `y₂` by `KernelExtension.map_eq_of_tendsto`.
* (b), general case (`KernelExtension.exists_map_eq_of_isHCenter`, and for `H'`-centers
  `KernelExtension.exists_map_eq_of_isHCenter_of_le`): `t₁` is approximated from
  below by `t' ∈ Q` as in the paper, but `φ_{∞,t'}(y'_1)` itself is an `H₂`-center of `y₂`,
  `H₂ = (3 √H + 1)²`, by (a); no `H`-center of `y₂` at `t'` and no metric equivalence of
  `g'_{t'}` and `g'_{t₂}` with a uniform constant is used, only the lower semicontinuity in time of
  the limit distances inside a compact ball
  (`Realization.eventually_riemannianEDistOf_limitMetric_le`).
* (c) (`KernelExtension.map_center`): the paper uses that an `H`-center of `x_∞` at `t ∈ Q` lies
  in `φ_{∞,t}(M')`, and that `φ_{∞,t(x_∞)}` is injective (both are only established later, in
  Claims 9.23.6 and 9.23.7). Here `φ_{∞,t}(x')` itself is an `H₄`-center of `x_∞`,
  `H₄ = (C^* + 2 √H)²`, by Claim 9.23.4(f); (b) from the time `t ∈ Q` gives
  `x_∞ = φ_{∞,t(x_∞)}(x'')` with `d_{g'_{t(x_∞)}}(x', x'') ≤ C √(t(x_∞) - t)`, and the `1`-Lipschitz
  bound replaces injectivity.
* No constant chosen per time is used: the short-range isometry `LimitMap.isometry_short` (whose
  `δ` depends on the time) is not used. All constants come from Claim 9.23.4(e)–(g) and from the
  one-sided comparison of CP-3, which are uniform over the window; the continuity in time of the
  limit flow (`LocalFlowLimit.exists_limit_dist_lt`) enters only through limits at a fixed time.

## Labels

(a), (b), (c) and uniqueness are **C** because of the corrected domain and, for (b), short time and
the existential form; the chart forms of Proposition 9.16 they use are **P** (IC-55, IC-64). The
statements quantify over `Φ : LimitMap D`, which exists under the mass hypothesis
`Realization.MassPos` (`Realization.exists_limitMap`, **C on `MassPos`**). Given `Φ`, nothing here
uses `MassPos`, `n ≠ 0` or a new hypothesis. The auxiliary results are **P**.

## Main definitions

* `Lemma923Map.KernelExtension Φ Cs`: maps `φ_{∞,t}` at every time of the window, extending the
  limit maps on `Q`, with the kernel bound (a).
* `Lemma923Map.Extension Φ Cs δ`: **Claim 9.23.5**, (a), (b) and (c).
* `Lemma923Map.Realization.mono`, `Lemma923Map.LimitMap.mono`: a realization and its limit maps,
  for a larger concentration constant.

## Main results

* `MetricFlow.exists_wassersteinOnePrimal_dirac_kernel_le_of_le_add`: Dirac limits of `W₁`-Cauchy
  backward kernels in an `H`-concentrated flow.
* `MetricFlow.isHCenter_of_wassersteinOnePrimal_le`: transport of `H`-centers to a later point.
* `SmoothConvergence.Setting.mono`: the standing assumptions are monotone in `H`.
* `Realization.eventually_limitMetric_quadratic_bounds`,
  `Realization.eventually_riemannianEDistOf_limitMetric_lt`,
  `Realization.eventually_riemannianEDistOf_limitMetric_le`: continuity in time of the limit
  metrics at a time of the window.
* `LimitMap.exists_map_eq_of_isHCenter_of_le`: Claim 9.23.4(g) for `H'`-centers, `H' ≥ H`.
* `LimitMap.exists_riemannianEDistOf_le_of_lt`: CP-3's one-sided comparison at later times.
* `LimitMap.exists_kernelExtension`: **Claim 9.23.5(a)**.
* `KernelExtension.edist_le`, `KernelExtension.continuous_map`: the extended maps are
  `1`-Lipschitz and continuous.
* `KernelExtension.exists_map_eq_of_isHCenter`: **Claim 9.23.5(b)**;
  `KernelExtension.exists_map_eq_of_isHCenter_of_le`: the same for `H'`-centers, `H' ≥ H`.
* `KernelExtension.map_center`: **Claim 9.23.5(c)**.
* `LimitMap.exists_extension`: **Claim 9.23.5**.
* `KernelExtension.map_unique`, `Extension.map_unique`: **uniqueness** in Claim 9.23.5.

## Named constants (R-AIR / L7-W UC-E)

The constants of (a) and (b) are explicit functions of the named universal constants of
Proposition 9.16 (`kspeedConst`, `centreConsts`, `Lemma923MapKernel`), of `H` and of `ρ₀`; the
statements above hide them behind `∃`. The following expose them for a realization `D` with
`Realization.KernelSpeedLE D Ca`, `Ca > 0` (by `Realization.kernelSpeedLE_kspeedConst`, for
instance `Ca = kspeedConst H A'` with `A' ≥ 4 (hi - lo)/ρ₀²`). Each theorem above that has a
constant is now a corollary of its named-constant form, with unchanged statement. The
named-constant forms of Claims 9.23.4(g), 9.23.5(a) and 9.23.5(b) (`…_of_kernelSpeedLE`,
including `LimitMap.nonempty_kernelExtension_of_kernelSpeedLE` for (a)) are **C given
`KernelSpeedLE D Ca`**, on the grounds of the claims they restate (corrected domain; short time),
on `MassPos` through `Φ`; `LimitMap.nonempty_kernelExtension_kspeedConst` (Claim 9.23.5(a) with
`Cs = kspeedConst H A'`) is **C** on the same grounds, on `MassPos` through `Φ`; the constants and
their `_pos` lemmas are **P**; the labels above are unchanged (R-AIR15 F1). Their universe occurs
only in their values: write `extensionCentreConst.{u}` and so on (R-AIR15 A5).

* `extensionCentreConstOfMem`, `extensionCentreTimeOfMem`: `C₁ = 16 Ca + 16 Cg + 1` and
  `δ₁ = min (δg / 2) ((ρ₀ / (2 (4 Ca + 4 Cg + 1)))²)`, with `Cg`, `δg` the constants of
  Claim 9.23.4(g) (`limitCentreConst`, `limitCentreTime`) for `H'' = centreStepH H`.
* `extensionCentreConst`, `extensionCentreTime`: `C₂ = 2 C₁ + 1` and `δ₂ = δ₁`, for
  `H₂ = centreStepH H`, the constants of Claim 9.23.5(b).
* `LimitMap.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`: Claim 9.23.4(g) for `H'`-centers
  with `limitCentreConst H' Ca`, `limitCentreTime H' Ca ρ₀`.
* `LimitMap.riemannianEDistOf_le_of_lt_of_kernelSpeedLE`: CP-3's one-sided comparison at later
  times with the constant `Ca`.
* `LimitMap.nonempty_kernelExtension_of_kernelSpeedLE`,
  `LimitMap.nonempty_kernelExtension_kspeedConst`: **Claim 9.23.5(a)** with `Cs = Ca`, and with
  `Cs = kspeedConst H A'`.
* `KernelExtension.exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE`: (b) from a time of `Q`
  with `C₁`, `δ₁`.
* `KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`: **Claim 9.23.5(b)** for
  `H'`-centers with `C₂ = extensionCentreConst H' Ca` and `δ₂ = extensionCentreTime H' Ca ρ₀`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **Dirac limits of backward kernels** (proof of Claim 9.23.5, l.5726–5733): in an
`H`-concentrated metric flow, let points `x a` at times `τ a ≥ s` approach the time `s` along a
countably generated filter, with `d_{W₁}(ν_{x a; s}, ν_{x b; s}) ≤ f a + f b` for some `f → 0`.
Then the kernels converge to a Dirac mass: there is `z ∈ F_s` with
`d_{W₁}(δ_z, ν_{x a; s}) ≤ f a` for every `a`. The point `z` is the limit, in the complete slice
`F_s`, of `H`-centers of the `x a` at `s`. -/
theorem exists_wassersteinOnePrimal_dirac_kernel_le_of_le_add (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (s : I) {α : Type*} {l : Filter α} [l.NeBot]
    [l.IsCountablyGenerated] (τ : α → I) (hτ : ∀ a, s ≤ τ a)
    (hτl : Tendsto (fun a => (τ a : ℝ)) l (𝓝 (s : ℝ))) (x : ∀ a, F.Slice (τ a))
    {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (hx : ∀ a b, wassersteinOnePrimal (F.kernelProbability s (τ a) (hτ a) (x a))
      (F.kernelProbability s (τ b) (hτ b) (x b)) ≤ f a + f b) :
    ∃ z : F.Slice s, ∀ a, wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
      (F.kernelProbability s (τ a) (hτ a) (x a)) ≤ f a := by
  obtain ⟨a, ha⟩ := l.exists_seq_tendsto
  choose c hc using fun n => F.exists_isHCenter hF s (τ (a n)) (hτ (a n)) (x (a n))
  -- the variance part tends to zero
  set h : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((τ (a n) : ℝ) - s)))
    with hdef
  have hh : Tendsto h atTop (𝓝 0) := by
    have hdt : Tendsto (fun n => (τ (a n) : ℝ) - s) atTop (𝓝 ((s : ℝ) - s)) :=
      (hτl.comp ha).sub_const _
    have hz := ENNReal.tendsto_ofReal ((hdt.const_mul (H : ℝ)).sqrt)
    rwa [sub_self, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at hz
  have hcW (n : ℕ) : wassersteinOnePrimal (Measure.dirac (c n)).toProbabilityMeasure
      (F.kernelProbability s (τ (a n)) (hτ (a n)) (x (a n))) ≤ h n :=
    F.wassersteinOnePrimal_le_of_isHCenter _ _ _ (hc n)
  set e : ℕ → ℝ≥0∞ := fun n => h n + f (a n) with he
  have hel : Tendsto e atTop (𝓝 0) := by
    simpa using hh.add (hf.comp ha)
  have hcW' (n : ℕ) : wassersteinOnePrimal
      (F.kernelProbability s (τ (a n)) (hτ (a n)) (x (a n)))
      (Measure.dirac (c n)).toProbabilityMeasure ≤ h n := by
    rw [wassersteinOnePrimal_comm]
    exact hcW n
  have hcc (n m : ℕ) : edist (c n) (c m) ≤ e n + e m := by
    rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
    refine (wassersteinOnePrimal_triangle _
      (F.kernelProbability s (τ (a n)) (hτ (a n)) (x (a n))) _).trans ?_
    refine (add_le_add (hcW n) ((wassersteinOnePrimal_triangle _
      (F.kernelProbability s (τ (a m)) (hτ (a m)) (x (a m))) _).trans
        (add_le_add (hx (a n) (a m)) (hcW' m)))).trans_eq ?_
    simp only [he]
    ring
  have hcauchy : CauchySeq c := by
    refine EMetric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hel.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨N, fun n hn => (hcc n N).trans_lt ?_⟩
    calc e n + e N < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN n hn) (hN N le_rfl)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, fun b => ?_⟩
  have hzc : Tendsto (fun n => edist z (c n)) atTop (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := z)).edist hz
    rwa [edist_self] at h'
  have hlim : Tendsto (fun n => edist z (c n) + e n + f b) atTop (𝓝 (f b)) := by
    simpa using (hzc.add hel).add (tendsto_const_nhds (x := f b))
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  calc wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
        (F.kernelProbability s (τ b) (hτ b) (x b))
      ≤ wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (Measure.dirac (c n)).toProbabilityMeasure +
        (wassersteinOnePrimal (Measure.dirac (c n)).toProbabilityMeasure
          (F.kernelProbability s (τ (a n)) (hτ (a n)) (x (a n))) +
        wassersteinOnePrimal (F.kernelProbability s (τ (a n)) (hτ (a n)) (x (a n)))
          (F.kernelProbability s (τ b) (hτ b) (x b))) :=
        (wassersteinOnePrimal_triangle _ _ _).trans
          (add_le_add le_rfl (wassersteinOnePrimal_triangle _ _ _))
    _ ≤ edist z (c n) + (h n + (f (a n) + f b)) := by
        rw [wassersteinOnePrimal_dirac_dirac_of_borel]
        exact add_le_add le_rfl (add_le_add (hcW n) (hx (a n) b))
    _ = edist z (c n) + e n + f b := by
        simp only [he]
        ring

/-- **Transport of `H`-centers to a later terminal point**: in an `H`-concentrated flow, let
`s ≤ t ≤ T`, `x ∈ F_t`, `y ∈ F_T` and `z ∈ F_s`. If `d_{W₁}(δ_z, ν_{x; s}) ≤ b₁ √(T - s)` and
`d_{W₁}(δ_x, ν_{y; t}) ≤ b₂ √(T - s)`, then `z` is an `H'`-center of `y` for every
`H' ≥ (b₁ + b₂ + 2 √H)²`: an `H`-center of `y` at `s` is within `(b₁ + b₂ + √H) √(T - s)` of `z`
(journal Lemma 2.8 and the kernel time transfer). -/
theorem isHCenter_of_wassersteinOnePrimal_le (F : MetricFlow.{u} I) {H H' : ℝ≥0}
    (hF : F.IsHConcentrated H) {s t T : I} (hst : s ≤ t) (htT : t ≤ T) {x : F.Slice t}
    {y : F.Slice T} {z : F.Slice s} {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h₁ : wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
      (F.kernelProbability s t hst x) ≤ ENNReal.ofReal (b₁ * Real.sqrt ((T : ℝ) - s)))
    (h₂ : wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
      (F.kernelProbability t T htT y) ≤ ENNReal.ofReal (b₂ * Real.sqrt ((T : ℝ) - s)))
    (hH' : (b₁ + b₂ + 2 * Real.sqrt H) ^ 2 ≤ H') :
    F.IsHCenter H' s T (hst.trans htT) y z := by
  obtain ⟨z', hz'⟩ := F.exists_isHCenter hF s T (hst.trans htT) y
  have hq : 0 ≤ Real.sqrt ((T : ℝ) - s) := Real.sqrt_nonneg _
  have h₃ : wassersteinOnePrimal (F.kernelProbability s T (hst.trans htT) y)
      (Measure.dirac z').toProbabilityMeasure ≤
      ENNReal.ofReal (Real.sqrt H * Real.sqrt ((T : ℝ) - s)) := by
    rw [wassersteinOnePrimal_comm, ← Real.sqrt_mul (NNReal.coe_nonneg H)]
    exact F.wassersteinOnePrimal_le_of_isHCenter s T (hst.trans htT) hz'
  have hed : edist z z' ≤ ENNReal.ofReal ((b₁ + b₂ + Real.sqrt H) * Real.sqrt ((T : ℝ) - s)) := by
    rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
    refine (wassersteinOnePrimal_triangle _ (F.kernelProbability s t hst x) _).trans ?_
    refine (add_le_add h₁ ((wassersteinOnePrimal_triangle _
      (F.kernelProbability s T (hst.trans htT) y) _).trans (add_le_add
        ((F.wassersteinOnePrimal_kernel_le_dirac_intermediate s t T hst htT x y).trans h₂)
          h₃))).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hb₂ hq) (mul_nonneg (Real.sqrt_nonneg _) hq),
      ← ENNReal.ofReal_add (mul_nonneg hb₁ hq)
        (add_nonneg (mul_nonneg hb₂ hq) (mul_nonneg (Real.sqrt_nonneg _) hq))]
    congr 1
    ring
  exact F.isHCenter_of_edist_le (hst.trans htT) hz'
    (add_nonneg (add_nonneg hb₁ hb₂) (Real.sqrt_nonneg _)) hed
    ((le_of_eq (by ring)).trans hH')

end Bamler.MetricFlow

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H H' : ℝ≥0}

/-- **The standing assumptions of Section 9.4 are monotone in `H`**: an `H`-concentrated flow is
`H'`-concentrated for `H' ≥ H` (`MetricFlow.IsHConcentrated.mono`). -/
theorem Setting.mono (hS : Setting P C J H) (hHH' : H ≤ H') : Setting P C J H' :=
  { hS with hConcentrated := fun o => (hS.hConcentrated o).mono hHH' }

namespace Lemma923Map

/-- `ofReal (c √(σ_n - w)) → 0` as `σ_n → w`. -/
private theorem tendsto_ofReal_mul_sqrt_sub {σs : ℕ → ℝ} {w : ℝ}
    (hlim : Tendsto σs atTop (𝓝 w)) (c : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (c * Real.sqrt (σs n - w))) atTop (𝓝 0) := by
  have h' := ENNReal.tendsto_ofReal (((Real.continuous_sqrt.tendsto _).comp
    (hlim.sub_const w)).const_mul c)
  rwa [sub_self, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h'

/-! ### The named constants of Claim 9.23.5(b) (R-AIR / L7-W UC-E) -/

/-- **The constant `C₁` of Claim 9.23.5(b) from a time of `Q`** for `H`-centers and a
kernel-speed constant `Ca` (`KernelExtension.exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE`):
`16 Ca + 16 Cg + 1`, where `Cg = limitCentreConst H'' Ca` is the constant of Claim 9.23.4(g) for
`H''`-centers, `H'' = centreStepH H = (3 √H + 1)²`. -/
def extensionCentreConstOfMem (H : ℝ≥0) (Ca : ℝ) : ℝ :=
  16 * Ca + 16 * limitCentreConst.{u} (centreStepH H) Ca + 1

/-- **The time `δ₁` of Claim 9.23.5(b) from a time of `Q`** for `H`-centers, a kernel-speed
constant `Ca` and the radius `ρ₀` of a realization
(`KernelExtension.exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE`):
`min (δg / 2) ((ρ₀ / (2 (4 Ca + 4 Cg + 1)))²)`, where `Cg = limitCentreConst H'' Ca` and
`δg = limitCentreTime H'' Ca ρ₀` are the constants of Claim 9.23.4(g) for `H''`-centers,
`H'' = centreStepH H`. -/
def extensionCentreTimeOfMem (H : ℝ≥0) (Ca ρ₀ : ℝ) : ℝ :=
  min (limitCentreTime.{u} (centreStepH H) Ca ρ₀ / 2)
    ((ρ₀ / (2 * (4 * Ca + 4 * limitCentreConst.{u} (centreStepH H) Ca + 1))) ^ 2)

/-- **The constant `C₂` of Claim 9.23.5(b)** for `H`-centers and a kernel-speed constant `Ca`
(`KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`): `2 C₁ + 1`, where
`C₁ = extensionCentreConstOfMem H₂ Ca` is the constant from a time of `Q` for `H₂`-centers,
`H₂ = centreStepH H`. -/
def extensionCentreConst (H : ℝ≥0) (Ca : ℝ) : ℝ :=
  2 * extensionCentreConstOfMem.{u} (centreStepH H) Ca + 1

/-- **The time `δ₂` of Claim 9.23.5(b)** for `H`-centers, a kernel-speed constant `Ca` and the
radius `ρ₀` of a realization (`KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`):
the time `extensionCentreTimeOfMem H₂ Ca ρ₀` from a time of `Q` for `H₂`-centers,
`H₂ = centreStepH H`. -/
def extensionCentreTime (H : ℝ≥0) (Ca ρ₀ : ℝ) : ℝ :=
  extensionCentreTimeOfMem.{u} (centreStepH H) Ca ρ₀

/-- The constant `extensionCentreConstOfMem H Ca` is positive for `Ca ≥ 0`. -/
theorem extensionCentreConstOfMem_pos {Ca : ℝ} (hCa : 0 ≤ Ca) :
    0 < extensionCentreConstOfMem.{u} H Ca := by
  have hCg := limitCentreConst_pos.{u} (H := centreStepH H) hCa
  unfold extensionCentreConstOfMem
  positivity

/-- The time `extensionCentreTimeOfMem H Ca ρ₀` is positive for `Ca ≥ 0` and `ρ₀ > 0`. -/
theorem extensionCentreTimeOfMem_pos {Ca ρ₀ : ℝ} (hCa : 0 ≤ Ca) (hρ₀ : 0 < ρ₀) :
    0 < extensionCentreTimeOfMem.{u} H Ca ρ₀ := by
  have hCg := limitCentreConst_pos.{u} (H := centreStepH H) hCa
  have hδg := limitCentreTime_pos.{u} (H := centreStepH H) hCa hρ₀
  unfold extensionCentreTimeOfMem
  positivity

/-- The constant `extensionCentreConst H Ca` is positive for `Ca ≥ 0`. -/
theorem extensionCentreConst_pos {Ca : ℝ} (hCa : 0 ≤ Ca) : 0 < extensionCentreConst.{u} H Ca := by
  have hC₁ := extensionCentreConstOfMem_pos.{u} (H := centreStepH H) hCa
  unfold extensionCentreConst
  positivity

/-- The time `extensionCentreTime H Ca ρ₀` is positive for `Ca ≥ 0` and `ρ₀ > 0`. -/
theorem extensionCentreTime_pos {Ca ρ₀ : ℝ} (hCa : 0 ≤ Ca) (hρ₀ : 0 < ρ₀) :
    0 < extensionCentreTime.{u} H Ca ρ₀ :=
  extensionCentreTimeOfMem_pos hCa hρ₀

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

namespace Realization

/-- **The realization with a larger concentration constant** `H' ≥ H`: only the time-wise
standing assumptions (field `timewise`) involve `H`. -/
def mono (D : Realization P C J H L τ xInf xs) (hHH' : H ≤ H') :
    Realization P C J H' L τ xInf xs :=
  { D with timewise := fun t₀ ht₀ ρ hρ => (D.timewise t₀ ht₀ ρ hρ).mono hHH' }

variable (D : Realization P C J H L τ xInf xs)

include D in
/-- **The limit flow `X^∞` of a realization is `H`-concentrated** (the standing assumptions
along the subsequence, at a good time). -/
theorem isHConcentrated_none : (P none).flow.IsHConcentrated H := by
  obtain ⟨w₀, hw₀⟩ := D.exists_isGoodTime
  exact (D.timewise w₀ ⟨(P none).subset (D.times_none hw₀.1), hw₀.2.1⟩ id
    strictMono_id).hConcentrated none

/-- **The limit metrics are continuous in time as quadratic forms**: at a time `w` of the
window, `(1 - ε) g'_w ≤ g'_σ ≤ (1 + ε) g'_w` on a compact set for `σ` near `w`. The re-centred
time `w - t(x_∞)` is interior to the window of the local flow limit
(`Realization.sub_time_mem_Ioo`), where the limit flow is uniformly continuous in time
(`LocalFlowLimit.exists_limit_dist_lt`). -/
theorem eventually_limitMetric_quadratic_bounds {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    {K : Set L.domain} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 w, ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (1 - ε) * (D.limitMetric w).inner x v v ≤ (D.limitMetric σ).inner x v v ∧
        (D.limitMetric σ).inner x v v ≤ (1 + ε) * (D.limitMetric w).inner x v v := by
  have ha := D.sub_time_mem_Ioo hw
  set c := ((s + t) / 2 + (w - (xInf.time : ℝ))) / 2 with hc
  have hac : (s + t) / 2 < c := by linarith [ha.1]
  have hct : c < t := by linarith [ha.1, ha.2]
  rw [eventually_iff_seq_eventually]
  intro σs hσs
  refine MetricCPConvergenceOn.eventually_quadratic_bounds (gSeq := fun n => D.limitMetric (σs n))
    (gRef := L.metric.restrictOpen L.domain) (fun ε' hε' => ?_) hK hε
  obtain ⟨η, hη, hη'⟩ := L.exists_limit_dist_lt hac hct hK 0 hε'
  have h₁ : 0 < min η (w - (xInf.time : ℝ) - c) := lt_min hη (by linarith [ha.1])
  have h₂ : 0 < min η (t - (w - (xInf.time : ℝ))) := lt_min hη (by linarith [ha.2])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hσs.eventually (Ioo_mem_nhds
    (show w - min η (w - (xInf.time : ℝ) - c) < w by linarith)
    (show w < w + min η (t - (w - (xInf.time : ℝ))) by linarith)))
  refine ⟨N, fun k hk => ?_⟩
  have hxk := hN k hk
  have m₁ := min_le_left η (w - (xInf.time : ℝ) - c)
  have m₂ := min_le_right η (w - (xInf.time : ℝ) - c)
  have m₃ := min_le_left η (t - (w - (xInf.time : ℝ)))
  have m₄ := min_le_right η (t - (w - (xInf.time : ℝ)))
  exact hη' (σs k - xInf.time) ⟨by linarith [hxk.1], by linarith [hxk.2]⟩ (w - xInf.time)
    ⟨by linarith, by linarith [ha.2]⟩ (by rw [abs_lt]; constructor <;> linarith [hxk.1, hxk.2])

open DifferentialGeometry.Geometry.Riemannian in
/-- **Upper semicontinuity in time of the limit distances**: at a time `w` of the window,
`d_{g'_w}(p, q) < ρ` implies `d_{g'_σ}(p, q) < ρ` for `σ` near `w`. -/
theorem eventually_riemannianEDistOf_limitMetric_lt {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    (p q : L.domain) {ρ : ℝ}
    (h : riemannianEDistOf (D.limitMetric w) p q < ENNReal.ofReal ρ) :
    ∀ᶠ σ in 𝓝 w, riemannianEDistOf (D.limitMetric σ) p q < ENNReal.ofReal ρ := by
  refine eventually_riemannianEDistOf_lt_of_compact_metric_upper (D.limitMetric w)
    (fun σ => D.limitMetric σ) (fun K hK B hB => ?_) p q h
  filter_upwards [D.eventually_limitMetric_quadratic_bounds hw hK (ε := B ^ 2 - 1)
    (by nlinarith)] with σ hσ z hz v
  have h' := (hσ z hz v).2
  rwa [show 1 + (B ^ 2 - 1) = B ^ 2 by ring] at h'

open DifferentialGeometry.Geometry.Riemannian in
/-- **Lower semicontinuity in time of the limit distances inside a compact ball**: at a time
`w` of the window, if the `g'_w`-ball `B(p, ρ)` has compact closure, then for `0 < c < 1`,
`ρ' < ρ` and `σ` near `w`, `d_{g'_σ}(p, q) < c ρ'` implies `d_{g'_w}(p, q) ≤ d_{g'_σ}(p, q) / c`. -/
theorem eventually_riemannianEDistOf_limitMetric_le {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    (p : L.domain) {ρ : ℝ} (hK : IsCompact (closure (riemannianBallOf (D.limitMetric w) p ρ)))
    {c ρ' : ℝ} (hc : 0 < c) (hc1 : c < 1) (hρ' : ρ' < ρ) :
    ∀ᶠ σ in 𝓝 w, ∀ q : L.domain,
      riemannianEDistOf (D.limitMetric σ) p q < ENNReal.ofReal (c * ρ') →
        riemannianEDistOf (D.limitMetric w) p q ≤
          ENNReal.ofReal ((riemannianEDistOf (D.limitMetric σ) p q).toReal / c) := by
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  filter_upwards [D.eventually_limitMetric_quadratic_bounds hw hK (ε := 1 - c ^ 2)
    (by nlinarith)] with σ hσ q hq
  refine riemannianEDistOf_le_of_metric_lower_on_ball (D.limitMetric w) (D.limitMetric σ) p q hc
    (fun z hz v => ?_) hq
  have hcρ : 0 < c * ρ' := ENNReal.ofReal_pos.1 (bot_le.trans_lt hq)
  have hρ'0 : 0 < ρ' := pos_of_mul_pos_right hcρ hc.le
  have hzB : z ∈ riemannianBallOf (D.limitMetric w) p ρ :=
    hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hρ')
  have h' := (hσ z (subset_closure hzB) v).1
  rwa [show (1 : ℝ) - (1 - c ^ 2) = c ^ 2 by ring] at h'

end Realization

/-- **The limit maps along a realization with a larger concentration constant**: the same
maps, for `Realization.mono`. -/
def LimitMap.mono {D : Realization P C J H L τ xInf xs} (Φ : LimitMap D) (hHH' : H ≤ H') :
    LimitMap (D.mono hHH') where
  Q := Φ.Q
  countable_Q := Φ.countable_Q
  good := Φ.good
  dense := Φ.dense
  d := Φ.d
  strictMono_d := Φ.strictMono_d
  map := Φ.map
  tendsto := Φ.tendsto
  edist_le := Φ.edist_le
  isometry_short := Φ.isometry_short
  isEmbedding := Φ.isEmbedding

variable {D : Realization P C J H L τ xInf xs}

namespace LimitMap

/-- **Claim 9.23.4(g) for `H'`-centers**, `H' ≥ H` (`LimitMap.exists_map_eq_of_isHCenter` for
`Realization.mono`), with constants depending on `H'`. -/
theorem exists_map_eq_of_isHCenter_of_le (Φ : LimitMap D) (hHH' : H ≤ H') :
    ∃ Cs δ : ℝ, 0 < Cs ∧ 0 < δ ∧ ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Φ.Q) (h : w₁ ≤ w₂),
      w₂ - w₁ ≤ δ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (Cs * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (Cs * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
          ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩ h y₂ (Φ.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, Φ.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (Cs * Real.sqrt (w₂ - w₁)) :=
  (Φ.mono hHH').exists_map_eq_of_isHCenter

/-- **Claim 9.23.4(g) for `H'`-centers with explicit constants**, `H' ≥ H` (R-AIR / L7-W UC-E):
`LimitMap.exists_map_eq_of_isHCenter_of_kernelSpeedLE` for `Realization.mono`, whose
`KernelSpeedLE` is that of `D`. The constants are `C^* = limitCentreConst H' Ca` and
`δ = limitCentreTime H' Ca ρ₀`. -/
theorem exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE (Φ : LimitMap D) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) (hHH' : H ≤ H') :
    ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Φ.Q) (h : w₁ ≤ w₂),
      w₂ - w₁ ≤ limitCentreTime.{u} H' Ca D.ρ₀ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (limitCentreConst.{u} H' Ca * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (limitCentreConst.{u} H' Ca * Real.sqrt (w₂ - w₁))) ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩
          ⟨w₂, D.times_none (Φ.good w₂ h₂).1⟩ h y₂ (Φ.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, Φ.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (limitCentreConst.{u} H' Ca * Real.sqrt (w₂ - w₁)) :=
  (Φ.mono hHH').exists_map_eq_of_isHCenter_of_kernelSpeedLE hW hCa

/-- **Times of `Q` just after a time of the window**: for `w` in the window and `b > w` there is
a sequence of times of `Q` in `(w, b)` tending to `w` (`Q` is dense in the window). -/
theorem exists_seq_right (Φ : LimitMap D) {w b : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hwb : w < b) :
    ∃ σs : ℕ → ℝ, (∀ n, σs n ∈ Φ.Q) ∧ (∀ n, w < σs n ∧ σs n < b) ∧
      Tendsto σs atTop (𝓝 w) := by
  have hex (n : ℕ) : ∃ σ ∈ Φ.Q, w < σ ∧ σ < min b (w + 1 / ((n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hwc : w < min (min b (w + 1 / ((n : ℝ) + 1))) D.hi :=
      lt_min (lt_min hwb (by linarith)) hw.2
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hwc
    have hxw : x ∈ Ioo D.lo D.hi := ⟨hw.1.trans hx.1, hx.2.trans_le (min_le_right _ _)⟩
    obtain ⟨σ, hσU, hσQ⟩ := mem_closure_iff.1 (Φ.dense hxw) _ isOpen_Ioo hx
    exact ⟨σ, hσQ, hσU.1, hσU.2.trans_le (min_le_left _ _)⟩
  choose σs hσQ hσ₁ hσ₂ using hex
  refine ⟨σs, hσQ, fun n => ⟨hσ₁ n, (hσ₂ n).trans_le (min_le_left _ _)⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hσ₁ n).le)
    (fun n => ((hσ₂ n).trans_le (min_le_right _ _)).le)
  simpa using (tendsto_const_nhds (x := w)).add tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Times of `Q` just before a time of the window**: for `w` in the window and `b < w` there
is a sequence of times of `Q` in `(b, w)` tending to `w` (`Q` is dense in the window). -/
theorem exists_seq_left (Φ : LimitMap D) {w b : ℝ} (hw : w ∈ Ioo D.lo D.hi) (hbw : b < w) :
    ∃ σs : ℕ → ℝ, (∀ n, σs n ∈ Φ.Q) ∧ (∀ n, b < σs n ∧ σs n < w) ∧
      Tendsto σs atTop (𝓝 w) := by
  have hex (n : ℕ) : ∃ σ ∈ Φ.Q, max b (w - 1 / ((n : ℝ) + 1)) < σ ∧ σ < w := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hwc : max (max b (w - 1 / ((n : ℝ) + 1))) D.lo < w :=
      max_lt (max_lt hbw (by linarith)) hw.1
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hwc
    have hxw : x ∈ Ioo D.lo D.hi := ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans hw.2⟩
    obtain ⟨σ, hσU, hσQ⟩ := mem_closure_iff.1 (Φ.dense hxw) _ isOpen_Ioo hx
    exact ⟨σ, hσQ, (le_max_left _ _).trans_lt hσU.1, hσU.2⟩
  choose σs hσQ hσ₁ hσ₂ using hex
  refine ⟨σs, hσQ, fun n => ⟨(le_max_left _ _).trans_lt (hσ₁ n), hσ₂ n⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => ((le_max_right _ _).trans_lt (hσ₁ n)).le) (fun n => (hσ₂ n).le)
  simpa using (tendsto_const_nhds (x := w)).sub tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The one-sided comparison of `d_{g'_{w₂}}` and `d_{g'_{w₁}}` at every later time of the
window, for a kernel-speed constant `Ca`** (R-AIR / L7-W UC-E): if `KernelSpeedLE D Ca` and
`Ca > 0`, the statement of `LimitMap.exists_riemannianEDistOf_le_of_lt` holds with the constant
`Ca` (`Realization.riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE` for `w₁ ∈ Q` and
later times of `Q`, and the upper semicontinuity in time of `d_{g'_{w₂}}`). -/
theorem riemannianEDistOf_le_of_lt_of_kernelSpeedLE (Φ : LimitMap D) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) :
    ∀ w₁ (_ : w₁ ∈ Φ.Q) w₂ (_ : w₂ ∈ Ioo D.lo D.hi), w₁ ≤ w₂ →
      ∀ p ∈ closure D.space, ∀ ρ' ρ : ℝ, ρ' ≤ D.ρ₀ / 2 →
        2 * Ca * Real.sqrt (w₂ - w₁) + ρ' < D.ρ₀ →
        4 * (2 * Ca * Real.sqrt (w₂ - w₁) + ρ') < ρ →
        IsCompact (closure (riemannianBallOf (D.limitMetric w₁) p ρ)) →
        ∀ q : L.domain, riemannianEDistOf (D.limitMetric w₂) p q < ENNReal.ofReal ρ' →
          riemannianEDistOf (D.limitMetric w₁) p q ≤
            ENNReal.ofReal (2 * (2 * Ca * Real.sqrt (w₂ - w₁) + ρ')) := by
  have hLI := D.riemannianEDistOf_le_of_riemannianEDistOf_lt_of_kernelSpeedLE hW hCa
  intro w₁ h₁ w₂ hw₂ hle p hp ρ' ρ hρ' hsum hρ hK q hq
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right hw₂ hw₂.2
  have hφ : Continuous fun x : ℝ => 2 * Ca * Real.sqrt (x - w₁) + ρ' :=
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))).add
      continuous_const
  have hlim₁ : Tendsto (fun n => 2 * Ca * Real.sqrt (σs n - w₁) + ρ') atTop
      (𝓝 (2 * Ca * Real.sqrt (w₂ - w₁) + ρ')) := (hφ.tendsto w₂).comp hlim
  refine ge_of_tendsto (ENNReal.tendsto_ofReal (hlim₁.const_mul 2)) ?_
  filter_upwards [hlim.eventually (D.eventually_riemannianEDistOf_limitMetric_lt hw₂ p q hq),
    hlim₁.eventually (gt_mem_nhds hsum),
    hlim₁.eventually (gt_mem_nhds (show 2 * Ca * Real.sqrt (w₂ - w₁) + ρ' < ρ / 4 by linarith))]
    with n hn₁ hn₂ hn₃
  exact hLI w₁ (σs n) (Φ.good w₁ h₁) (Φ.good (σs n) (hσQ n)) (hle.trans (hσ n).1.le) p hp ρ' ρ
    hρ' hn₂ (by linarith) hK q hn₁

/-- **The one-sided comparison of `d_{g'_{w₂}}` and `d_{g'_{w₁}}` at every later time of the
window** (`Realization.exists_riemannianEDistOf_le_of_riemannianEDistOf_lt` for `w₁ ∈ Q` and
`w₂` any later time of the window, from later times of `Q` and the upper semicontinuity in time of
`d_{g'_{w₂}}`), with the same uniform constant. Corollary of
`LimitMap.riemannianEDistOf_le_of_lt_of_kernelSpeedLE`, with `Ck = kspeedConst H (4 (hi - lo)/ρ₀²)`.
-/
theorem exists_riemannianEDistOf_le_of_lt (Φ : LimitMap D) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ w₁ (_ : w₁ ∈ Φ.Q) w₂ (_ : w₂ ∈ Ioo D.lo D.hi), w₁ ≤ w₂ →
      ∀ p ∈ closure D.space, ∀ ρ' ρ : ℝ, ρ' ≤ D.ρ₀ / 2 →
        2 * Ck * Real.sqrt (w₂ - w₁) + ρ' < D.ρ₀ →
        4 * (2 * Ck * Real.sqrt (w₂ - w₁) + ρ') < ρ →
        IsCompact (closure (riemannianBallOf (D.limitMetric w₁) p ρ)) →
        ∀ q : L.domain, riemannianEDistOf (D.limitMetric w₂) p q < ENNReal.ofReal ρ' →
          riemannianEDistOf (D.limitMetric w₁) p q ≤
            ENNReal.ofReal (2 * (2 * Ck * Real.sqrt (w₂ - w₁) + ρ')) :=
  ⟨kspeedConst.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2), kspeedConst_pos _ _,
    Φ.riemannianEDistOf_le_of_lt_of_kernelSpeedLE (D.kernelSpeedLE_kspeedConst le_rfl)
      (kspeedConst_pos _ _)⟩

end LimitMap

/-- **Claim 9.23.5(a): an extension of the limit maps with the kernel bound**: maps
`φ_{∞,w} : M' → X^∞_w` at every time `w` of the window, equal to the limit maps of `Φ` at the times
of `Q`, with `d_{W₁}(δ_{φ_{∞,w₁}(y)}, ν^∞_{φ_{∞,w₂}(y); w₁}) ≤ Cs √(w₂ - w₁)` for `w₁ ≤ w₂`. -/
structure KernelExtension (Φ : LimitMap D) (Cs : ℝ) where
  /-- The maps `φ_{∞,w} : M' → X^∞_w`, at every time `w` of the window. -/
  map : ∀ w (hw : w ∈ Ioo D.lo D.hi), D.space → (P none).flow.Slice ⟨w, D.times_none hw⟩
  /-- At the times of `Q` they are the limit maps of `Φ`. -/
  map_eq : ∀ w (hw : w ∈ Φ.Q), map w (Φ.good w hw).1 = Φ.map w hw
  /-- Claim 9.23.5(a): `d_{W₁}(δ_{φ_{∞,w₁}(y)}, ν^∞_{φ_{∞,w₂}(y); w₁}) ≤ Cs √(w₂ - w₁)` for all
  `w₁ ≤ w₂` in the window. -/
  kernel_le : ∀ p : D.space, ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
    (h : w₁ ≤ w₂),
    wassersteinOnePrimal (Measure.dirac (map w₁ h₁ p)).toProbabilityMeasure
      ((P none).flow.kernelProbability ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h
        (map w₂ h₂ p)) ≤ ENNReal.ofReal (Cs * Real.sqrt (w₂ - w₁))

/-- **Claim 9.23.5** (`Cl_extend_chi`, corrected): an extension of the limit maps of `Φ` to
every time of the window with (a) the kernel bound, (b) Claim 9.23.4(g) for time differences
`< δ`, and (c) `x_∞ = φ_{∞,t(x_∞)}(x')`. -/
structure Extension (Φ : LimitMap D) (Cs δ : ℝ) extends KernelExtension Φ Cs where
  /-- Claim 9.23.5(b): if `φ_{∞,w₁}(p₁)` is an `H`-center of `y₂ ∈ X^∞_{w₂}`, `w₂ - w₁ < δ`, and
  the `g'_{w₁}`-ball `B(p₁, Cs √(w₂ - w₁))` has compact closure in `M'`, then `y₂ = φ_{∞,w₂}(p₂)`
  for some `p₂ ∈ M'` with `d_{g'_{w₂}}(p₁, p₂) ≤ Cs √(w₂ - w₁)` (the existential form; the
  printed "every preimage" form needs injectivity of `φ_{∞,w₂}`, Claim 9.23.6). -/
  hcenter : ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi) (h : w₁ ≤ w₂),
    w₂ - w₁ < δ → ∀ p₁ : D.space,
    IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
      (Cs * Real.sqrt (w₂ - w₁)))) →
    closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (Cs * Real.sqrt (w₂ - w₁)))
      ⊆ D.space →
    ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
      (P none).flow.IsHCenter H ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
        (map w₁ h₁ p₁) →
      ∃ p₂ : D.space, map w₂ h₂ p₂ = y₂ ∧
        riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
          ENNReal.ofReal (Cs * Real.sqrt (w₂ - w₁))
  /-- Claim 9.23.5(c): `x_∞ = φ_{∞,t(x_∞)}(x')`, `x'` the centre of the limit domain. -/
  center : map xInf.time D.time_mem ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩ =
    (show (P none).flow.Slice ⟨xInf.time, D.times_none D.time_mem⟩ from xInf.point)

namespace KernelExtension

variable {Φ : LimitMap D} {Cs : ℝ}

/-- The extended maps are the limit maps at the times of `Q`. -/
theorem map_eq_apply (X : KernelExtension Φ Cs) {w : ℝ} (hwQ : w ∈ Φ.Q)
    (hw : w ∈ Ioo D.lo D.hi) (p : D.space) : X.map w hw p = Φ.map w hwQ p :=
  congrFun (X.map_eq w hwQ) p

/-- **Uniqueness of the extension** (Claim 9.23.5, from (a) alone): two families extending the
limit maps with the kernel bound, for any constants, agree at every time of the window, since both
are the Dirac limit of `ν^∞_{φ_{∞,t'}(y); w}` as `t' ↘ w` in `Q`. -/
theorem map_unique {Cs' : ℝ} (X : KernelExtension Φ Cs) (X' : KernelExtension Φ Cs') {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) : X.map w hw = X'.map w hw := by
  funext p
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right hw hw.2
  have hlim' : Tendsto (fun n => ENNReal.ofReal (Cs * Real.sqrt (σs n - w)) +
      ENNReal.ofReal (Cs' * Real.sqrt (σs n - w))) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => Real.sqrt (σs n - w)) atTop (𝓝 0) := by
      have h' := (Real.continuous_sqrt.tendsto _).comp (hlim.sub_const w)
      rwa [sub_self, Real.sqrt_zero] at h'
    simpa using (ENNReal.tendsto_ofReal (hs.const_mul Cs)).add
      (ENNReal.tendsto_ofReal (hs.const_mul Cs'))
  refine edist_le_zero.1 (ge_of_tendsto hlim' (Eventually.of_forall fun n => ?_))
  have hσw := (Φ.good (σs n) (hσQ n)).1
  rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
  refine (wassersteinOnePrimal_triangle _ ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
    ⟨σs n, D.times_none hσw⟩ (hσ n).1.le (Φ.map (σs n) (hσQ n) p)) _).trans
      (add_le_add ?_ ?_)
  · have h' := X.kernel_le p w hw (σs n) hσw (hσ n).1.le
    rwa [X.map_eq_apply (hσQ n) hσw] at h'
  · rw [wassersteinOnePrimal_comm]
    have h' := X'.kernel_le p w hw (σs n) hσw (hσ n).1.le
    rwa [X'.map_eq_apply (hσQ n) hσw] at h'

end KernelExtension

/-- **Claim 9.23.5(a) with the kernel-speed constant `Ca`: existence** (R-AIR / L7-W UC-E): if
`KernelSpeedLE D Ca` and `Ca > 0`, there is a kernel extension of the limit maps with the
constant `Cs = Ca`. The proof is that of `LimitMap.exists_kernelExtension`, with Claim 9.23.4(e)
for the constant `Ca` (`LimitMap.wassersteinOnePrimal_dirac_kernel_le_of_kernelSpeedLE`). -/
theorem LimitMap.nonempty_kernelExtension_of_kernelSpeedLE (Φ : LimitMap D) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) : Nonempty (KernelExtension Φ Ca) := by
  have he := Φ.wassersteinOnePrimal_dirac_kernel_le_of_kernelSpeedLE hW
  have hH := D.isHConcentrated_none
  -- the kernels at `w` of the limit maps at two later times of `Q`
  have hkk : ∀ (p : D.space) w (hw : w ∈ Ioo D.lo D.hi) a (ha : a ∈ Φ.Q) (hwa : w ≤ a) b
      (hb : b ∈ Φ.Q) (hwb : w ≤ b),
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
          ⟨a, D.times_none (Φ.good a ha).1⟩ hwa (Φ.map a ha p))
        ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
          ⟨b, D.times_none (Φ.good b hb).1⟩ hwb (Φ.map b hb p)) ≤
      ENNReal.ofReal (Ca * Real.sqrt (a - w)) + ENNReal.ofReal (Ca * Real.sqrt (b - w)) := by
    intro p w hw a ha hwa b hb hwb
    rcases le_total a b with hab | hab
    · refine ((P none).flow.wassersteinOnePrimal_kernel_le_dirac_intermediate
        ⟨w, D.times_none hw⟩ ⟨a, D.times_none (Φ.good a ha).1⟩ ⟨b, D.times_none (Φ.good b hb).1⟩
        hwa hab _ _).trans ((he p a ha b hb hab).trans
          (le_add_left (ENNReal.ofReal_le_ofReal ?_)))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCa.le
    · rw [wassersteinOnePrimal_comm]
      refine ((P none).flow.wassersteinOnePrimal_kernel_le_dirac_intermediate
        ⟨w, D.times_none hw⟩ ⟨b, D.times_none (Φ.good b hb).1⟩ ⟨a, D.times_none (Φ.good a ha).1⟩
        hwb hab _ _).trans ((he p b hb a ha hab).trans
          (le_add_right (ENNReal.ofReal_le_ofReal ?_)))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCa.le
  -- the Dirac limits
  have hdl : ∀ w (hw : w ∈ Ioo D.lo D.hi) (p : D.space),
      ∃ z : (P none).flow.Slice ⟨w, D.times_none hw⟩, ∀ w' (h' : w' ∈ Φ.Q) (hle : w ≤ w'),
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
            ⟨w', D.times_none (Φ.good w' h').1⟩ hle (Φ.map w' h' p)) ≤
          ENNReal.ofReal (Ca * Real.sqrt (w' - w)) := by
    intro w hw p
    obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right hw hw.2
    have hs : Tendsto (fun n => ENNReal.ofReal (Ca * Real.sqrt (σs n - w))) atTop (𝓝 0) :=
      tendsto_ofReal_mul_sqrt_sub hlim Ca
    obtain ⟨z, hz⟩ := (P none).flow.exists_wassersteinOnePrimal_dirac_kernel_le_of_le_add hH
      ⟨w, D.times_none hw⟩ (l := atTop)
      (fun n => ⟨σs n, D.times_none (Φ.good (σs n) (hσQ n)).1⟩) (fun n => (hσ n).1.le) hlim
      (fun n => Φ.map (σs n) (hσQ n) p) hs
      (fun m n => hkk p w hw _ (hσQ m) (hσ m).1.le _ (hσQ n) (hσ n).1.le)
    refine ⟨z, fun w' h' hle => ?_⟩
    have hlim' := hs.add (hs.add
      (tendsto_const_nhds (x := ENNReal.ofReal (Ca * Real.sqrt (w' - w)))))
    rw [zero_add, zero_add] at hlim'
    refine ge_of_tendsto hlim' (Eventually.of_forall fun n => ?_)
    exact (wassersteinOnePrimal_triangle _ _ _).trans
      (add_le_add (hz n) (hkk p w hw _ (hσQ n) (hσ n).1.le w' h' hle))
  choose m hm using hdl
  refine ⟨{ map := m, map_eq := fun w hw => ?_, kernel_le := fun p w₁ h₁ w₂ h₂ h => ?_ }⟩
  · funext p
    have hk := (P none).flow.kernelProbability_self ⟨w, D.times_none (Φ.good w hw).1⟩
      (Φ.map w hw p)
    have h0 := hm w (Φ.good w hw).1 p w hw le_rfl
    rw [sub_self, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, hk,
      wassersteinOnePrimal_dirac_dirac_of_borel, edist_eq_zero] at h0
    exact h0
  · obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right h₂ h₂.2
    have hs₁ : Tendsto (fun n => ENNReal.ofReal (Ca * Real.sqrt (σs n - w₁))) atTop
        (𝓝 (ENNReal.ofReal (Ca * Real.sqrt (w₂ - w₁)))) :=
      ENNReal.tendsto_ofReal (((Real.continuous_sqrt.tendsto _).comp
        (hlim.sub_const w₁)).const_mul Ca)
    have hs₂ : Tendsto (fun n => ENNReal.ofReal (Ca * Real.sqrt (σs n - w₂))) atTop (𝓝 0) :=
      tendsto_ofReal_mul_sqrt_sub hlim Ca
    have hlim' := hs₁.add hs₂
    rw [add_zero] at hlim'
    refine ge_of_tendsto hlim' (Eventually.of_forall fun n => ?_)
    have hσw := (Φ.good (σs n) (hσQ n)).1
    refine (wassersteinOnePrimal_triangle _ ((P none).flow.kernelProbability ⟨w₁, D.times_none h₁⟩
      ⟨σs n, D.times_none hσw⟩ (h.trans (hσ n).1.le) (Φ.map (σs n) (hσQ n) p)) _).trans
        (add_le_add (hm w₁ h₁ p (σs n) (hσQ n) _) ?_)
    refine ((P none).flow.wassersteinOnePrimal_kernel_le_dirac ⟨w₁, D.times_none h₁⟩
      ⟨w₂, D.times_none h₂⟩ ⟨σs n, D.times_none hσw⟩ h (hσ n).1.le _ _).trans ?_
    rw [wassersteinOnePrimal_comm]
    exact hm w₂ h₂ p (σs n) (hσQ n) (hσ n).1.le

/-- **Claim 9.23.5(a) with the named constant: existence** (R-AIR / L7-W UC-E): for every
`A' ≥ 4 (hi - lo)/ρ₀²`, there is a kernel extension of the limit maps with the constant
`Cs = kspeedConst H A'` (`Realization.kernelSpeedLE_kspeedConst`). -/
theorem LimitMap.nonempty_kernelExtension_kspeedConst (Φ : LimitMap D) {A' : ℝ}
    (hA : 4 * (D.hi - D.lo) / D.ρ₀ ^ 2 ≤ A') :
    Nonempty (KernelExtension Φ (kspeedConst.{u} H A')) :=
  Φ.nonempty_kernelExtension_of_kernelSpeedLE (D.kernelSpeedLE_kspeedConst hA)
    (kspeedConst_pos _ _)

/-- **Claim 9.23.5(a): existence**: the Dirac limits of `ν^∞_{φ_{∞,t'}(y); w}` as `t' ↘ w` in
`Q` (`MetricFlow.exists_wassersteinOnePrimal_dirac_kernel_le_of_le_add`) extend the limit maps,
with the kernel bound for the constant of Claim 9.23.4(e). Corollary of
`LimitMap.nonempty_kernelExtension_kspeedConst`, with `Cs = kspeedConst H (4 (hi - lo)/ρ₀²)`. -/
theorem LimitMap.exists_kernelExtension (Φ : LimitMap D) :
    ∃ Cs : ℝ, 0 < Cs ∧ Nonempty (KernelExtension Φ Cs) :=
  ⟨kspeedConst.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2), kspeedConst_pos _ _,
    Φ.nonempty_kernelExtension_kspeedConst le_rfl⟩

namespace KernelExtension

variable {Φ : LimitMap D} {Cs : ℝ}

/-- **The extended maps are `1`-Lipschitz for `d_{g'_w}`** at every time of the window: by (a)
and the contraction of the kernels, `d(φ_{∞,w}(p), φ_{∞,w}(q)) ≤ 2 Cs √(t' - w) + d_{g'_{t'}}(p, q)`
for `t' ∈ Q`, `t' > w`, and `d_{g'_{t'}}(p, q) → d_{g'_w}(p, q)` from above as `t' ↘ w`. -/
theorem edist_le (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (p q : D.space) :
    edist (X.map w hw p) (X.map w hw q) ≤ riemannianEDistOf (D.limitMetric w) (p : L.domain) q := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hd => ?_
  set dd := riemannianEDistOf (D.limitMetric w) (p : L.domain) q with hdd
  have hε' : (0 : ℝ) < ε := hε
  have hlt : dd < ENNReal.ofReal (dd.toReal + ε) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hd.ne]
    linarith
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right hw hw.2
  have hs : Tendsto (fun n => ENNReal.ofReal (Cs * Real.sqrt (σs n - w))) atTop (𝓝 0) :=
    tendsto_ofReal_mul_sqrt_sub hlim Cs
  have hlim' := hs.add ((tendsto_const_nhds (x := ENNReal.ofReal (dd.toReal + ε))).add hs)
  rw [zero_add, add_zero] at hlim'
  have heq : ENNReal.ofReal (dd.toReal + ε) = dd + ε := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε), ENNReal.ofReal_toReal hd.ne,
      ENNReal.ofReal_coe_nnreal]
  rw [← heq]
  refine ge_of_tendsto hlim' ?_
  filter_upwards [hlim.eventually (D.eventually_riemannianEDistOf_limitMetric_lt hw p q hlt)]
    with n hn
  have hσw := (Φ.good (σs n) (hσQ n)).1
  have hp := X.kernel_le p w hw (σs n) hσw (hσ n).1.le
  have hq := X.kernel_le q w hw (σs n) hσw (hσ n).1.le
  have hpq : edist (X.map (σs n) hσw p) (X.map (σs n) hσw q) ≤
      ENNReal.ofReal (dd.toReal + ε) := by
    rw [X.map_eq_apply (hσQ n), X.map_eq_apply (hσQ n)]
    exact (Φ.edist_le _ _ p q).trans hn.le
  rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
  refine (wassersteinOnePrimal_triangle _ _ _).trans (add_le_add hp
    ((wassersteinOnePrimal_triangle _ _ _).trans (add_le_add
      (((P none).flow.wassersteinOnePrimal_kernel_le_edist _ _ _ _ _).trans hpq) ?_)))
  rw [wassersteinOnePrimal_comm]
  exact hq

/-- **The extended maps are continuous** at every time of the window (`edist_le`). -/
theorem continuous_map (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    Continuous (X.map w hw) := by
  refine continuous_iff_continuousAt.2 fun p => EMetric.tendsto_nhds.2 fun ε hε => ?_
  have hU : {q : L.domain | riemannianEDistOf (D.limitMetric w) (p : L.domain) q < ε} ∈
      𝓝 (p : L.domain) := setOf_riemannianEDistOf_lt_mem_nhds (D.limitMetric w) _ hε
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hU] with q hq
  rw [edist_comm]
  exact (X.edist_le hw p q).trans_lt hq

open DifferentialGeometry.Geometry.Riemannian in
/-- **Limits of values at later times of `Q`**: let times `σ_n ∈ Q`, `σ_n ≥ w`, tend to `w`,
and points `q_n → p` of `M'`. If the kernels at `w` of `φ_{∞,σ_n}(q_n)` tend to `δ_y` in `W₁`,
then `y = φ_{∞,w}(p)`. -/
theorem map_eq_of_tendsto (X : KernelExtension Φ Cs) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi)
    {σs : ℕ → ℝ} (hσQ : ∀ n, σs n ∈ Φ.Q) (hσ : ∀ n, w ≤ σs n) (hlim : Tendsto σs atTop (𝓝 w))
    {q : ℕ → D.space} {p : D.space}
    (hq : Tendsto (fun n => (q n : L.domain)) atTop (𝓝 (p : L.domain)))
    (y : (P none).flow.Slice ⟨w, D.times_none hw⟩)
    (hy : Tendsto (fun n => wassersteinOnePrimal ((P none).flow.kernelProbability
      ⟨w, D.times_none hw⟩ ⟨σs n, D.times_none (Φ.good (σs n) (hσQ n)).1⟩ (hσ n)
        (Φ.map (σs n) (hσQ n) (q n))) (Measure.dirac y).toProbabilityMeasure) atTop (𝓝 0)) :
    X.map w hw p = y := by
  have hc : Continuous fun x : L.domain => riemannianEDistOf (D.limitMetric w) (p : L.domain) x :=
    continuous_riemannianEDist _ _
  have hA : Tendsto (fun n => riemannianEDistOf (D.limitMetric w) (p : L.domain) (q n : L.domain))
      atTop (𝓝 (riemannianEDistOf (D.limitMetric w) (p : L.domain) p)) :=
    (hc.tendsto _).comp hq
  rw [riemannianEDistOf_self] at hA
  have hB : Tendsto (fun n => ENNReal.ofReal (Cs * Real.sqrt (σs n - w))) atTop (𝓝 0) :=
    tendsto_ofReal_mul_sqrt_sub hlim Cs
  have hsum := (hA.add hB).add hy
  rw [add_zero, add_zero] at hsum
  refine edist_le_zero.1 (ge_of_tendsto hsum (Eventually.of_forall fun n => ?_))
  have hσw := (Φ.good (σs n) (hσQ n)).1
  have hW : edist (X.map w hw (q n)) y ≤ ENNReal.ofReal (Cs * Real.sqrt (σs n - w)) +
      wassersteinOnePrimal ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
        ⟨σs n, D.times_none hσw⟩ (hσ n) (Φ.map (σs n) (hσQ n) (q n)))
        (Measure.dirac y).toProbabilityMeasure := by
    rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
    refine (wassersteinOnePrimal_triangle _ _ _).trans (add_le_add ?_ le_rfl)
    have h' := X.kernel_le (q n) w hw (σs n) hσw (hσ n)
    rwa [X.map_eq_apply (hσQ n) hσw] at h'
  calc edist (X.map w hw p) y ≤ edist (X.map w hw p) (X.map w hw (q n)) +
        edist (X.map w hw (q n)) y := edist_triangle _ _ _
    _ ≤ _ := add_le_add (X.edist_le hw _ _) hW
    _ = _ := by ring

open DifferentialGeometry.Geometry.Riemannian in
/-- **Claim 9.23.5(b) from a time of `Q`, for `H'`-centers, with explicit constants**, `H' ≥ H`
(R-AIR / L7-W UC-E): if `KernelSpeedLE D Ca` and `Ca > 0`, the statement of
`KernelExtension.exists_map_eq_of_isHCenter_of_mem` holds with
`C₁ = extensionCentreConstOfMem H' Ca` and `δ₁ = extensionCentreTimeOfMem H' Ca ρ₀`, that is,
`C₁ = 16 Ca + 16 Cg + 1` and `δ₁ = min (δg / 2) ((ρ₀ / (2 (4 Ca + 4 Cg + 1)))²)`, where
`Cg = limitCentreConst H'' Ca`, `δg = limitCentreTime H'' Ca ρ₀`, `H'' = centreStepH H'`. The proof
is that of `KernelExtension.exists_map_eq_of_isHCenter_of_mem`. -/
theorem exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE (X : KernelExtension Φ Cs) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) {H' : ℝ≥0} (hHH' : H ≤ H') :
    ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < extensionCentreTimeOfMem.{u} H' Ca D.ρ₀ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (extensionCentreConstOfMem.{u} H' Ca * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (extensionCentreConstOfMem.{u} H' Ca * Real.sqrt (w₂ - w₁))) ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩ ⟨w₂, D.times_none h₂⟩ h
          y₂ (Φ.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (extensionCentreConstOfMem.{u} H' Ca * Real.sqrt (w₂ - w₁)) := by
  have hH : (P none).flow.IsHConcentrated H' := D.isHConcentrated_none.mono hHH'
  have hH''coe := coe_centreStepH H'
  have hH'H'' := le_centreStepH H'
  have hg := Φ.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE hW hCa (hHH'.trans hH'H'')
  have hk := Φ.riemannianEDistOf_le_of_lt_of_kernelSpeedLE hW hCa
  have hCg := limitCentreConst_pos.{u} (H := centreStepH H') hCa.le
  unfold extensionCentreConstOfMem extensionCentreTimeOfMem
  set H'' : ℝ≥0 := centreStepH H' with hH''def
  set Cg := limitCentreConst.{u} H'' Ca with hCgdef
  set δg := limitCentreTime.{u} H'' Ca D.ρ₀ with hδgdef
  have hρ₀ := D.ρ₀_pos
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  intro w₁ h₁ w₂ h₂ h hδ p₁ hK hKs y₂ hy
  have g₁ := (Φ.good w₁ h₁).1
  rcases h.eq_or_lt with heq | hlt
  · -- equal times: the `H'`-center is the point itself
    subst heq
    refine ⟨p₁, ?_, by rw [riemannianEDistOf_self]; exact bot_le⟩
    rw [X.map_eq_apply h₁ h₂ p₁]
    exact ((P none).flow.isHCenter_same_time_iff H' ⟨w₁, D.times_none h₂⟩ y₂
      (Φ.map w₁ h₁ p₁)).1 hy
  set C₁ := 16 * Ca + 16 * Cg + 1 with hC₁
  have hΔ : 0 < w₂ - w₁ := sub_pos.2 hlt
  set a := Real.sqrt (w₂ - w₁) with ha_def
  have ha : 0 < a := Real.sqrt_pos.2 hΔ
  have hCka : 0 < Ca * a := mul_pos hCa ha
  have hCga : 0 < Cg * a := mul_pos hCg ha
  have hC₁a : C₁ * a = 16 * (Ca * a) + 16 * (Cg * a) + a := by rw [hC₁]; ring
  have hasmall : a * (4 * Ca + 4 * Cg + 1) < D.ρ₀ / 2 := by
    have h1 : w₂ - w₁ < (D.ρ₀ / (2 * (4 * Ca + 4 * Cg + 1))) ^ 2 :=
      hδ.trans_le (min_le_right _ _)
    have h2 : a < D.ρ₀ / (2 * (4 * Ca + 4 * Cg + 1)) := (Real.sqrt_lt' (by positivity)).2 h1
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have hδg' : w₂ - w₁ < δg / 2 := hδ.trans_le (min_le_left _ _)
  -- the `g'_{w₂}`-ball of radius `2 Cg a` lies in the `g'_{w₁}`-ball of radius `C₁ a`
  have hcond₁ : 2 * Cg * a ≤ D.ρ₀ / 2 := by linarith
  have hcond₂ : 2 * Ca * a + 2 * Cg * a < D.ρ₀ := by linarith
  have hcond₃ : 4 * (2 * Ca * a + 2 * Cg * a) < C₁ * a := by linarith
  have hB₂ : riemannianBallOf (D.limitMetric w₂) (p₁ : L.domain) (2 * Cg * a) ⊆
      riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₁ * a) := by
    intro q hq
    have h' := hk w₁ h₁ w₂ h₂ h p₁ (subset_closure p₁.2) (2 * Cg * a) (C₁ * a) hcond₁ hcond₂
      hcond₃ hK q hq
    exact h'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hK₂ : IsCompact (closure (riemannianBallOf (D.limitMetric w₂) (p₁ : L.domain)
      (2 * Cg * a))) := hK.of_isClosed_subset isClosed_closure (closure_mono hB₂)
  have hM3 := D.eventually_riemannianEDistOf_limitMetric_le h₂ (p₁ : L.domain) hK₂ (c := 3 / 4)
    (ρ' := 3 / 2 * Cg * a) (by norm_num) (by norm_num) (by linarith)
  -- times of `Q` after `w₂`, and Proposition 3.34(f) at `y₂`
  have hT : (w₂ + D.hi) / 2 ∈ Ioo D.lo D.hi := ⟨by linarith [h₂.1, h₂.2], by linarith [h₂.2]⟩
  have hw₂T : w₂ < (w₂ + D.hi) / 2 := by linarith [h₂.2]
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_right h₂ hw₂T
  have hσw (n : ℕ) : σs n ∈ Ioo D.lo D.hi := (Φ.good (σs n) (hσQ n)).1
  obtain ⟨wT⟩ := (P none).nonempty_slice ⟨(w₂ + D.hi) / 2, D.times_none hT⟩
  obtain ⟨yy, hyy⟩ := (P none).flow.exists_tendsto_kernel_dirac_of_sliceSupport_of_terminal hH
    (fun n => ⟨σs n, D.times_none (hσw n)⟩) ⟨w₂, D.times_none h₂⟩
    ⟨(w₂ + D.hi) / 2, D.times_none hT⟩ hw₂T (fun n => (hσ n).1.le) (fun n => (hσ n).2.le) hlim
    wT y₂ (by rw [(P none).sliceSupport_eq_univ]; exact mem_univ _)
  have hsqrt : Tendsto (fun n => Real.sqrt (σs n - w₁)) atTop (𝓝 a) :=
    (Real.continuous_sqrt.tendsto _).comp (hlim.sub_const w₁)
  have hE₁ : ∀ᶠ n in atTop, σs n < 2 * w₂ - w₁ := hlim.eventually (gt_mem_nhds (by linarith))
  have hE₂ : ∀ᶠ n in atTop, Real.sqrt (σs n - w₁) < 9 / 8 * a :=
    hsqrt.eventually (gt_mem_nhds (by linarith))
  have hE₃ := hyy.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 ha))
  have hE₄ := hlim.eventually hM3
  -- the preimages of the approximants
  have hkey : ∀ᶠ n in atTop, ∃ p : D.space,
      (p : L.domain) ∈ closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₁ * a)) ∧
      Φ.map (σs n) (hσQ n) p = yy n ∧
      riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p ≤
        ENNReal.ofReal (3 / 2 * Cg * a) := by
    filter_upwards [hE₁, hE₂, hE₃, hE₄] with n hn₁ hn₂ hn₃ hn₄
    have hle₁ : w₁ ≤ σs n := h.trans (hσ n).1.le
    have hb' : 0 ≤ Real.sqrt (σs n - w₁) := Real.sqrt_nonneg _
    have hab : a ≤ Real.sqrt (σs n - w₁) := Real.sqrt_le_sqrt (by linarith [(hσ n).1])
    have hn₂' : Cg * Real.sqrt (σs n - w₁) < Cg * (9 / 8 * a) := mul_lt_mul_of_pos_left hn₂ hCg
    have hn₂'' : Ca * Real.sqrt (σs n - w₁) < Ca * (9 / 8 * a) :=
      mul_lt_mul_of_pos_left hn₂ hCa
    -- `φ_{∞,w₁}(p₁)` is an `H''`-center of `yy n`
    have hW₁ : wassersteinOnePrimal (Measure.dirac (Φ.map w₁ h₁ p₁)).toProbabilityMeasure
        ((P none).flow.kernelProbability ⟨w₁, D.times_none g₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂) ≤
        ENNReal.ofReal (Real.sqrt H' * Real.sqrt (σs n - w₁)) := by
      refine ((P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ h hy).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sqrt_mul (NNReal.coe_nonneg H')]
      exact mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)
    have hW₂ : wassersteinOnePrimal (Measure.dirac y₂).toProbabilityMeasure
        ((P none).flow.kernelProbability ⟨w₂, D.times_none h₂⟩ ⟨σs n, D.times_none (hσw n)⟩
          (hσ n).1.le (yy n)) ≤ ENNReal.ofReal (1 * Real.sqrt (σs n - w₁)) := by
      rw [wassersteinOnePrimal_comm, one_mul]
      exact hn₃.le.trans (ENNReal.ofReal_le_ofReal hab)
    have hcen : (P none).flow.IsHCenter H'' ⟨w₁, D.times_none g₁⟩ ⟨σs n, D.times_none (hσw n)⟩
        hle₁ (yy n) (Φ.map w₁ h₁ p₁) :=
      (P none).flow.isHCenter_of_wassersteinOnePrimal_le hH h (hσ n).1.le (Real.sqrt_nonneg _)
        zero_le_one hW₁ hW₂ (le_of_eq (by rw [hH''coe]; ring))
    -- Claim 9.23.4(g) for `H''`-centers between `w₁` and `σs n`
    have hCgle : Cg * Real.sqrt (σs n - w₁) ≤ C₁ * a := by linarith
    have hsub : closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (Cg * Real.sqrt (σs n - w₁))) ⊆
        closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₁ * a)) :=
      closure_mono (riemannianBallOf_mono _ _ hCgle)
    obtain ⟨p, hp, hdp⟩ := hg w₁ h₁ (σs n) (hσQ n) hle₁ (by linarith) p₁
      (hK.of_isClosed_subset isClosed_closure hsub) (hsub.trans hKs) (yy n) hcen
    -- `p` stays in the compact closure of the `g'_{w₁}`-ball
    have hdp' : riemannianEDistOf (D.limitMetric (σs n)) (p₁ : L.domain) p <
        ENNReal.ofReal (2 * Cg * a) :=
      hdp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    have hd₁ := hk w₁ h₁ (σs n) (hσw n) hle₁ p₁ (subset_closure p₁.2) (2 * Cg * a) (C₁ * a)
      hcond₁ (by linarith) (by linarith) hK p hdp'
    have hpB : (p : L.domain) ∈ riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₁ * a) :=
      hd₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    -- the distance at `w₂`
    have hdp'' : riemannianEDistOf (D.limitMetric (σs n)) (p₁ : L.domain) p <
        ENNReal.ofReal (3 / 4 * (3 / 2 * Cg * a)) :=
      hdp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    refine ⟨p, subset_closure hpB, hp, (hn₄ p hdp'').trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have ht := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCg.le hb') hdp
    rw [div_le_iff₀ (by norm_num)]
    linarith
  -- a cluster point of the preimages
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hkey
  choose q hqK hqmap hqd using fun m => hN₀ (m + N₀) le_add_self
  obtain ⟨p₂, hp₂K, φ', hφ', hconv⟩ := hK.tendsto_subseq (x := fun m => ((q m : D.space) :
    L.domain)) hqK
  have hp₂s : p₂ ∈ D.space := hKs hp₂K
  have hidx : Tendsto (fun i => φ' i + N₀) atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hφ'.tendsto_atTop
  refine ⟨⟨p₂, hp₂s⟩, ?_, ?_⟩
  · -- the cluster point is a preimage of `y₂`
    refine X.map_eq_of_tendsto h₂ (σs := fun i => σs (φ' i + N₀)) (fun i => hσQ _)
      (fun i => (hσ _).1.le) (hlim.comp hidx) (q := fun i => q (φ' i)) (p := ⟨p₂, hp₂s⟩) hconv
      y₂ ?_
    refine (hyy.comp hidx).congr fun i => ?_
    simp only [Function.comp_apply]
    rw [hqmap (φ' i)]
  · -- the distance bound passes to the limit
    have hclosed : IsClosed {x : L.domain | riemannianEDistOf (D.limitMetric w₂)
        (p₁ : L.domain) x ≤ ENNReal.ofReal (3 / 2 * Cg * a)} :=
      isClosed_le (continuous_riemannianEDist _ _) continuous_const
    have hp₂ := hclosed.mem_of_tendsto hconv (Eventually.of_forall fun i => hqd (φ' i))
    exact hp₂.trans (ENNReal.ofReal_le_ofReal (by linarith))

open DifferentialGeometry.Geometry.Riemannian in
/-- **Claim 9.23.5(b) from a time of `Q`, for `H'`-centers**, `H' ≥ H`: there are `C₁, δ₁ > 0`
such that for `w₁ ∈ Q`, `w₂` in the window with `0 ≤ w₂ - w₁ < δ₁`, and `p₁ ∈ M'` whose
`g'_{w₁}`-ball `B(p₁, C₁ √(w₂ - w₁))` has compact closure in `M'`: if `φ_{∞,w₁}(p₁)` is an
`H'`-center of `y₂ ∈ X^∞_{w₂}`, then `y₂ = φ_{∞,w₂}(p₂)` with `d_{g'_{w₂}}(p₁, p₂) ≤ C₁ √(w₂ - w₁)`.
For `w₂ ∉ Q` this is the paper's second case: approximants of `y₂` at later times of `Q`
(Proposition 3.34(f)), Claim 9.23.4(g) for `H''`-centers, compactness and a limit. Corollary of
`KernelExtension.exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE`, with
`Ca = kspeedConst H (4 (hi - lo)/ρ₀²)`. -/
theorem exists_map_eq_of_isHCenter_of_mem (X : KernelExtension Φ Cs) {H' : ℝ≥0} (hHH' : H ≤ H') :
    ∃ C₁ δ₁ : ℝ, 0 < C₁ ∧ 0 < δ₁ ∧ ∀ w₁ (h₁ : w₁ ∈ Φ.Q) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < δ₁ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (C₁ * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₁ * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none (Φ.good w₁ h₁).1⟩ ⟨w₂, D.times_none h₂⟩ h
          y₂ (Φ.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (C₁ * Real.sqrt (w₂ - w₁)) := by
  have hW := D.kernelSpeedLE_kspeedConst le_rfl
  have hCa := kspeedConst_pos.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2)
  exact ⟨extensionCentreConstOfMem.{u} H' _, extensionCentreTimeOfMem.{u} H' _ D.ρ₀,
    extensionCentreConstOfMem_pos hCa.le, extensionCentreTimeOfMem_pos hCa.le D.ρ₀_pos,
    X.exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE hW hCa hHH'⟩

/-- **Claim 9.23.5(b) for `H'`-centers with explicit constants**, `H' ≥ H`, at all times of the
window (R-AIR / L7-W UC-E): if `KernelSpeedLE D Ca` and `Ca > 0`, then for `w₁ ≤ w₂` in the window
with `w₂ - w₁ < δ₂` and `p₁ ∈ M'` whose `g'_{w₁}`-ball `B(p₁, C₂ √(w₂ - w₁))` has compact closure
in `M'`: if `φ_{∞,w₁}(p₁)` is an `H'`-center of `y₂ ∈ X^∞_{w₂}`, then `y₂ = φ_{∞,w₂}(p₂)` for some
`p₂ ∈ M'` with `d_{g'_{w₂}}(p₁, p₂) ≤ C₂ √(w₂ - w₁)`, where `C₂ = extensionCentreConst H' Ca` and
`δ₂ = extensionCentreTime H' Ca ρ₀` (`2 C₁ + 1` and `δ₁` of
`exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE` for `H₂`-centers, `H₂ = centreStepH H'`). The
constants depend only on `H'`, `Ca` and `ρ₀`; with `Realization.kernelSpeedLE_kspeedConst`,
`Ca = kspeedConst H A'` for every `A' ≥ 4 (hi - lo)/ρ₀²`. The proof is that of
`KernelExtension.exists_map_eq_of_isHCenter_of_le`. -/
theorem exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE (X : KernelExtension Φ Cs) {Ca : ℝ}
    (hW : D.KernelSpeedLE Ca) (hCa : 0 < Ca) {H' : ℝ≥0} (hHH' : H ≤ H') :
    ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < extensionCentreTime.{u} H' Ca D.ρ₀ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (extensionCentreConst.{u} H' Ca * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (extensionCentreConst.{u} H' Ca * Real.sqrt (w₂ - w₁))) ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
          (X.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (extensionCentreConst.{u} H' Ca * Real.sqrt (w₂ - w₁)) := by
  have hH := D.isHConcentrated_none.mono hHH'
  have hH₂coe := coe_centreStepH H'
  have hH'H₂ := le_centreStepH H'
  have hb := X.exists_map_eq_of_isHCenter_of_mem_of_kernelSpeedLE hW hCa (hHH'.trans hH'H₂)
  have hC₁ := extensionCentreConstOfMem_pos.{u} (H := centreStepH H') hCa.le
  unfold extensionCentreConst extensionCentreTime
  set H₂ : ℝ≥0 := centreStepH H' with hH₂def
  set C₁ := extensionCentreConstOfMem.{u} H₂ Ca with hC₁def
  set δ₁ := extensionCentreTimeOfMem.{u} H₂ Ca D.ρ₀ with hδ₁def
  intro w₁ h₁ w₂ h₂ h hδ p₁ hK hKs y₂ hy
  rcases h.eq_or_lt with heq | hlt
  · -- equal times
    subst heq
    exact ⟨p₁, ((P none).flow.isHCenter_same_time_iff H' ⟨w₁, D.times_none h₂⟩ y₂
      (X.map w₁ h₂ p₁)).1 hy, by rw [riemannianEDistOf_self]; exact bot_le⟩
  have hΔ : 0 < w₂ - w₁ := sub_pos.2 hlt
  set a := Real.sqrt (w₂ - w₁) with ha_def
  have ha : 0 < a := Real.sqrt_pos.2 hΔ
  have hC₁a : 0 < C₁ * a := mul_pos hC₁ ha
  have hM3 := D.eventually_riemannianEDistOf_limitMetric_le h₁ (p₁ : L.domain) hK (c := 3 / 4)
    (ρ' := 3 / 2 * C₁ * a) (by norm_num) (by norm_num) (by linarith)
  -- times of `Q` before `w₁`
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_left h₁ h₁.1
  have hsqrt : Tendsto (fun n => Real.sqrt (w₂ - σs n)) atTop (𝓝 a) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hlim)
  have hsqrt₀ : Tendsto (fun n => Cs * Real.sqrt (w₁ - σs n)) atTop (𝓝 0) := by
    have h' := ((Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := w₁)).sub hlim)).const_mul Cs
    rwa [sub_self, Real.sqrt_zero, mul_zero] at h'
  have hdiff : Tendsto (fun n => w₂ - σs n) atTop (𝓝 (w₂ - w₁)) := tendsto_const_nhds.sub hlim
  obtain ⟨n, hn₁, hn₂, hn₃, hn₄⟩ := ((hlim.eventually hM3).and ((hsqrt.eventually (gt_mem_nhds
    (show a < 9 / 8 * a by linarith))).and ((hsqrt₀.eventually (gt_mem_nhds ha)).and
      (hdiff.eventually (gt_mem_nhds hδ))))).exists
  have hv := hσQ n
  have hvw := (Φ.good (σs n) hv).1
  have hv₁ : σs n < w₁ := (hσ n).2
  have hv₂ : σs n ≤ w₂ := hv₁.le.trans h
  have hab : a ≤ Real.sqrt (w₂ - σs n) := Real.sqrt_le_sqrt (by linarith)
  have hn₂' : C₁ * Real.sqrt (w₂ - σs n) < C₁ * (9 / 8 * a) := mul_lt_mul_of_pos_left hn₂ hC₁
  -- `φ_{∞,σ}(p₁)` is an `H₂`-center of `y₂`
  have hW₁ : wassersteinOnePrimal (Measure.dirac (Φ.map (σs n) hv p₁)).toProbabilityMeasure
      ((P none).flow.kernelProbability ⟨σs n, D.times_none hvw⟩ ⟨w₁, D.times_none h₁⟩ hv₁.le
        (X.map w₁ h₁ p₁)) ≤ ENNReal.ofReal (1 * Real.sqrt (w₂ - σs n)) := by
    rw [← X.map_eq_apply hv hvw, one_mul]
    exact (X.kernel_le p₁ (σs n) hvw w₁ h₁ hv₁.le).trans
      (ENNReal.ofReal_le_ofReal (hn₃.le.trans hab))
  have hW₂ : wassersteinOnePrimal (Measure.dirac (X.map w₁ h₁ p₁)).toProbabilityMeasure
      ((P none).flow.kernelProbability ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂) ≤
      ENNReal.ofReal (Real.sqrt H' * Real.sqrt (w₂ - σs n)) := by
    refine ((P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ h hy).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_mul (NNReal.coe_nonneg H')]
    exact mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)
  have hcen : (P none).flow.IsHCenter H₂ ⟨σs n, D.times_none hvw⟩ ⟨w₂, D.times_none h₂⟩ hv₂ y₂
      (Φ.map (σs n) hv p₁) :=
    (P none).flow.isHCenter_of_wassersteinOnePrimal_le hH hv₁.le h zero_le_one
      (Real.sqrt_nonneg _) hW₁ hW₂ (le_of_eq (by rw [hH₂coe]; ring))
  -- the ball at `σs n` lies in the compact ball at `w₁`
  have hball : riemannianBallOf (D.limitMetric (σs n)) (p₁ : L.domain)
      (C₁ * Real.sqrt (w₂ - σs n)) ⊆
      riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) ((2 * C₁ + 1) * a) := by
    intro q hq
    have hq₀ : riemannianEDistOf (D.limitMetric (σs n)) (p₁ : L.domain) q <
        ENNReal.ofReal (C₁ * Real.sqrt (w₂ - σs n)) := hq
    have hq' : riemannianEDistOf (D.limitMetric (σs n)) (p₁ : L.domain) q <
        ENNReal.ofReal (3 / 4 * (3 / 2 * C₁ * a)) :=
      hq₀.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have ht := ENNReal.toReal_lt_of_lt_ofReal hq₀
    refine (hn₁ q hq').trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_)
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have hKv : IsCompact (closure (riemannianBallOf (D.limitMetric (σs n)) (p₁ : L.domain)
      (C₁ * Real.sqrt (w₂ - σs n)))) := hK.of_isClosed_subset isClosed_closure (closure_mono hball)
  obtain ⟨p₂, hp₂, hd⟩ := hb (σs n) hv w₂ h₂ hv₂ hn₄ p₁ hKv ((closure_mono hball).trans hKs) y₂
    hcen
  exact ⟨p₂, hp₂, hd.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **Claim 9.23.5(b) for `H'`-centers**, `H' ≥ H`, at all times of the window: there are
`C₂, δ₂ > 0` (depending on `H'`) such that for `w₁ ≤ w₂` in the window with `w₂ - w₁ < δ₂` and
`p₁ ∈ M'` whose `g'_{w₁}`-ball `B(p₁, C₂ √(w₂ - w₁))` has compact closure in `M'`: if
`φ_{∞,w₁}(p₁)` is an `H'`-center of `y₂ ∈ X^∞_{w₂}`, then `y₂ = φ_{∞,w₂}(p₂)` for some `p₂ ∈ M'`
with `d_{g'_{w₂}}(p₁, p₂) ≤ C₂ √(w₂ - w₁)`. The time `w₁` is approximated from below by times
`t' ∈ Q`, at which `φ_{∞,t'}(p₁)` is an `H₂`-center of `y₂`, `H₂ = (3 √H' + 1)²`. Corollary of
`KernelExtension.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE`, with
`Ca = kspeedConst H (4 (hi - lo)/ρ₀²)`: `C₂ = extensionCentreConst H' Ca`,
`δ₂ = extensionCentreTime H' Ca ρ₀`. -/
theorem exists_map_eq_of_isHCenter_of_le (X : KernelExtension Φ Cs) {H' : ℝ≥0} (hHH' : H ≤ H') :
    ∃ C₂ δ₂ : ℝ, 0 < C₂ ∧ 0 < δ₂ ∧ ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < δ₂ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (C₂ * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₂ * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H' ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
          (X.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (C₂ * Real.sqrt (w₂ - w₁)) := by
  have hW := D.kernelSpeedLE_kspeedConst le_rfl
  have hCa := kspeedConst_pos.{u} H (4 * (D.hi - D.lo) / D.ρ₀ ^ 2)
  exact ⟨extensionCentreConst.{u} H' _, extensionCentreTime.{u} H' _ D.ρ₀,
    extensionCentreConst_pos hCa.le, extensionCentreTime_pos hCa.le D.ρ₀_pos,
    X.exists_map_eq_of_isHCenter_of_le_of_kernelSpeedLE hW hCa hHH'⟩

/-- **Claim 9.23.5(b)** for all times of the window: there are `C₂, δ₂ > 0` such that for
`w₁ ≤ w₂` in the window with `w₂ - w₁ < δ₂` and `p₁ ∈ M'` whose `g'_{w₁}`-ball
`B(p₁, C₂ √(w₂ - w₁))` has compact closure in `M'`: if `φ_{∞,w₁}(p₁)` is an `H`-center of
`y₂ ∈ X^∞_{w₂}`, then `y₂ = φ_{∞,w₂}(p₂)` for some `p₂ ∈ M'` with
`d_{g'_{w₂}}(p₁, p₂) ≤ C₂ √(w₂ - w₁)`. -/
theorem exists_map_eq_of_isHCenter (X : KernelExtension Φ Cs) :
    ∃ C₂ δ₂ : ℝ, 0 < C₂ ∧ 0 < δ₂ ∧ ∀ w₁ (h₁ : w₁ ∈ Ioo D.lo D.hi) w₂ (h₂ : w₂ ∈ Ioo D.lo D.hi)
      (h : w₁ ≤ w₂), w₂ - w₁ < δ₂ → ∀ p₁ : D.space,
      IsCompact (closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain)
        (C₂ * Real.sqrt (w₂ - w₁)))) →
      closure (riemannianBallOf (D.limitMetric w₁) (p₁ : L.domain) (C₂ * Real.sqrt (w₂ - w₁)))
        ⊆ D.space →
      ∀ y₂ : (P none).flow.Slice ⟨w₂, D.times_none h₂⟩,
        (P none).flow.IsHCenter H ⟨w₁, D.times_none h₁⟩ ⟨w₂, D.times_none h₂⟩ h y₂
          (X.map w₁ h₁ p₁) →
        ∃ p₂ : D.space, X.map w₂ h₂ p₂ = y₂ ∧
          riemannianEDistOf (D.limitMetric w₂) (p₁ : L.domain) p₂ ≤
            ENNReal.ofReal (C₂ * Real.sqrt (w₂ - w₁)) :=
  X.exists_map_eq_of_isHCenter_of_le le_rfl

open DifferentialGeometry.Geometry.Metric in
/-- **Claim 9.23.5(c)**: `x_∞ = φ_{∞,t(x_∞)}(x')`, `x'` the centre of the limit domain. -/
theorem map_center (X : KernelExtension Φ Cs) :
    X.map xInf.time D.time_mem ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩ =
      (show (P none).flow.Slice ⟨xInf.time, D.times_none D.time_mem⟩ from xInf.point) := by
  have hH := D.isHConcentrated_none
  obtain ⟨Cf, hCf, hf⟩ := Φ.wassersteinOnePrimal_dirac_kernel_center_le
  set H₄ : ℝ≥0 := Real.toNNReal ((Cf + 2 * Real.sqrt H) ^ 2) with hH₄def
  have hH₄coe : (H₄ : ℝ) = (Cf + 2 * Real.sqrt H) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hHH₄ : H ≤ H₄ := by
    rw [← NNReal.coe_le_coe, hH₄coe]
    nlinarith [Real.sq_sqrt (NNReal.coe_nonneg H), Real.sqrt_nonneg (H : ℝ),
      mul_nonneg hCf.le (Real.sqrt_nonneg (H : ℝ)), sq_nonneg Cf]
  obtain ⟨C₄, δ₄, hC₄, hδ₄, hb⟩ := X.exists_map_eq_of_isHCenter_of_mem hHH₄
  set x' : D.space := ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩ with hx'
  have hT := D.time_mem
  -- a compact closed ball about the centre in `M'`, at the time `t(x_∞)`
  obtain ⟨r, hr, hrc, hrs⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    (D.limitMetric xInf.time) (x' : L.domain) (D.isOpen_space.mem_nhds x'.2)
  have hballK : riemannianBallOf (D.limitMetric xInf.time) (x' : L.domain) r ⊆
      riemannianClosedBallOf (D.limitMetric xInf.time) (x' : L.domain) r :=
    fun q (hq : riemannianEDistOf (D.limitMetric xInf.time) (x' : L.domain) q <
      ENNReal.ofReal r) => hq.le
  have hKT : IsCompact (closure (riemannianBallOf (D.limitMetric xInf.time) (x' : L.domain) r)) :=
    hrc.of_isClosed_subset isClosed_closure
      (closure_minimal hballK (isClosed_riemannianClosedBallOf _ _ _))
  have hM3 := D.eventually_riemannianEDistOf_limitMetric_le hT (x' : L.domain) hKT (c := 3 / 4)
    (ρ' := r / 2) (by norm_num) (by norm_num) (by linarith)
  -- times of `Q` before `t(x_∞)`
  obtain ⟨σs, hσQ, hσ, hlim⟩ := Φ.exists_seq_left hT hT.1
  have hsq : Tendsto (fun n => C₄ * Real.sqrt (xInf.time - σs n)) atTop (𝓝 0) := by
    have h' := ((Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := (xInf.time : ℝ))).sub hlim)).const_mul C₄
    rwa [sub_self, Real.sqrt_zero, mul_zero] at h'
  have hbound : ∀ᶠ n in atTop, edist (X.map xInf.time hT x')
      (show (P none).flow.Slice ⟨xInf.time, D.times_none hT⟩ from xInf.point) ≤
      ENNReal.ofReal (C₄ * Real.sqrt (xInf.time - σs n)) := by
    filter_upwards [hlim.eventually hM3,
      hsq.eventually (gt_mem_nhds (show (0 : ℝ) < 3 / 4 * (r / 2) by linarith)),
      hlim.eventually (lt_mem_nhds (show (xInf.time : ℝ) - δ₄ < xInf.time by linarith))]
      with n hn₁ hn₂ hn₃
    have hv := hσQ n
    have hvw := (Φ.good (σs n) hv).1
    have hvT : σs n < xInf.time := (hσ n).2
    -- `φ_{∞,σ}(x')` is an `H₄`-center of `x_∞`
    obtain ⟨z, hz⟩ := (P none).flow.exists_isHCenter hH ⟨σs n, D.times_none hvw⟩ xInf.time
      hvT.le xInf.point
    have hW₁ := hf (σs n) hv hvT
    have hW₂ : wassersteinOnePrimal ((P none).flow.kernelProbability ⟨σs n, D.times_none hvw⟩
          xInf.time hvT.le xInf.point) (Measure.dirac z).toProbabilityMeasure ≤
        ENNReal.ofReal (Real.sqrt H * Real.sqrt (xInf.time - σs n)) := by
      rw [wassersteinOnePrimal_comm, ← Real.sqrt_mul (NNReal.coe_nonneg H)]
      exact (P none).flow.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz
    have hed : edist (Φ.map (σs n) hv x') z ≤
        ENNReal.ofReal ((Cf + Real.sqrt H) * Real.sqrt (xInf.time - σs n)) := by
      rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
      refine (wassersteinOnePrimal_triangle _ _ _).trans ((add_le_add hW₁ hW₂).trans_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg hCf.le (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_mul]
    have hcen : (P none).flow.IsHCenter H₄ ⟨σs n, D.times_none hvw⟩
        ⟨xInf.time, D.times_none hT⟩ hvT.le xInf.point (Φ.map (σs n) hv x') :=
      (P none).flow.isHCenter_of_edist_le hvT.le hz (add_nonneg hCf.le (Real.sqrt_nonneg _)) hed
        (le_of_eq (by rw [hH₄coe]; ring))
    -- the ball at `σs n` lies in the compact closed ball at `t(x_∞)`
    have hball : riemannianBallOf (D.limitMetric (σs n)) (x' : L.domain)
        (C₄ * Real.sqrt (xInf.time - σs n)) ⊆
        riemannianClosedBallOf (D.limitMetric xInf.time) (x' : L.domain) r := by
      intro q hq
      have hq₀ : riemannianEDistOf (D.limitMetric (σs n)) (x' : L.domain) q <
          ENNReal.ofReal (C₄ * Real.sqrt (xInf.time - σs n)) := hq
      have hq' := hq₀.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hn₂)
      have ht := ENNReal.toReal_lt_of_lt_ofReal hq'
      refine (hn₁ q hq').trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hclK : closure (riemannianBallOf (D.limitMetric (σs n)) (x' : L.domain)
        (C₄ * Real.sqrt (xInf.time - σs n))) ⊆
        riemannianClosedBallOf (D.limitMetric xInf.time) (x' : L.domain) r :=
      closure_minimal hball (isClosed_riemannianClosedBallOf _ _ _)
    obtain ⟨x'', hx'', hd⟩ := hb (σs n) hv xInf.time hT hvT.le (by linarith) x'
      (hrc.of_isClosed_subset isClosed_closure hclK) (hclK.trans hrs) xInf.point hcen
    calc edist (X.map xInf.time hT x')
          (show (P none).flow.Slice ⟨xInf.time, D.times_none hT⟩ from xInf.point)
        = edist (X.map xInf.time hT x') (X.map xInf.time hT x'') := by rw [hx'']
      _ ≤ riemannianEDistOf (D.limitMetric xInf.time) (x' : L.domain) x'' := X.edist_le hT x' x''
      _ ≤ _ := hd
  have h0 := ge_of_tendsto (ENNReal.tendsto_ofReal hsq) hbound
  rw [ENNReal.ofReal_zero] at h0
  exact edist_le_zero.1 h0

end KernelExtension

/-- **Claim 9.23.5: existence** (**C**; quantifies over `Φ`, which exists under `MassPos`):
there are `Cs, δ > 0` and an extension of the limit maps of `Φ` to every time of the window with
(a), (b) for time differences `< δ`, and (c). -/
theorem LimitMap.exists_extension (Φ : LimitMap D) :
    ∃ Cs δ : ℝ, 0 < Cs ∧ 0 < δ ∧ Nonempty (Extension Φ Cs δ) := by
  obtain ⟨Ca, hCa, ⟨X⟩⟩ := Φ.exists_kernelExtension
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hb⟩ := X.exists_map_eq_of_isHCenter
  have hle₁ (x : ℝ) : Ca * Real.sqrt x ≤ max Ca C₂ * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hle₂ (x : ℝ) : C₂ * Real.sqrt x ≤ max Ca C₂ * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  refine ⟨max Ca C₂, δ₂, lt_max_of_lt_left hCa, hδ₂, ⟨⟨⟨X.map, X.map_eq,
    fun p w₁ h₁ w₂ h₂ h => (X.kernel_le p w₁ h₁ w₂ h₂ h).trans
      (ENNReal.ofReal_le_ofReal (hle₁ _))⟩,
    fun w₁ h₁ w₂ h₂ h hδ p₁ hK hKs y₂ hy => ?_, X.map_center⟩⟩⟩
  have hsub := closure_mono (riemannianBallOf_mono (D.limitMetric w₁) (p₁ : L.domain)
    (hle₂ (w₂ - w₁)))
  obtain ⟨p₂, hp₂, hd⟩ := hb w₁ h₁ w₂ h₂ h hδ p₁ (hK.of_isClosed_subset isClosed_closure hsub)
    (hsub.trans hKs) y₂ hy
  exact ⟨p₂, hp₂, hd.trans (ENNReal.ofReal_le_ofReal (hle₂ _))⟩

namespace Extension

variable {Φ : LimitMap D} {Cs δ : ℝ}

/-- **Claim 9.23.5: uniqueness**: any two extensions, for any constants, agree at every time of
the window. -/
theorem map_unique {Cs' δ' : ℝ} (X : Extension Φ Cs δ) (X' : Extension Φ Cs' δ') :
    ∀ w (hw : w ∈ Ioo D.lo D.hi), X.map w hw = X'.map w hw :=
  fun _ hw => X.toKernelExtension.map_unique X'.toKernelExtension hw

/-- The maps of Claim 9.23.5 are `1`-Lipschitz for `d_{g'_w}` at every time `w` of the
window. -/
theorem edist_le (X : Extension Φ Cs δ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) (p q : D.space) :
    edist (X.map w hw p) (X.map w hw q) ≤ riemannianEDistOf (D.limitMetric w) (p : L.domain) q :=
  X.toKernelExtension.edist_le hw p q

/-- The maps of Claim 9.23.5 are continuous at every time of the window. -/
theorem continuous_map (X : Extension Φ Cs δ) {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    Continuous (X.map w hw) :=
  X.toKernelExtension.continuous_map hw

end Extension

end Lemma923Map

end Bamler.MetricFlow.SmoothConvergence
