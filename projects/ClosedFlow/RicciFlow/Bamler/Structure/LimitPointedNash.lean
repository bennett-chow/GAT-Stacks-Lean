/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedFLimitPresentation
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelExamples

/-! # The pointed Nash entropy at a point of a metric flow (skeleton node D02)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`:
- the subsection `subsec_Nash_in_limit_intro` (l.607–613): for `x ∈ 𝒳_t` and `s < t`,
  `dν_{x;s} = K(x;·) dg_s` on `R_s` and `ν_{x;s}(S_s) = 0`; writing
  `K(x;·) = (4πτ)^{-n/2} e^{-f}` on `R_s`, `τ = t - s`,
  `𝒩_x(τ) := ∫_{R_s} f dν_{x;s} - n/2`;
- Subsection 15.1 (`subsec_setup_limit`, l.4531–4539): the same definition for every `x ∈ 𝒳`,
  `τ > 0`, with `K(x;·) =: (4πτ_x)^{-n/2} e^{-f_x}`, "where integration is only performed over
  the regular part and `R_{𝔱(x) - τ}` may a priori be empty";
- theorems `Thm_NN_pass_to_limit` (l.616–620) and `Thm_NN_in_limit` (l.5245–5258, proof
  l.5273–5302): `lim 𝒩_{x'_i,t'_i}(r²) = 𝒩_{x'_∞}(r²)` for
  `(x'_i,t'_i) → x'_∞` within `𝔉`, when `[t'_∞ - r², t'_∞] ⊆ I_∞` and
  `ν_{x'_∞; t'_∞ - r²}(S*_{t'_∞ - r²}) = 0` (eq. `eq_dnu_SS_0_condition`, l.5250);
- the smooth definition (subsection `subsec_NN_WW`, l.1838–1847):
  `𝒩_{x_0,t_0}(τ) = ∫ f dν - n/2` with `dν = (4πτ)^{-n/2} e^{-f} dg` the conjugate heat kernel.

Bamler II (`synthflow31-arxiv-2.tex`) supplies the heat kernel `K` of a metric flow on its
regular part (journal Theorem 9.12(f), Definition 9.14), which is the repository's
`Bamler.MetricFlow.regularPartHeatKernel`.

## Design

* **Which definition.** Bamler defines `𝒩_x(τ)` intrinsically, through the heat kernel `K(x;·)`
  on the regular part of `𝒳`, not as a limit of the rows' entropies; the convergence is a theorem
  (`Thm_NN_in_limit`(a)). So `limitPointedNash F n x τ` is the intrinsic formula on any metric
  flow `F`: with `s = 𝔱(x) - τ` and `f_x = -log K(x;·) - (n/2) log(4πτ)`,
  `𝒩_x(τ) = ∫_{R_s} f_x dν_{x;s} - n/2`. Integration is over `R_s` against `ν_{x;s}` itself, so
  no global volume measure on `R_s` is needed (the repository's `dg_s` is only chart-wise).
* **Conventions.** The kernel is `K(x;y)` with `x` later (`regularPartHeatKernel F x y`), as
  in `pointedNashEntropy g K s t x = -∫ K x t y s log K x t y s dg_s - (n/2) log(4π(t-s)) - n/2`.
  The dimension `n` is a parameter: a metric flow does not carry it. For the `𝔽`-limit of rows
  modelled on `E`, `n = finrank ℝ E`.
* **Junk values.** `0` when `τ ≤ 0` or `𝔱(x) - τ ∉ I`. Bamler's `𝒩_x(0)` is a limit
  (l.624), not this value. A non-integrable `f_x` gives the Bochner value `0` for the integral.

## Results

* `limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn` (**model test, proved**): on the metric
  flow of a smooth Ricci flow on a closed `n`-manifold over a left-open interval, the definition
  is the smooth `pointedNashEntropy`.
* `LimitPointedNashConvergenceStatement` (**the characterization**, `Thm_NN_in_limit`(a), row
  side the smooth `pointedNashEntropy`), closed by `limitPointedNashConvergence_of_children` over
  `RowLimitPointedNashStatement` (the definition on the rows' support pairs is the smooth one)
  and `LimitPointedNashFlowConvergenceStatement` (the convergence with `limitPointedNash` on both
  sides).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal
universe u uE

namespace RicciFlow.Bamler.Structure

section Definition

variable {I : Set ℝ}

/-- The regular slice `R_s = R ∩ 𝒳_s`, as a subset of the slice `𝒳_s`. -/
def regularSlice (F : MetricFlow.{u} I) (s : I) : Set (F.Slice s) :=
  {y | (⟨s, y⟩ : F.SpaceTime) ∈ F.regularPart}

/-- **The pointed Nash entropy `𝒩_x(τ)` at a point of a metric flow** (skeleton node D02;
Bamler III, `subsec_Nash_in_limit_intro`, l.607–613, and Subsection 15.1, l.4531–4539). With
`s = 𝔱(x) - τ`, the heat kernel `K(x;·)` on `R_s` (`regularPartHeatKernel F x`, Bamler II,
Theorem 9.12(f), first argument the later point) and
`f_x = -log K(x;·) - (n/2) log(4πτ)`, so that `K(x;·) = (4πτ)^{-n/2} e^{-f_x}`:
`𝒩_x(τ) = ∫_{R_s} f_x dν_{x;s} - n/2`, integrating only over the regular slice. The sign and
normalisation are those of `pointedNashEntropy` (see
`limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn`). Junk value `0` if `τ ≤ 0` or
`𝔱(x) - τ ∉ I`. -/
def limitPointedNash (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) (τ : ℝ) : ℝ :=
  open scoped Classical in
  if h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I then
    (∫ y in regularSlice F ⟨_, h.2⟩,
        (-Real.log (F.regularPartHeatKernel x ⟨⟨_, h.2⟩, y⟩) -
          (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      ∂F.kernel ⟨_, h.2⟩ x.time (show (x.time : ℝ) - τ ≤ x.time from sub_le_self _ h.1.le)
        x.point) - (n : ℝ) / 2
  else 0

/-- The junk value for `τ ≤ 0`. -/
theorem limitPointedNash_of_nonpos (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) {τ : ℝ}
    (hτ : τ ≤ 0) : limitPointedNash F n x τ = 0 := by
  rw [limitPointedNash, dite_eq_right_of_eq_false (eq_false fun h => (not_lt.2 hτ) h.1)]

/-- The junk value when `𝔱(x) - τ` is not a time of the flow. -/
theorem limitPointedNash_of_not_mem (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) {τ : ℝ}
    (hs : (x.time : ℝ) - τ ∉ I) : limitPointedNash F n x τ = 0 := by
  rw [limitPointedNash, dite_eq_right_of_eq_false (eq_false fun h => hs h.2)]

end Definition

/-! ## The model test: smooth Ricci flows -/

/-- The entropy integral against a probability measure with a positive continuous density. -/
private theorem integral_neg_log_sub_of_withDensity {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] (hX : OpensMeasurableSpace X) (ν vol : Measure X)
    (hν1 : IsProbabilityMeasure ν)
    {k : X → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hν : ν = vol.withDensity fun y => ENNReal.ofReal (k y)) (c : ℝ) :
    ∫ y, (-Real.log (k y) - c) ∂ν = -(∫ y, k y * Real.log (k y) ∂vol) - c := by
  have := hX
  have hlog : Continuous fun p => Real.log (k p) := hk.log fun p => (hpos p).ne'
  have hint : Integrable (fun p => Real.log (k p)) ν :=
    hlog.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  rw [integral_sub (f := fun y => -Real.log (k y)) (g := fun _ => c) hint.neg (integrable_const c),
    integral_neg, integral_const]
  simp only [probReal_univ, one_smul]
  rw [hν, integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun p => (ENNReal.ofReal (k p)).toReal • Real.log (k p)) =
      fun p => k p * Real.log (k p) := by
    funext p
    rw [ENNReal.toReal_ofReal (hpos p).le, smul_eq_mul]
  rw [hfun]

section Model

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}

private theorem neZero_finrank_euclideanSpace_d02 :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

attribute [local instance] neZero_finrank_euclideanSpace_d02 borelOf

private local instance : BorelSpace M := ⟨rfl⟩

variable (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t) (hrf : IsRicciFlowOn g J)
  (hg : ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d, MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
  (hK : ∀ c ∈ J, ∀ d ∈ J, c ≤ d → IsEvolvingHeatKernel g c d K)
  (hsrf : IsSuperRicciFlowOn g (interior J))

include hJl hrf in
/-- **Model test.** On the metric flow of a smooth Ricci flow `(M, (g_t)_{t ∈ J})` on a closed
connected `n`-manifold, `n ≥ 1`, over a left-open interval `J`, with heat kernel `K`, the pointed
Nash entropy of D02 is the smooth `pointedNashEntropy` at every `τ > 0` with `𝔱(x) - τ ∈ J`. -/
theorem limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn
    (x : (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (x.time : ℝ) - τ ∈ J) :
    limitPointedNash (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf) n x τ =
      pointedNashEntropy g K ((x.time : ℝ) - τ) x.time x.point := by
  have hlt : (x.time : ℝ) - τ < x.time := sub_lt_self _ hτ
  have hKxy := hK _ hs _ x.time.2 hlt.le
  have hcont : Continuous fun p : M => K x.point x.time p ((x.time : ℝ) - τ) :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : M, 0 < K x.point x.time p ((x.time : ℝ) - τ) := fun p =>
    hKxy.positive _ _ le_rfl hlt le_rfl x.point p
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hs⟩)]
  have hR : regularSlice (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf) ⟨_, hs⟩ = univ :=
    eq_univ_of_forall fun y =>
      isRegularPoint_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf _ _ _ ⟨⟨_, hs⟩, y⟩
  rw [hR, Measure.restrict_univ]
  have hker : ∀ y : M, (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).regularPartHeatKernel
      x ⟨⟨_, hs⟩, y⟩ = K x.point x.time y ((x.time : ℝ) - τ) := fun y =>
    regularPartHeatKernel_evolvingMetricFlowOfSuperRicciFlowOn hJ hJl hrf hg hK hsrf x
      ⟨⟨_, hs⟩, y⟩ hlt
  have hνeq : (evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel ⟨_, hs⟩ x.time
      (show (x.time : ℝ) - τ ≤ x.time from hlt.le) x.point =
      (sliceVolume g ((x.time : ℝ) - τ)).withDensity
        (fun y => ENNReal.ofReal (K x.point x.time y ((x.time : ℝ) - τ))) := by
    exact (evolvingMetricFlowOfSuperRicciFlowOn_kernel_eq_conjugateKernelMeasure hJ hg hK hsrf
      (show (⟨(x.time : ℝ) - τ, hs⟩ : J) ≤ x.time from hlt.le) x.point).trans
      (ite_eq_right_iff.2 fun h => absurd h hlt.ne)
  have hprob : IsProbabilityMeasure ((evolvingMetricFlowOfSuperRicciFlowOn hJ hg hK hsrf).kernel
      ⟨_, hs⟩ x.time (show (x.time : ℝ) - τ ≤ x.time from hlt.le) x.point) := inferInstance
  refine (congrArg (fun r => r - (n : ℝ) / 2)
    ((integral_congr_ae (g := fun y : M => -Real.log (K x.point x.time y ((x.time : ℝ) - τ)) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      (Eventually.of_forall fun y => congrArg (fun r => -Real.log r -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) (hker y))).trans
      (integral_neg_log_sub_of_withDensity (X := M)
        (by exact inferInstanceAs (OpensMeasurableSpace M)) _ _ hprob hcont (fun p => hpos p)
        hνeq _))).trans ?_
  change _ = -(∫ y, K x.point x.time y ((x.time : ℝ) - τ) *
      Real.log (K x.point x.time y ((x.time : ℝ) - τ)) ∂sliceVolume g ((x.time : ℝ) - τ)) -
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 *
      Real.log (4 * Real.pi * ((x.time : ℝ) - ((x.time : ℝ) - τ))) -
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2
  rw [finrank_euclideanSpace_fin, sub_sub_cancel]
  rfl

end Model

/-! ## The characterization: convergence under `𝔽`-convergence (`Thm_NN_in_limit`(a)) -/

section Characterization

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **D02 characterization, frozen** (Bamler III, `Thm_NN_in_limit`(a), l.5245–5254, with
Corollary `Cor_RRstar_RR`, l.5264, which removes the subsequence of `Lem_tdrrm`;
introduction: `Thm_NN_pass_to_limit`, l.616). In the setting of Subsection 15.1
(noncollapsed rows and an `𝔽`-limit `L`), let `x'_∞ ∈ 𝒳_{t'_∞}` and `r > 0` with
`t'_∞ - r² ∈ I_∞` and `ν_{x'_∞; t'_∞ - r²}(S*_{t'_∞ - r²}) = 0` (eq. `eq_dnu_SS_0_condition`,
`S* = 𝒳 ∖ R*`). If the row points `(x'_i, t'_i)` converge to `x'_∞` within `𝔉`
(Bamler II, Definition 6.10, `PointConvergesWithin`), then the rows' smooth pointed Nash
entropies converge: `𝒩_{x'_i,t'_i}(r²) → 𝒩_{x'_∞}(r²)`. The row points are points of the rows'
support pairs (`ClosedPointedRicciSequence.pair`), whose slices are subsets of `M_i`. -/
def LimitPointedNashConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (T : ∀ o, (L.pairs o).times)
      (x : ∀ o, (L.pairs o).flow.Slice (T o)) (r : ℝ), 0 < r →
      ∀ hbase : (T none : ℝ) - r ^ 2 ∈ (L.pairs none).times,
      L.correspondence.PointConvergesWithin T x ∅ →
      (L.pairs none).flow.kernel ⟨_, hbase⟩ (T none)
          (show (T none : ℝ) - r ^ 2 ≤ T none from sub_le_self _ (sq_nonneg r)) (x none)
          {y | (⟨⟨_, hbase⟩, y⟩ : (L.pairs none).flow.SpaceTime) ∉ L.regularStar} = 0 →
      Tendsto (fun k => pointedNashEntropy (S.metric (L.subsequence k))
          (S.kernel (L.subsequence k)) ((T (some k) : ℝ) - r ^ 2) (T (some k))
          (x (some k)).val) atTop
        (𝓝 (limitPointedNash (L.pairs none).flow (Module.finrank ℝ E) ⟨T none, x none⟩ (r ^ 2)))

/-- **Child 1 (the rows).** On the support pair of a row (a closed connected Ricci flow with its
full heat kernel, `ClosedPointedRicciSequence.pair`), the pointed Nash entropy of D02 is the
smooth `pointedNashEntropy`, whenever `τ > 0` and `𝔱(z) - τ` is a time of the row.

*Why true.* At every time `s < T` the support of `ν_{x_i,T;s}` is all of `M_i` (the heat kernel
is positive), so on `𝔱 < T` the support pair is the original flow and every point there is regular
through the identity chart; by uniqueness of densities
(`eq_regularPartHeatKernel_of_comap_eq_withDensity`) `K(z;·) = K_i(z, 𝔱(z); ·, s)` on the slice
`s`; and then the integral is the smooth one, exactly as in the proved model test
`limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn`. Only times `s < 𝔱(z)` enter. -/
def RowLimitPointedNashStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (k : ℕ) (z : (S.pair k).flow.SpaceTime) (τ : ℝ),
    0 < τ → (z.time : ℝ) - τ ∈ S.domain k →
      limitPointedNash (S.pair k).flow (Module.finrank ℝ E) z τ =
        pointedNashEntropy (S.metric k) (S.kernel k) ((z.time : ℝ) - τ) z.time z.point.val

/-- **Child 2 (intrinsic convergence).** The statement of
`LimitPointedNashConvergenceStatement` with the D02 entropy on both sides: the rows' entropies
are those of their support pairs.

*Why true.* Given child 1 it is equivalent to `Thm_NN_in_limit`(a) (see
`limitPointedNashConvergence_of_children`: eventually `t'_i - r²` is a row time). The source
proof (l.5276–5302): a uniform bound `𝒩_{x'_i,t'_i}(r²) ≥ -C` (`Lem_conv_P_star`,
`Prop_NN_variation_bound`) gives `f_{x'_i,t'_i} ≥ -C` and `∫ e^{-f/2} dg ≤ C`
(`Prop_L_infty_HK_bound`, `Prop_int_ealphaf`); these pass to `f_{x'_∞}` on `R*` through the
diffeomorphisms `ψ_i`; the integrals of `f e^{-f}` over `M_i ∖ V_i` and `R* ∖ U_i` tend to `0`
by Cauchy–Schwarz and `ν(S*) = 0`, and on `U_i` the integrands converge smoothly. -/
def LimitPointedNashFlowConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ (L : NoncollapsedFLimit S) (T : ∀ o, (L.pairs o).times)
      (x : ∀ o, (L.pairs o).flow.Slice (T o)) (r : ℝ), 0 < r →
      ∀ hbase : (T none : ℝ) - r ^ 2 ∈ (L.pairs none).times,
      L.correspondence.PointConvergesWithin T x ∅ →
      (L.pairs none).flow.kernel ⟨_, hbase⟩ (T none)
          (show (T none : ℝ) - r ^ 2 ≤ T none from sub_le_self _ (sq_nonneg r)) (x none)
          {y | (⟨⟨_, hbase⟩, y⟩ : (L.pairs none).flow.SpaceTime) ∉ L.regularStar} = 0 →
      Tendsto (fun k => limitPointedNash (L.pairs (some k)).flow (Module.finrank ℝ E)
          ⟨T (some k), x (some k)⟩ (r ^ 2)) atTop
        (𝓝 (limitPointedNash (L.pairs none).flow (Module.finrank ℝ E) ⟨T none, x none⟩ (r ^ 2)))

/-- **D02's characterization closed over its two children.** Along a convergent sequence of row
points, `t'_i - r²` is eventually a time of the row (since `t'_i → t'_∞` and `t'_∞ - r²` is a
limit time, hence eventually above a common row time), so child 1 identifies the two row
entropies eventually. -/
theorem limitPointedNashConvergence_of_children
    (hrow : RowLimitPointedNashStatement.{u} E)
    (hflow : LimitPointedNashFlowConvergenceStatement.{u} E) :
    LimitPointedNashConvergenceStatement.{u} E := by
  intro S τ₀ Y₀ hnc L T x r hr hbase hconv hnull
  refine (hflow S τ₀ Y₀ hnc L T x r hr hbase hconv hnull).congr' ?_
  have hTt : Tendsto (fun k => (T (some k) : ℝ)) atTop (𝓝 (T none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hmem : (T none : ℝ) - r ^ 2 ∈ L.times := L.limit.subset hbase
  obtain ⟨-, s, hs, hev⟩ := (Set.ext_iff.1 L.times_eq _).1 hmem
  have hev2 : ∀ᶠ k in atTop, s < (T (some k) : ℝ) - r ^ 2 :=
    (hTt.sub_const (r ^ 2)).eventually (lt_mem_nhds hs)
  filter_upwards [hev, hev2] with k hk hk2
  have hdom : (T (some k) : ℝ) - r ^ 2 ∈ S.domain (L.subsequence k) :=
    (S.ordConnected _).out hk (T (some k)).2 ⟨hk2.le, sub_le_self _ (sq_nonneg r)⟩
  exact hrow S (L.subsequence k) ⟨T (some k), x (some k)⟩ (r ^ 2) (pow_pos hr 2) hdom

end Characterization

end RicciFlow.Bamler.Structure
