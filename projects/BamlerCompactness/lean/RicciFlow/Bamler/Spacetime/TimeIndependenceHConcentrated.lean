/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.TimeIndependence
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# Attainment of initial data on `H`-concentrated metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1: the continuity of `u ∘ φ_i` at the initial time `t̃`
(input 3 of R-MS's assessment), stated as `InitialDataAttainment` in
`RicciFlow.Bamler.Spacetime.TimeIndependence`.

## Main results

- `initialDataAttainment_of_isHConcentrated`: every `H`-concentrated metric flow
  (journal Definition 3.21, `IsHConcentrated`) satisfies `InitialDataAttainment`.
- `transitionsTimeIndependent_of_isHConcentrated`: hence, for `H`-concentrated flows, time
  independence of slice transitions depends only on the named analytic statement
  `LocalInitialRegularity`; `regularPartSpacetimeOfIsHConcentrated` is journal Theorem 9.12(a)
  (without second countability) under the same single hypothesis. That hypothesis is proved
  (`RicciFlow.Analysis.Heat.localInitialRegularity`, IC-31); the unconditional versions are
  `IsHConcentrated.transitionsTimeIndependent` and `IsHConcentrated.regularPartSpacetime`
  (module `RegularPartUnconditional`).

## Proof

Let `x₀ = ψ(z, t₀)`, `p = ψ_{t₀}(z)`, and `q = ψ(a, s)` with `s ≥ t₀`. For an `H`-center `w` of
`q` at time `t₀` (journal Proposition 3.25),
`d_{W_1}(ν_{q; t₀}, δ_w) ≤ √(H (s - t₀))`, so by monotonicity of `W_1` distances along the
past, the strict-past kernels of `w` are those of `q` up to `√(H (s - t₀))`. Natural continuity
of `ψ` (Definition 9.11 (2)) makes the past kernels of `q` close to those of `x₀`, so `w` lies
in a parabolic ball around `x₀`, hence in the chart image near `p`, hence close to `p` in
`d_{t₀}` (the slice map is a local isometry, Definition 9.11 (3)). Chebyshev's inequality for
the `H`-center then shows that `ν_{q; t₀}` concentrates near `p`, and
`u_s(q) = ∫ u_{t₀} dν_{q; t₀} → u_{t₀}(p)`.

The proof uses `H`-concentration only through `H`-centers. Bamler's Theorem 9.12 assumes no
`H`-concentration; in his later applications the flows are `H`-concentrated.
-/

open Set Filter Topology Manifold MeasureTheory MeasureTheory.ProbabilityMeasure Metric
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Continuity of a slice map at a point**, in the distance `d_t`: the slice map is a local
isometry from the length distance of `g'_t`, which is continuous (Definition 9.11 (3)). -/
theorem RegularChart.eventually_edist_slice_lt (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times)
    (z : ψ.Carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝 z, edist (ψ.slice ⟨t, ht⟩ a) (ψ.slice ⟨t, ht⟩ z) < ENNReal.ofReal ρ := by
  obtain ⟨U₀, hU₀, hiso⟩ := ψ.localIsometry ⟨t, ht⟩ z
  have hc : Continuous fun a => riemannianEDistOf (ψ.metric t) z a :=
    DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (ψ.metric t) z
  have hdist : Tendsto (fun a => riemannianEDistOf (ψ.metric t) z a) (𝓝 z) (𝓝 0) := by
    have h := hc.tendsto z
    rwa [riemannianEDistOf_self] at h
  filter_upwards [hU₀, hdist.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hρ))] with a ha hda
  rw [hiso a ha z (mem_of_mem_nhds hU₀), riemannianEDistOf_comm]
  exact hda

/-- **`H`-concentrated metric flows attain initial data along regular charts**
(`InitialDataAttainment`, input 3 of Claim 9.12.1). -/
theorem initialDataAttainment_of_isHConcentrated {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    F.InitialDataAttainment := by
  intro ψ t₀ ht₀ hacc u hu z hcont
  obtain ⟨C', hC'⟩ := hu
  let hJ : ψ.times ∩ Ici t₀ ⊆ I := ψ.times_inter_Ici_subset t₀
  let t₀J : ↥(ψ.times ∩ Ici t₀) := ⟨t₀, ht₀, self_mem_Ici⟩
  let t₀I : I := ⟨t₀, ψ.times_subset ht₀⟩
  set f : F.Slice t₀I → ℝ := u.value t₀J with hfdef
  set p : F.Slice t₀I := ψ.slice ⟨t₀, ht₀⟩ z with hpdef
  have hcont' : ContinuousAt f p := hcont
  set x₀ : F.SpaceTime := ψ.toSpaceTime (z, ⟨t₀, ht₀⟩) with hx₀
  have hW0 : ψ.pullback hJ u t₀ z = f p :=
    ψ.pullback_of_mem hJ u ⟨ht₀, self_mem_Ici⟩ ht₀ z
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  change ∀ᶠ q in 𝓝[(ψ.times ∩ Ici t₀) ×ˢ univ] (t₀, z),
    dist (ψ.pullback hJ u q.1 q.2) (ψ.pullback hJ u t₀ z) < ε
  rw [hW0]
  -- (a) continuity of the initial function at `p`
  obtain ⟨ρ, hρ, hρf⟩ := Metric.continuousAt_iff.1 hcont' (ε / 2) (by positivity)
  -- (b) a chart neighbourhood `V` of `z` with `ψ_{t₀}(V) ⊆ B(p, ρ/2)`
  obtain ⟨V, hVsub, hVo, hzV⟩ :=
    mem_nhds_iff.1 (ψ.eventually_edist_slice_lt ht₀ z (half_pos hρ))
  -- (c) a parabolic ball around `x₀` inside the chart image of `V × I'`
  have hO : ψ.toSpaceTime '' (V ×ˢ univ) ∈ 𝓝 x₀ :=
    (ψ.isOpenEmbedding_toSpaceTime.isOpenMap _ (hVo.prod isOpen_univ)).mem_nhds
      ⟨(z, ⟨t₀, ht₀⟩), ⟨hzV, trivial⟩, rfl⟩
  obtain ⟨r, hr, hb, hball⟩ := (F.mem_nhds_iff_exists_parabolicBall x₀ hacc _).1 hO
  set bI : I := ⟨(x₀.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩ with hbI
  have hr2 : (0 : ℝ) < (r ^ 2 : ℝ≥0) := by exact_mod_cast pow_pos hr 2
  have hbt : bI < t₀I := by
    change (t₀ : ℝ) - (r ^ 2 : ℝ≥0) < t₀
    linarith
  -- (d) slice points at time `t₀` whose past kernels are close to those of `x₀` are near `p`
  set μ₀ := F.kernelProbability bI t₀I hbt.le x₀.point with hμ₀
  have hd : ∀ w : F.Slice t₀I,
      wassersteinOnePrimal μ₀ (F.kernelProbability bI t₀I hbt.le w) < (r : ℝ≥0∞) →
        dist w p < ρ / 2 := by
    intro w hw
    have hmem : (⟨t₀I, w⟩ : F.SpaceTime) ∈ F.parabolicBall x₀ r hb := by
      refine ⟨hbt.le, ?_, hw⟩
      change (t₀ : ℝ) ≤ t₀ + (r ^ 2 : ℝ≥0)
      linarith
    obtain ⟨⟨v, s'⟩, ⟨hv, -⟩, hvw⟩ := hball hmem
    obtain ⟨-, hvw'⟩ := ψ.eq_slice_of_toSpaceTime_eq (t := ⟨t₀, ht₀⟩) hvw
    have hvw'' : ψ.slice ⟨t₀, ht₀⟩ v = w := hvw'
    have h : edist (ψ.slice ⟨t₀, ht₀⟩ v) (ψ.slice ⟨t₀, ht₀⟩ z) < ENNReal.ofReal (ρ / 2) :=
      hVsub hv
    rw [hvw'', edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)] at h
    exact h
  -- (e) points of the chart near `(z, t₀)` have past kernels close to those of `x₀`
  have hx₀G : x₀ ∈ F.pastKernelBall bI μ₀ (r / 2) := by
    refine ⟨(hbt : bI < x₀.time), ?_⟩
    change wassersteinOnePrimal μ₀ μ₀ < _
    rw [wassersteinOnePrimal_self]
    exact_mod_cast half_pos hr
  have hpre : IsOpen (ψ.toSpaceTime ⁻¹' F.pastKernelBall bI μ₀ (r / 2)) :=
    (F.isOpen_pastKernelBall bI μ₀ (r / 2)).preimage ψ.isOpenEmbedding_toSpaceTime.continuous
  obtain ⟨N, T, hNo, hTo, hzN, htT, hNT⟩ := isOpen_prod_iff.1 hpre z ⟨t₀, ht₀⟩ hx₀G
  obtain ⟨τ₁, hτ₁, hballT⟩ := Metric.isOpen_iff.1 hTo ⟨t₀, ht₀⟩ htT
  -- (f) the choice of constants
  set A₀ : ℝ := 4 * (|C'| + 1) / ε with hA₀def
  have hA₀ : 0 < A₀ := by positivity
  set κ : ℝ := min (((r : ℝ) / 2) ^ 2) ((ρ / 2) ^ 2 / A₀) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  set τ : ℝ := min τ₁ (κ / (2 * ((H : ℝ) + 1))) with hτdef
  have hτ : 0 < τ := lt_min hτ₁ (by positivity)
  have hHτ : ∀ s, 0 ≤ s - t₀ → s - t₀ < τ → (H : ℝ) * (s - t₀) < κ := by
    intro s hs0 hsτ
    have hτ2 : τ ≤ κ / (2 * ((H : ℝ) + 1)) := min_le_right _ _
    have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
    have h1 : (H : ℝ) * (s - t₀) ≤ H * τ := mul_le_mul_of_nonneg_left hsτ.le hH0
    have h2 : (H : ℝ) * τ ≤ H * (κ / (2 * ((H : ℝ) + 1))) := mul_le_mul_of_nonneg_left hτ2 hH0
    have h3 : (H : ℝ) * (κ / (2 * ((H : ℝ) + 1))) < κ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- (g) the estimate near `(t₀, z)`
  have hnhds : Ioo (t₀ - τ) (t₀ + τ) ×ˢ N ∈ 𝓝 (t₀, z) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (hNo.mem_nhds hzN)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with q hq hqS
  obtain ⟨s, a⟩ := q
  obtain ⟨⟨hs1, hs2⟩, haN⟩ := hq
  obtain ⟨⟨hsψ, hs0⟩, -⟩ := hqS
  change t₀ ≤ s at hs0
  have hs0' : 0 ≤ s - t₀ := by linarith
  have hsτ : s - t₀ < τ := by linarith
  let sJ : ↥(ψ.times ∩ Ici t₀) := ⟨s, hsψ, hs0⟩
  let sI : I := ⟨s, ψ.times_subset hsψ⟩
  have hts : t₀J ≤ sJ := hs0
  have hts' : t₀I ≤ sI := hs0
  set y := ψ.slice ⟨s, hsψ⟩ a with hy
  change dist (ψ.pullback hJ u s a) (f p) < ε
  rw [ψ.pullback_of_mem hJ u ⟨hsψ, hs0⟩ hsψ a]
  change dist (u.value sJ y) (f p) < ε
  -- the past kernels of `ψ(a, s)` are close to those of `x₀`
  have hqG : ψ.toSpaceTime (a, ⟨s, hsψ⟩) ∈ F.pastKernelBall bI μ₀ (r / 2) := by
    refine hNT ⟨haN, hballT ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hs0']
    exact hsτ.trans_le (min_le_left _ _)
  obtain ⟨hbs, hqW⟩ := hqG
  -- an `H`-center `w` of `y` at time `t₀`
  obtain ⟨w, hw⟩ := exists_isHCenter F hF t₀I sI hts' y
  have hHs : (H : ℝ) * (s - t₀) < κ := hHτ s hs0' hsτ
  have hwW : wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure
      (F.kernelProbability t₀I sI hts' y) < ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine (wassersteinOnePrimal_le_of_isHCenter F t₀I sI hts' hw).trans_lt ?_
    rw [ENNReal.coe_nnreal_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hsq : Real.sqrt ((H : ℝ) * ((sI : ℝ) - (t₀I : ℝ))) < (r : ℝ) / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hHs.trans_le (min_le_left _ _)
    simpa using hsq
  have hmono := F.wassersteinOnePrimal_kernel_mono_of_terminal_times bI t₀I sI t₀I hbt.le hts'
    le_rfl y w
  rw [kernelProbability_self] at hmono
  have hwW' : wassersteinOnePrimal (F.kernelProbability t₀I sI hts' y)
      (Measure.dirac w).toProbabilityMeasure < ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [wassersteinOnePrimal_comm]
    exact hwW
  have hwclose : wassersteinOnePrimal μ₀ (F.kernelProbability bI t₀I hbt.le w) < (r : ℝ≥0∞) := by
    calc wassersteinOnePrimal μ₀ (F.kernelProbability bI t₀I hbt.le w)
        ≤ wassersteinOnePrimal μ₀ (F.kernelProbability bI sI hbs.le y) +
            wassersteinOnePrimal (F.kernelProbability bI sI hbs.le y)
              (F.kernelProbability bI t₀I hbt.le w) := wassersteinOnePrimal_triangle _ _ _
      _ < ((r / 2 : ℝ≥0) : ℝ≥0∞) + ((r / 2 : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.add_lt_add hqW (hmono.trans_lt hwW')
      _ = (r : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_halves]
  have hwp : dist w p < ρ / 2 := hd w hwclose
  -- Chebyshev: the kernel of `y` concentrates near `w`, hence in `B(p, ρ)`
  have hcheb := one_sub_inv_le_kernel_closedBall_of_isHCenter F t₀I sI hts' hw hA₀
  have hR : Real.sqrt (A₀ * ((H : ℝ) * ((sI : ℝ) - (t₀I : ℝ)))) < ρ / 2 := by
    rw [Real.sqrt_lt' (half_pos hρ)]
    have h1 : (H : ℝ) * ((sI : ℝ) - (t₀I : ℝ)) < (ρ / 2) ^ 2 / A₀ :=
      hHs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hA₀] at h1
    linarith
  have hsub : closedBall w (Real.sqrt (A₀ * ((H : ℝ) * ((sI : ℝ) - (t₀I : ℝ))))) ⊆ ball p ρ := by
    intro w' hw'
    rw [mem_closedBall] at hw'
    rw [mem_ball]
    linarith [dist_triangle w' w p]
  set ν := F.kernel t₀I sI hts' y with hν
  have hcompl : ν (ball p ρ)ᶜ ≤ (ENNReal.ofReal A₀)⁻¹ := by
    rw [prob_compl_eq_one_sub measurableSet_ball]
    exact tsub_le_iff_left.2 (tsub_le_iff_right.1 (hcheb.trans (measure_mono hsub)))
  have hcomplR : ν.real (ball p ρ)ᶜ ≤ A₀⁻¹ := by
    rw [measureReal_def, ← ENNReal.ofReal_inv_of_pos hA₀] at *
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcompl
  -- the integral estimate
  have hrep : u.value sJ y = ∫ w', f w' ∂ν := u.reproduction t₀J sJ hts y
  have hint : Integrable f ν := u.integrable t₀J sJ hts y
  have hfb : ∀ w' : F.Slice t₀I, |f w'| ≤ |C'| := fun w' => (hC' t₀J w').trans (le_abs_self _)
  have hpt : ∀ w' : F.Slice t₀I, |f w' - f p| ≤ ε / 2 + 2 * |C'| * (ball p ρ)ᶜ.indicator 1 w' := by
    intro w'
    by_cases hw' : w' ∈ ball p ρ
    · rw [indicator_of_notMem (notMem_compl_iff.2 hw'), mul_zero, add_zero]
      exact (hρf (mem_ball.1 hw')).le
    · rw [indicator_of_mem hw', Pi.one_apply, mul_one]
      calc |f w' - f p| ≤ |f w'| + |f p| := abs_sub _ _
        _ ≤ 2 * |C'| := by linarith [hfb w', hfb p]
        _ ≤ ε / 2 + 2 * |C'| := by linarith
  have hind : Integrable ((ball p ρ)ᶜ.indicator (1 : F.Slice t₀I → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_ball.compl
  have hintB : Integrable (fun w' => ε / 2 + 2 * |C'| * (ball p ρ)ᶜ.indicator 1 w') ν :=
    (integrable_const _).add (hind.const_mul _)
  calc dist (u.value sJ y) (f p) = |∫ w', (f w' - f p) ∂ν| := by
        rw [Real.dist_eq, hrep, integral_sub hint (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ ∫ w', |f w' - f p| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ w', (ε / 2 + 2 * |C'| * (ball p ρ)ᶜ.indicator 1 w') ∂ν :=
        integral_mono (hint.sub (integrable_const _)).abs hintB hpt
    _ = ε / 2 + 2 * |C'| * ν.real (ball p ρ)ᶜ := by
        rw [integral_add (integrable_const _) (hind.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_indicator_one measurableSet_ball.compl]
    _ ≤ ε / 2 + 2 * |C'| * A₀⁻¹ := by gcongr
    _ < ε := by
        have h : 2 * |C'| * A₀⁻¹ = ε * (|C'| / (2 * (|C'| + 1))) := by
          rw [hA₀def]
          field_simp
          ring
        have h' : |C'| / (2 * (|C'| + 1)) < 1 / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [abs_nonneg C']
        nlinarith

open RicciFlow.Analysis.Heat in
/-- **Claim 9.12.1 for `H`-concentrated flows, modulo one named analytic statement.** Every
`H`-concentrated metric flow has time-independent slice transitions, given
`LocalInitialRegularity` (local parabolic regularity up to the initial time; proved as
`localInitialRegularity`). The unconditional version is
`IsHConcentrated.transitionsTimeIndependent` (module `RegularPartUnconditional`). -/
theorem transitionsTimeIndependent_of_isHConcentrated (hreg : LocalInitialRegularity.{u})
    {H : ℝ≥0} (hF : F.IsHConcentrated H) : F.TransitionsTimeIndependent :=
  transitionsTimeIndependent_of_localInitialRegularity hreg
    (initialDataAttainment_of_isHConcentrated hF)

open RicciFlow.Analysis.Heat in
/-- **Journal Theorem 9.12(a) for `H`-concentrated flows, modulo one named analytic
statement.** Given `LocalInitialRegularity`, the regular part `R` of an `H`-concentrated metric
flow over a non-degenerate interval, with the restricted regular charts as atlas, is a Ricci
flow spacetime. Second countability, part of Theorem 9.12(a), is not encoded in
`RicciFlowSpacetime`. The unconditional version is `IsHConcentrated.regularPartSpacetime`
(module `RegularPartUnconditional`). -/
def regularPartSpacetimeOfIsHConcentrated (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial) (hreg : LocalInitialRegularity.{u}) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) : RicciFlowSpacetime I F.regularPart :=
  F.regularPartSpacetimeOfLocalInitialRegularity hI hIn hreg
    (initialDataAttainment_of_isHConcentrated hF)

end Bamler.MetricFlow

end
