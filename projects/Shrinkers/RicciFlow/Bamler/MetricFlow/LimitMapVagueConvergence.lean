/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartIsometry
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceDensityPositivity
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau

/-!
# Vague convergence on `M'` from `W₁` convergence in `Z_w` (lane L6c, step S2)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23. At a time `w` of the countable dense set `Q` of good times, the limit map
`φ_{∞,w} : M' → X^∞_w` of Claim 9.23.3 (`LimitMap.map`) is the uniform limit on compacts of the
slice maps `φ_{k,w}` inside the correspondence space `Z_w`. If probability measures `ν_n` on the
stage slices `X^{idx(d(ψ n))}_w` converge in `W₁` (inside `Z_w`) to `ν'` on `X^∞_w` (Claim 9.23.1
for conjugate heat flows, or the kernel form), then their pull-backs to `M'` converge vaguely:
`∫ f d(φ_{d(ψ n),w}^* ν_n) → ∫ f d(φ_{∞,w}^* ν')` for every continuous compactly supported `f`.
This is the `hconv` input of the density identity
(`LocalFlowLimitAdapter.comap_eq_withDensity_of_tendsto_integral`) at a time of `Q`, used for the
conjugate-density convergence Claim 9.23.4(a) and the conjugate half of the chart Claim 9.23.8.

## Main results

* `tendsto_integral_comap_of_tendsto_integral_comp`: the abstract statement. Maps `h n : N → Y n`
  and `φ : N → Y'` into metric spaces embedded in one ambient `Z` (by `e n`, `e'`) converge
  uniformly on compacts in `Z`; near the image of a compact set `K₀`, every point of `Y n` (`n`
  large) is the image of a point of a compact `K₁`, and every point of `φ(N)` close to `φ(K₀)` is
  the image of a point of `K₁`. Then weak convergence of the pushed-forward measures gives vague
  convergence of the pulled-back measures `(ν n).comap (h n) → ν'.comap φ`.
* `LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding`:
  **S2** with the weakest hypotheses found: the pulled-back limit map is a measurable embedding,
  `ψ → ∞`, the stage slices are measurable embeddings on `M'`, and `f` of any sign.
* `LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal`: **S2** in the form of the
  scout probe (the project notes, l.281): `φ_{∞,w}` an open
  embedding, `ψ` strictly increasing, measurable slices on the limit domain, `f ≥ 0`.

## Proof

* `W₁` convergence in `Z_w` gives weak convergence there (`tendsto_of_tendsto_wassersteinOnePrimal`,
  any Borel metric ambient).
* For `f` continuous with compact support `K₀` on `M'`, Tietze extends `f ∘ (e' ∘ φ)⁻¹` from the
  compact image of a compact neighbourhood `K₁` of `K₀` to a bounded continuous `F` on `Z_w`;
  the cut-off `max 0 (1 - dist(·, e' φ K₀) / η)` gives a test function `G` with `G ∘ e' ∘ φ = f`
  on all of `M'` and support within `η` of `e' φ K₀`.
* Stage side: points of `X^{idx k}_w` within `2η` of a slice point `φ_{k,w}(q)`, `q ∈ K₀`, are
  slice points `φ_{k,w}(p)` with `d_{φ_k^* g_w}(q, p) < 2η` (`Realization.ball_slice_subset_image`),
  hence `d_{g'_w}(q, p) ≤ 4η` (`exists_eventually_riemannianEDistOf_comparison`), hence `p ∈ K₁`.
  So `G ∘ e_n` vanishes off the slice image, and the stage integral of `G ∘ e_n` is the integral
  of `G ∘ e_n ∘ φ_{k,w}` against the pulled-back measure, which is uniformly close to `f`
  (`LimitMap.tendsto`, uniform continuity of `G` at the compact image of `K₁`).
* Limit side, **without openness of `φ_{∞,w}(M')`**: the same argument applied to the test function
  `|G| · min 1 (dist(·, e' φ K₁))`, which vanishes on `e' φ(M')`, shows that its `ν'`-integral is
  `0`. Hence `G ∘ e' = 0` `ν'`-almost everywhere off `φ(M')`, and the limit integral of `G ∘ e'` is
  `∫ f d(φ^* ν')`. Points of `X^∞_w` near `φ(K₀)` outside `φ(M')` may exist; they carry no mass
  of `ν'`, because the stage measures near them live on slice images near `K₀`.

## The hypotheses (answers to the lead's questions)

* **`hopen` is not used.** Openness of `φ_{∞,w}(M')` (Air's CP-B (7b)) is replaced by the
  measurability of the pulled-back map (`hφm : MeasurableEmbedding …`), which is what the comap
  needs. `hφm` follows from `hopen` (`IsOpenEmbedding.measurableEmbedding`). It also holds
  unconditionally, by the σ-compact case of Lusin–Souslin
  (`measurableEmbedding_of_continuous_of_injective_of_sigmaCompact`) with CP-C's
  `LocalFlowLimit.sigmaCompactSpace_opens` and `LimitMap.isEmbedding`; it is kept as a hypothesis
  here.
* `hψ : StrictMono ψ` is used only through `Tendsto ψ atTop atTop`.
* `hemb` is used, on `M'` only (the comap needs it): the slices restricted to `M'` are measurable
  embeddings. The probe's `hemb` on the limit domain implies it (`M'` is open).
* `0 ≤ f` is not used.

## Labels

Everything here is **P** given its hypotheses; the theorems quantify over `Φ : LimitMap D`, which
exists under `Realization.MassPos` (`Realization.exists_limitMap`, **C on `MassPos`**). There is no
K and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

/-! ### Generic tools -/

section Generic

/-- **Integrals against a pulled-back measure.** For a measurable embedding `g` and a function `F`
vanishing almost everywhere off the range of `g`, `∫ F ∘ g d(g^* μ) = ∫ F dμ`. -/
theorem integral_comp_comap_of_ae_notMem_range {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : α → β}
    (hg : MeasurableEmbedding g) (μ : Measure β) {F : β → G}
    (hF : ∀ᵐ y ∂μ, y ∉ range g → F y = 0) :
    ∫ x, F (g x) ∂μ.comap g = ∫ y, F y ∂μ := by
  rw [← hg.integral_map, hg.map_comap, setIntegral_eq_integral_of_ae_compl_eq_zero hF]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **A compact set in an open set has a uniform distance neighbourhood with compact closure in the
open set**: for `K₀ ⊆ U` compact and open, there are `r > 0` and a compact `K₁ ⊆ U` containing
every point at distance `< r` of `K₀`. -/
theorem exists_forall_riemannianEDistOf_lt_mem_of_subset (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {K₀ U : Set M} (hK₀ : IsCompact K₀) (hU : IsOpen U) (hKU : K₀ ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ K₁ : Set M, IsCompact K₁ ∧ K₁ ⊆ U ∧
      ∀ q ∈ K₀, ∀ p : M, riemannianEDistOf g q p < ENNReal.ofReal r → p ∈ K₁ := by
  have h : ∀ q ∈ K₀, ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (riemannianClosedBallOf g q ρ) ∧
      riemannianClosedBallOf g q ρ ⊆ U := fun q hq =>
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g q (hU.mem_nhds (hKU hq))
  choose ρ hρ hρc hρU using h
  obtain ⟨T, hT⟩ := hK₀.elim_nhds_subcover'
    (fun q hq => {p | riemannianEDistOf g q p < ENNReal.ofReal (ρ q hq / 2)})
    fun q hq => setOf_riemannianEDistOf_lt_mem_nhds g q (ENNReal.ofReal_pos.2 (half_pos (hρ q hq)))
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨1, one_pos, ∅, isCompact_empty, empty_subset _, fun q hq => ?_⟩
    have h := hT hq
    simp [hTe] at h
  obtain ⟨q₀, -, hq₀⟩ := T.exists_min_image (fun q => ρ q.1 q.2) hTne
  refine ⟨ρ q₀.1 q₀.2 / 2, half_pos (hρ _ _), ⋃ q ∈ T, riemannianClosedBallOf g q.1 (ρ q.1 q.2),
    T.isCompact_biUnion fun q _ => hρc q.1 q.2, iUnion₂_subset fun q _ => hρU q.1 q.2,
    fun x hx p hp => ?_⟩
  obtain ⟨q, hqT, hxq⟩ := mem_iUnion₂.1 (hT hx)
  refine mem_iUnion₂.2 ⟨q, hqT, ?_⟩
  change riemannianEDistOf g q.1 x < ENNReal.ofReal (ρ q.1 q.2 / 2) at hxq
  change riemannianEDistOf g q.1 p ≤ ENNReal.ofReal (ρ q.1 q.2)
  have hq := hq₀ q hqT
  have hρq := hρ q.1 q.2
  calc riemannianEDistOf g q.1 p ≤ riemannianEDistOf g q.1 x + riemannianEDistOf g x p :=
        riemannianEDistOf_triangle g q.1 x p
    _ ≤ ENNReal.ofReal (ρ q.1 q.2 / 2) + ENNReal.ofReal (ρ q.1 q.2 / 2) :=
        add_le_add hxq.le (hp.le.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    _ = ENNReal.ofReal (ρ q.1 q.2) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end Generic

/-! ### The abstract vague-convergence statement -/

section Abstract

variable {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
  {Y' : Type*} [TopologicalSpace Y'] [MeasurableSpace Y'] [OpensMeasurableSpace Y']

/-- **Vague convergence of pull-backs from weak convergence of push-forwards.** Let `h n : N → Y n`
and `φ : N → Y'` be measurable embeddings, `φ` continuous, and `e n : Y n → Z`, `e' : Y' → Z`
measurable, `e'` continuous and injective. Assume
- `hconv`: the push-forwards `(e n)_* ν_n` converge weakly to `e'_* ν'`;
- `hunif`: `e n ∘ h n → e' ∘ φ` uniformly on every compact subset of `N`;
- `hloc`: for every compact `K₀` there are `η > 0` and a compact `K₁` such that every `p` with
  `e' (φ p)` within `η` of `e' (φ K₀)` lies in `K₁`, and, for `n` large, every `x ∈ Y n` with
  `e n x` within `η` of `e' (φ K₀)` is `h n p` for some `p ∈ K₁`.
Then `∫ f d((ν n).comap (h n)) → ∫ f d(ν'.comap φ)` for every continuous compactly supported `f`.
No openness of `φ(N)` is assumed: `ν'` gives no mass to the points near `φ(K₀)` off `φ(N)`. -/
theorem tendsto_integral_comap_of_tendsto_integral_comp (e : ∀ n, Y n → Z)
    (he : ∀ n, Measurable (e n)) {e' : Y' → Z} (he' : Continuous e')
    (he'i : Function.Injective e') (h : ∀ n, N → Y n) (hh : ∀ n, MeasurableEmbedding (h n))
    {φ : N → Y'} (hφ : Continuous φ) (hφm : MeasurableEmbedding φ)
    (ν : ∀ n, ProbabilityMeasure (Y n)) (ν' : ProbabilityMeasure Y')
    (hconv : Tendsto (fun n => (ν n).map (e n)) atTop (𝓝 (ν'.map e')))
    (hunif : ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ K,
      dist (e n (h n p)) (e' (φ p)) < ε)
    (hloc : ∀ K₀ : Set N, IsCompact K₀ → ∃ η : ℝ, 0 < η ∧ ∃ K₁ : Set N, IsCompact K₁ ∧
      (∀ p, (∃ q ∈ K₀, dist (e' (φ p)) (e' (φ q)) < η) → p ∈ K₁) ∧
      ∀ᶠ n in atTop, ∀ x : Y n, (∃ q ∈ K₀, dist (e n x) (e' (φ q)) < η) → x ∈ h n '' K₁)
    (f : N → ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) :
    Tendsto (fun n => ∫ p, f p ∂(ν n : Measure (Y n)).comap (h n)) atTop
      (𝓝 (∫ p, f p ∂(ν' : Measure Y').comap φ)) := by
  classical
  have hconv' : ∀ T : Z →ᵇ ℝ, Tendsto (fun n => ∫ x, T (e n x) ∂(ν n : Measure (Y n))) atTop
      (𝓝 (∫ y, T (e' y) ∂(ν' : Measure Y'))) := by
    intro T
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv T
    simp only [toMeasure_map] at h1
    rw [integral_map_of_stronglyMeasurable he'.measurable T.continuous.stronglyMeasurable] at h1
    exact h1.congr fun n => integral_map_of_stronglyMeasurable (he n)
      T.continuous.stronglyMeasurable
  have hfK₀ : ∀ p, p ∉ tsupport f → f p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  rcases (tsupport f).eq_empty_or_nonempty with hK₀e | hK₀ne
  · have hf0 : ∀ p, f p = 0 := fun p => hfK₀ p (by rw [hK₀e]; exact notMem_empty p)
    simp only [hf0, integral_zero]
    exact tendsto_const_nhds
  obtain ⟨η, hη, K₁, hK₁c, hK₁, hstage⟩ := hloc (tsupport f) hfs
  have hιc : Continuous fun p => e' (φ p) := he'.comp hφ
  have hK₀K₁ : tsupport f ⊆ K₁ := fun p hp => hK₁ p ⟨p, hp, by rw [dist_self]; exact hη⟩
  have hS₀ne : ((fun p => e' (φ p)) '' tsupport f).Nonempty := hK₀ne.image _
  have hSne : ((fun p => e' (φ p)) '' K₁).Nonempty := (hK₀ne.mono hK₀K₁).image _
  have hSc : IsCompact ((fun p => e' (φ p)) '' K₁) := hK₁c.image hιc
  -- a bound for `f`
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfs
  have hM0 : 0 ≤ max C 0 := le_max_right _ _
  have hM : ∀ p, |f p| ≤ max C 0 := fun p => (hC p).trans (le_max_left _ _)
  -- Tietze: extend `f ∘ (e' ∘ φ)⁻¹` from the compact image of `K₁` to `Z`, with the same bound
  have : CompactSpace K₁ := isCompact_iff_compactSpace.1 hK₁c
  have hιK : IsClosedEmbedding fun p : K₁ => e' (φ p) :=
    (hιc.comp continuous_subtype_val).isClosedEmbedding fun a b hab =>
      Subtype.ext (hφm.injective (he'i hab))
  obtain ⟨F, hFM, hFι⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    ⟨fun p : K₁ => f p, hf.comp continuous_subtype_val⟩ (t := Icc (-max C 0) (max C 0))
    (fun p => abs_le.1 (hM p)) ⟨0, neg_nonpos.2 hM0, hM0⟩ hιK
  have hFeq : ∀ p ∈ K₁, F (e' (φ p)) = f p := fun p hp => congrFun hFι ⟨p, hp⟩
  -- the cut-off near `e' (φ (tsupport f))`
  set χ : Z → ℝ := fun z => max 0 (1 - infDist z ((fun p => e' (φ p)) '' tsupport f) / η)
    with hχdef
  have hχc : Continuous χ :=
    continuous_const.max (continuous_const.sub ((continuous_infDist_pt _).div_const η))
  have hχ0 : ∀ z, 0 ≤ χ z := fun z => le_max_left _ _
  have hχ1 : ∀ z, χ z ≤ 1 := fun z => max_le zero_le_one
    (sub_le_self _ (div_nonneg infDist_nonneg hη.le))
  have hχK₀ : ∀ p ∈ tsupport f, χ (e' (φ p)) = 1 := fun p hp => by
    rw [hχdef]
    simp only
    rw [infDist_zero_of_mem (mem_image_of_mem (fun p => e' (φ p)) hp), zero_div, sub_zero,
      max_eq_right zero_le_one]
  have hχpos : ∀ z, χ z ≠ 0 → ∃ q ∈ tsupport f, dist z (e' (φ q)) < η := by
    intro z hz
    have hlt : infDist z ((fun p => e' (φ p)) '' tsupport f) < η := by
      by_contra hge
      push Not at hge
      apply hz
      refine max_eq_left ?_
      rw [sub_nonpos, le_div_iff₀ hη, one_mul]
      exact hge
    obtain ⟨_, ⟨q, hq, rfl⟩, hd⟩ := (infDist_lt_iff hS₀ne).1 hlt
    exact ⟨q, hq, hd⟩
  -- the test function `G`
  have hGb : ∀ z, ‖F z * χ z‖ ≤ max C 0 := fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ0 z)]
    calc |F z| * χ z ≤ max C 0 * 1 := mul_le_mul (abs_le.2 (hFM z)) (hχ1 z) (hχ0 z) hM0
      _ = max C 0 := mul_one _
  set G : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => F z * χ z)
    (F.continuous.mul hχc) (max C 0) hGb with hGdef
  have hGz : ∀ z, G z = F z * χ z := fun z => rfl
  have hG1 : ∀ p, G (e' (φ p)) = f p := by
    intro p
    rw [hGz]
    by_cases hp₁ : p ∈ K₁
    · rw [hFeq p hp₁]
      by_cases hp₀ : p ∈ tsupport f
      · rw [hχK₀ p hp₀, mul_one]
      · rw [hfK₀ p hp₀, zero_mul]
    · have hχ0' : χ (e' (φ p)) = 0 := by
        by_contra hne
        exact hp₁ (hK₁ p (hχpos _ hne))
      rw [hχ0', mul_zero, hfK₀ p fun hp₀ => hp₁ (hK₀K₁ hp₀)]
  have hG2 : ∀ z, G z ≠ 0 → ∃ q ∈ tsupport f, dist z (e' (φ q)) < η := fun z hz =>
    hχpos z fun h0 => hz (by rw [hGz, h0, mul_zero])
  have hGM : ∀ z, |G z| ≤ max C 0 := fun z => hGb z
  -- the key stage estimate, for every test function supported near `e' (φ (tsupport f))`
  have KS : ∀ T : Z →ᵇ ℝ, (∀ z, T z ≠ 0 → ∃ q ∈ tsupport f, dist z (e' (φ q)) < η) →
      Tendsto (fun n => ∫ p, T (e' (φ p)) ∂(ν n : Measure (Y n)).comap (h n)) atTop
        (𝓝 (∫ y, T (e' y) ∂(ν' : Measure Y'))) := by
    intro T hT
    have hT₁ : ∀ p, p ∉ K₁ → T (e' (φ p)) = 0 := fun p hp => by
      by_contra hne
      exact hp (hK₁ p (hT _ hne))
    have hdiff : Tendsto (fun n => ∫ x, T (e n x) ∂(ν n : Measure (Y n)) -
        ∫ p, T (e' (φ p)) ∂(ν n : Measure (Y n)).comap (h n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hU := hSc.uniformContinuousAt_of_continuousAt T
        (fun z _ => T.continuous.continuousAt) (dist_mem_uniformity (half_pos hε))
      obtain ⟨δ, hδ, hδU⟩ := mem_uniformity_dist.1 hU
      filter_upwards [hstage, hunif K₁ hK₁c δ hδ] with n hn hn'
      have hvan : ∀ x, x ∉ range (h n) → T (e n x) = 0 := by
        intro x hx
        by_contra hne
        obtain ⟨p, -, rfl⟩ := hn x (hT _ hne)
        exact hx (mem_range_self p)
      have hpt : ∀ p, ‖T (e n (h n p)) - T (e' (φ p))‖ ≤ ε / 2 := by
        intro p
        by_cases hp : p ∈ K₁
        · have h1 := hδU (a := e' (φ p)) (b := e n (h n p))
            (by rw [dist_comm]; exact hn' p hp)
          simp only [mem_ofPred_eq] at h1
          have h2 := h1 (mem_image_of_mem (fun p => e' (φ p)) hp)
          rw [← dist_eq_norm, dist_comm]
          exact h2.le
        · have h1 : T (e n (h n p)) = 0 := by
            by_contra hne
            obtain ⟨p', hp', hpp'⟩ := hn _ (hT _ hne)
            exact hp ((hh n).injective hpp' ▸ hp')
          rw [h1, hT₁ p hp, sub_zero, norm_zero]
          exact (half_pos hε).le
      have hi1 : Integrable (fun p => T (e n (h n p))) ((ν n : Measure (Y n)).comap (h n)) :=
        Integrable.of_bound
          (T.continuous.measurable.comp ((he n).comp (hh n).measurable)).aestronglyMeasurable
          ‖T‖ (ae_of_all _ fun p => T.norm_coe_le_norm _)
      have hi2 : Integrable (fun p => T (e' (φ p))) ((ν n : Measure (Y n)).comap (h n)) :=
        Integrable.of_bound (T.continuous.comp hιc).measurable.aestronglyMeasurable
          ‖T‖ (ae_of_all _ fun p => T.norm_coe_le_norm _)
      have hmass : ((ν n : Measure (Y n)).comap (h n)).real univ ≤ 1 := by
        rw [measureReal_def, (hh n).comap_apply]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      rw [← integral_comp_comap_of_ae_notMem_range (hh n) (ν n : Measure (Y n))
        (F := fun x => T (e n x)) (ae_of_all _ hvan), dist_zero_right, ← integral_sub hi1 hi2]
      calc ‖∫ p, (T (e n (h n p)) - T (e' (φ p))) ∂(ν n : Measure (Y n)).comap (h n)‖
          ≤ ε / 2 * ((ν n : Measure (Y n)).comap (h n)).real univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ hpt)
        _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left hmass (half_pos hε).le
        _ < ε := by linarith
    have hlim := (hconv' T).sub hdiff
    simpa using hlim
  -- the limit along `G`
  have hG := KS G hG2
  simp only [hG1] at hG
  -- the auxiliary test function `H`, vanishing on `e' (φ N)`
  have hHb : ∀ z, ‖|G z| * min 1 (infDist z ((fun p => e' (φ p)) '' K₁))‖ ≤ max C 0 := fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (le_min zero_le_one infDist_nonneg)]
    calc |G z| * min 1 (infDist z ((fun p => e' (φ p)) '' K₁)) ≤ max C 0 * 1 :=
          mul_le_mul (hGM z) (min_le_left _ _) (le_min zero_le_one infDist_nonneg) hM0
      _ = max C 0 := mul_one _
  set H : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => |G z| * min 1 (infDist z ((fun p => e' (φ p)) '' K₁)))
    ((continuous_abs.comp G.continuous).mul (continuous_const.min (continuous_infDist_pt _)))
    (max C 0) hHb with hHdef
  have hHz : ∀ z, H z = |G z| * min 1 (infDist z ((fun p => e' (φ p)) '' K₁)) := fun z => rfl
  have hH2 : ∀ z, H z ≠ 0 → ∃ q ∈ tsupport f, dist z (e' (φ q)) < η := fun z hz =>
    hG2 z fun h0 => hz (by rw [hHz, h0, abs_zero, zero_mul])
  have hH0 : ∀ p, H (e' (φ p)) = 0 := by
    intro p
    rw [hHz]
    by_cases hp : p ∈ K₁
    · rw [infDist_zero_of_mem (mem_image_of_mem (fun p => e' (φ p)) hp),
        min_eq_right zero_le_one, mul_zero]
    · rw [hG1, hfK₀ p fun h => hp (hK₀K₁ h), abs_zero, zero_mul]
  have hHint : ∫ y, H (e' y) ∂(ν' : Measure Y') = 0 := by
    have h1 := KS H hH2
    simp only [hH0, integral_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hHi : Integrable (fun y => H (e' y)) (ν' : Measure Y') :=
    Integrable.of_bound (H.continuous.comp he').measurable.aestronglyMeasurable
      ‖H‖ (ae_of_all _ fun y => H.norm_coe_le_norm _)
  have hHae : (fun y => H (e' y)) =ᵐ[(ν' : Measure Y')] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => by
      rw [hHz]
      exact mul_nonneg (abs_nonneg _) (le_min zero_le_one infDist_nonneg)) hHi).1 hHint
  -- `G ∘ e'` vanishes almost everywhere off `φ N`
  have hGae : ∀ᵐ y ∂(ν' : Measure Y'), y ∉ range φ → G (e' y) = 0 := by
    filter_upwards [hHae] with y hy hyr
    have hyS : e' y ∉ (fun p => e' (φ p)) '' K₁ := by
      rintro ⟨p, -, hp⟩
      exact hyr ⟨p, he'i hp⟩
    have hpos : 0 < infDist (e' y) ((fun p => e' (φ p)) '' K₁) :=
      (hSc.isClosed.notMem_iff_infDist_pos hSne).1 hyS
    have hy' : |G (e' y)| * min 1 (infDist (e' y) ((fun p => e' (φ p)) '' K₁)) = 0 := hy
    rcases mul_eq_zero.1 hy' with h0 | h0
    · exact abs_eq_zero.1 h0
    · exact absurd h0 (lt_min one_pos hpos).ne'
  have hlim : ∫ y, G (e' y) ∂(ν' : Measure Y') = ∫ p, f p ∂(ν' : Measure Y').comap φ := by
    rw [← integral_comp_comap_of_ae_notMem_range hφm (ν' : Measure Y') (F := fun y => G (e' y))
      hGae]
    simp only [hG1]
  rw [← hlim]
  exact hG

end Abstract

/-! ### The limit maps: vague convergence at a time of `Q` -/

section Realization

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime} {D : Realization P C J H L τ xInf xs}

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **S2: vague convergence on `M'` from `W₁` convergence in `Z_w`**, with the weakest hypotheses
found (L6c step S2; the `hconv` input of the density identity at a time of `Q`, for Claim
9.23.4(a) and the conjugate half of Claim 9.23.8). Let `w ∈ Q` and let `ν_n` be probability
measures on the stage slices `X^{idx(d(ψ n))}_w`, `ψ → ∞`, whose embeddings into `Z_w` converge
in `W₁` to the embedding of `ν'` on `X^∞_w` (as Claim 9.23.1 gives for conjugate heat flows).
If the slice maps restricted to `M'` and the limit map `φ_{∞,w}` of Claim 9.23.3 are measurable
embeddings on `M'`, then `∫ f d(φ_{d(ψ n),w}^* ν_n) → ∫ f d(φ_{∞,w}^* ν')` for every continuous
compactly supported `f` on `M'`. Openness of `φ_{∞,w}(M')` is not needed. -/
theorem LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding
    (Φ : LimitMap D) {w : ℝ} (hwQ : w ∈ Φ.Q)
    (hφm : MeasurableEmbedding fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (hemb : ∀ n, MeasurableEmbedding fun p : D.spaceOpens =>
      D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1)
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))) atTop (𝓝 0))
    (f : D.spaceOpens → ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) :
    Tendsto (fun n => ∫ p, f p ∂((ν n : Measure _).comap
        fun p : D.spaceOpens => D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1)) atTop
      (𝓝 (∫ p, f p ∂((ν' : Measure _).comap
        fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩))) := by
  have hgood := Φ.good w hwQ
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  have hk : Tendsto (fun n => Φ.d (ψ n)) atTop atTop := Φ.strictMono_d.tendsto_atTop.comp hψ
  have he : ∀ n, Measurable (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩) := fun n =>
    (C.continuous_embedding _ _).measurable
  have he' : Continuous (C.embedding none ⟨w, hgood.2.2.1⟩) := C.continuous_embedding _ _
  have hφ : Continuous fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩ :=
    (Φ.isEmbedding w hwQ).continuous.comp (continuous_subtype_val.subtype_mk _)
  -- the slice maps converge uniformly on compacts of `M'` (Claim 9.23.3)
  have hunif : ∀ K : Set D.spaceOpens, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ K,
      dist (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩
          (D.slice (Φ.d (ψ n)) hgood.1 p.1))
        (C.embedding none ⟨w, hgood.2.2.1⟩ (Φ.map w hwQ ⟨p.1, p.2⟩)) < ε := by
    intro K hK ε hε
    have hKs : Subtype.val '' K ⊆ D.space := by
      rintro _ ⟨p, -, rfl⟩
      exact p.2
    filter_upwards [hψ.eventually (Φ.tendsto w hwQ _ hKs (hK.image continuous_subtype_val) ε hε)]
      with n hn p hp
    exact hn (hc n) p.1 ⟨p, hp, rfl⟩
  refine tendsto_integral_comap_of_tendsto_integral_comp
    (Z := C.Space ⟨w, C.subset_ambient none hgood.2.2.1⟩)
    (Y := fun n => (P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) hgood.1⟩)
    (fun n => C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩) he he'
    (C.isometry_embedding _ _).injective
    (fun n (p : D.spaceOpens) => D.slice (Φ.d (ψ n)) hgood.1 p.1) hemb hφ hφm ν ν'
    (tendsto_of_tendsto_wassersteinOnePrimal (Z := C.Space ⟨w, C.subset_ambient none hgood.2.2.1⟩)
      hW) hunif
    ?_ f hf hfs
  -- localization near a compact set (stage geometry and the short-range isometry of `φ_{∞,w}`)
  intro K₀ hK₀
  have hK₀' : IsCompact (Subtype.val '' K₀ : Set L.domain) := hK₀.image continuous_subtype_val
  have hK₀s : (Subtype.val '' K₀ : Set L.domain) ⊆ D.space := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  obtain ⟨r₁, hr₁, K₁, hK₁c, hK₁s, hK₁⟩ :=
    exists_forall_riemannianEDistOf_lt_mem_of_subset (D.limitMetric w) hK₀' D.isOpen_space hK₀s
  obtain ⟨δ, hδ, hiso⟩ := Φ.isometry_short w hwQ
  obtain ⟨R₁, hR₁, hlow, -⟩ := exists_eventually_riemannianEDistOf_comparison (D.limitMetric w)
    (fun n => L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))) (l := atTop)
    (fun K hK ε hε => hk.eventually (D.eventually_quadratic_bounds hgood.1 hK hε)) hK₀'
  set η : ℝ := min (D.ρ₀ / 2) (min (r₁ / 8) (min (R₁ / 4) δ)) with hηdef
  have hη : 0 < η := lt_min (half_pos D.ρ₀_pos)
    (lt_min (by positivity) (lt_min (by positivity) hδ))
  have hηρ : η ≤ D.ρ₀ / 2 := min_le_left _ _
  have hηr : η ≤ r₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηR : η ≤ R₁ / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηδ : η ≤ δ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨η, hη, Subtype.val ⁻¹' K₁, ?_, ?_, ?_⟩
  · refine Subtype.isCompact_iff.2 ?_
    rwa [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hK₁s hx⟩, rfl⟩]
  · rintro p ⟨q, hq, hd⟩
    rw [(C.isometry_embedding none _).dist_eq] at hd
    have hd' : edist (Φ.map w hwQ ⟨q.1, q.2⟩) (Φ.map w hwQ ⟨p.1, p.2⟩) < ENNReal.ofReal η := by
      rw [edist_dist, dist_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hd
    have heq := hiso _ _ (hd'.trans_le (ENNReal.ofReal_le_ofReal hηδ))
    exact hK₁ q.1 ⟨q, hq, rfl⟩ p.1 ((le_of_eq heq.symm).trans_lt
      (hd'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
  · filter_upwards [hlow (1 / 2) (by norm_num) (by norm_num), hunif K₀ hK₀ η hη] with n hn₁ hn₂
    rintro x ⟨q, hq, hd⟩
    have h2 : dist x (D.slice (Φ.d (ψ n)) hgood.1 q.1) < 2 * η := by
      rw [← (C.isometry_embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩).dist_eq]
      calc _ ≤ dist (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩ x)
              (C.embedding none ⟨w, hgood.2.2.1⟩ (Φ.map w hwQ ⟨q.1, q.2⟩)) +
            dist (C.embedding none ⟨w, hgood.2.2.1⟩ (Φ.map w hwQ ⟨q.1, q.2⟩))
              (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩
                (D.slice (Φ.d (ψ n)) hgood.1 q.1)) := dist_triangle _ _ _
        _ < η + η := add_lt_add hd (by rw [dist_comm]; exact hn₂ q hq)
        _ = 2 * η := by ring
    obtain ⟨p, hp, rfl⟩ := D.ball_slice_subset_image (Φ.d (ψ n)) hgood.1 (hgood.2.2.2.2 _)
      (subset_closure (hK₀s ⟨q, hq, rfl⟩)) (ρ := 2 * η) (by linarith) (mem_ball.2 h2)
    have hpR : riemannianEDistOf (L.pullback (Φ.d (ψ n)) (w - τ (L.sub (Φ.d (ψ n))))) q.1 p <
        ENNReal.ofReal (1 / 2 * R₁) := hp.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have h3 := hn₁ q.1 ⟨q, hq, rfl⟩ p hpR
    have h4 : riemannianEDistOf (D.limitMetric w) q.1 p ≤ ENNReal.ofReal (4 * η) := by
      have h5 : ENNReal.ofReal (1 / 2) * riemannianEDistOf (D.limitMetric w) q.1 p ≤
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 * η) := by
        rw [← ENNReal.ofReal_mul (by norm_num), show (1 : ℝ) / 2 * (4 * η) = 2 * η by ring]
        exact h3.trans hp.le
      exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h5
    have hpK : p ∈ K₁ := hK₁ q.1 ⟨q, hq, rfl⟩ p
      (h4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr₁).2 (by linarith)))
    exact ⟨⟨p, hK₁s hpK⟩, hpK, rfl⟩

/-- **S2 in the form of the scout probe** (`L6cProbe.lean`, l.281; L6c step S2, the `hconv` input
of the density identity at a time of `Q` for Claim 9.23.4(a) and the conjugate half of Claim
9.23.8). At `w ∈ Q`, with `φ_{∞,w}` an open embedding (Air's CP-B (7b), here a hypothesis), `ψ`
strictly increasing, measurable slice maps and `W₁` convergence of the embedded stage measures in
`Z_w` to the embedded `ν'`, the pull-backs to `M'` converge vaguely to `φ_{∞,w}^* ν'` on nonnegative
continuous compactly supported test functions. A corollary of
`LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding`. -/
theorem LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal (Φ : LimitMap D)
    {w : ℝ} (hwQ : w ∈ Φ.Q) (hopen : IsOpenEmbedding (Φ.map w hwQ))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hc : ∀ n, w ∈ C.times (some (D.idx (Φ.d (ψ n)))))
    (hemb : ∀ n, MeasurableEmbedding (D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1))
    (ν : ∀ n, ProbabilityMeasure ((P (some (D.idx (Φ.d (ψ n))))).flow.Slice
      ⟨w, D.times_some (Φ.d (ψ n)) (Φ.good w hwQ).1⟩))
    (ν' : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none (Φ.good w hwQ).1⟩))
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((ν n).map (C.embedding (some (D.idx (Φ.d (ψ n)))) ⟨w, hc n⟩))
      (ν'.map (C.embedding none ⟨w, (Φ.good w hwQ).2.2.1⟩))) atTop (𝓝 0)) :
    ∀ f : D.spaceOpens → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun n => ∫ p, f p ∂((ν n : Measure _).comap
          fun p : D.spaceOpens => D.slice (Φ.d (ψ n)) (Φ.good w hwQ).1 p.1)) atTop
        (𝓝 (∫ p, f p ∂((ν' : Measure _).comap
          fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩))) := by
  intro f hf hfs _
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  have : BorelSpace L.domain := borelSpace_borelOf _
  have hval : MeasurableEmbedding (Subtype.val : D.spaceOpens → L.domain) :=
    D.spaceOpens.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hopen' : IsOpenEmbedding fun p : D.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩ :=
    hopen.comp IsOpenEmbedding.id
  exact Φ.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal_of_measurableEmbedding hwQ
    hopen'.measurableEmbedding hψ.tendsto_atTop hc (fun n => (hemb n).comp hval) ν ν' hW f hf hfs

end Realization

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
