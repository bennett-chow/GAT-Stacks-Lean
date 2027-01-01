/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216NashSliceContinuityProof
import RicciFlow.Bamler.Structure.Box211DiagonalAssembly
import RicciFlow.Bamler.Entropy.NashAllDimensions
import RicciFlow.Bamler.MetricFlow.DualTransport
import RicciFlow.MeasureTheory.WassersteinOne.Duality
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric

/-! # The Nash comparison of Bamler I, Thm 5.9, on a noncollapsed limit

Bamler I, arXiv:2008.07093, Theorem 5.9 (variation of the pointed Nash entropy in the base
point), passed to the limit of Bamler III, arXiv:2009.03243v2, Subsection 2.3, by Theorem 2.10
(box #3), as in the limit argument of `RF-30-arxiv-2.tex`, l.7598.

* `box216NashLimitComparison` (**over `Box210NullEveryStatement`**):
  `Box216NashLimitComparisonStatement`. With `s = t - τ < r < t`,
  `c = (n / (r - s) + n / (2 (s + R)))^{1/2}` for a fixed `R` with `-s < R < T_∞`.
* `box216NashSliceContinuity` (**over `Box210NullEveryStatement`**):
  `Box216NashSliceContinuityStatement`, through `box216NashSliceContinuity_of_comparison`.

The proof (`box216NashLimitComparison_of_children`): row points `x_{j,i} → x_j` within `𝔉` at
the time `t` eventually (`exists_pointConvergesWithin_of_full_times`); their smooth entropies
converge to `𝒩_{x_j}(τ)` (`box211_rowNash_tendsto`, box #3, the null condition being the only
open input); on rows existing on `(-R, 0)` the maximum principle gives
`R(·, s) ≥ -n / (2 (s + R))` (`box216_row_scalar_ge`), so the smooth comparison
`pointedNashEntropy_comparison_all_dimensions_on` holds at every `r' ∈ ((s + r)/2, r)` with the
constant `c`. For almost every such `r'` the row distances are frequently at most the limit
distance plus `ε` (`Box216KernelWassersteinLiminfStatement`, proved), which is at most the one
at `r` (`box216_wassersteinOne_kernel_mono`); letting `r' ↗ r` removes the log loss.

Two intermediate statements are proved here:
* `box216RowKernelWasserstein`: the dual `W₁` of two kernels of a row support pair is the
  smooth one under `g_{i,r}` (full support of `μ_{i,r}` and the support isometry).
* `box216KernelWassersteinLiminf`: the a.e.-time `liminf` bound, from Definition 6.10 of
  Bamler II (exceptional sets of vanishing volume on rational windows), Kantorovich–Rubinstein
  duality on the slices, and the triangle inequality for embedded primal transport.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal ENNReal Manifold

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Row identity for the kernel distance** (proved, `box216RowKernelWasserstein`). On the
support pair of `μ_i`, the dual `W₁` distance of the kernels of `z₁ ∈ 𝒳^i_{t₁}`,
`z₂ ∈ 𝒳^i_{t₂}` at an earlier time `r` is the dual `W₁` distance, for `d_{g_{i,r}}`, of the
smooth conjugate heat kernels `K_i(z_j, t_j; ·, r) dg_{i,r}`. *Why true:* `μ_{i,r}` has full
support (`r` has later row times and `K_i > 0`), so the support slice is isometric to
`(M_i, d_{g_{i,r}})` and the kernels of the pair are the original rows. -/
def Box216RowKernelWassersteinStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (r t₁ t₂ : limitTimes (L.toSmoothSeq.T i)) (h₁ : r < t₁) (h₂ : r < t₂)
    (z₁ : (L.toSmoothSeq.pair i).flow.Slice t₁) (z₂ : (L.toSmoothSeq.pair i).flow.Slice t₂),
    ProbabilityMeasure.wassersteinOne
        ((L.toSmoothSeq.pair i).flow.kernelProbability r t₁ h₁.le z₁)
        ((L.toSmoothSeq.pair i).flow.kernelProbability r t₂ h₂.le z₂) =
      letI : PseudoMetricSpace (L.toSmoothSeq.M i) := (L.g i r).toPseudoMetricSpace
      ProbabilityMeasure.wassersteinOne
        (conjugateKernelProbabilityOn (L.g i) (L.K i) (L.toSmoothSeq.isKernel i)
          (limitTimes_ordConnected _) r.2 t₁.2 h₁.le z₁.val)
        (conjugateKernelProbabilityOn (L.g i) (L.K i) (L.toSmoothSeq.isKernel i)
          (limitTimes_ordConnected _) r.2 t₂.2 h₂.le z₂.val)

/-- **Liminf of the row kernel distances** (proved, `box216KernelWassersteinLiminf`; Bamler II,
Definition 6.10 with Definition 6.7). For row points converging within `𝔉` to `x₁, x₂ ∈ 𝒳_t`,
for almost every limit time `r < t` and every `ε > 0`, frequently `r` is a time of the row
before both row points and the row distance `d_{W₁}(ν_{x_{1,i};r}, ν_{x_{2,i};r})` is at most
`d_{W₁}(ν_{x₁;r}, ν_{x₂;r}) + ε`. *Why true:* on each rational window below `t` the exceptional
sets of the two convergences have volume `→ 0`, so a.e. `r` avoids both frequently; there the
embedded kernels are `ε/2`-close, and the triangle inequality for embedded transport with
Kantorovich–Rubinstein duality on the complete separable slices gives the bound. -/
def Box216KernelWassersteinLiminfStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t : L.limit.times) (x₁ x₂ : L.flow.Slice t)
    (X₁ X₂ : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime),
    X₁ none = ⟨t, x₁⟩ → X₂ none = ⟨t, x₂⟩ →
    L.C.PointConvergesWithin (fun o => (X₁ o).time) (fun o => (X₁ o).point) ∅ →
    L.C.PointConvergesWithin (fun o => (X₂ o).time) (fun o => (X₂ o).point) ∅ →
    ∀ᵐ r : ℝ, ∀ (hr : r ∈ L.limit.times) (hrt : r < (t : ℝ)) (ε : ℝ), 0 < ε →
      ∃ᶠ i in atTop, ∃ (hri : r ∈ limitTimes (L.toSmoothSeq.T i))
        (h₁ : r < ((X₁ (some i)).time : ℝ)) (h₂ : r < ((X₂ (some i)).time : ℝ)),
        (ProbabilityMeasure.wassersteinOne
          ((L.toSmoothSeq.pair i).flow.kernelProbability ⟨r, hri⟩ (X₁ (some i)).time h₁.le
            (X₁ (some i)).point)
          ((L.toSmoothSeq.pair i).flow.kernelProbability ⟨r, hri⟩ (X₂ (some i)).time h₂.le
            (X₂ (some i)).point)).toReal ≤
        (ProbabilityMeasure.wassersteinOne
          (L.flow.kernelProbability ⟨r, hr⟩ t (show (⟨r, hr⟩ : L.limit.times) ≤ t from hrt.le) x₁)
          (L.flow.kernelProbability ⟨r, hr⟩ t
            (show (⟨r, hr⟩ : L.limit.times) ≤ t from hrt.le) x₂)).toReal + ε

/-- Backward kernels of a metric flow are `W₁`-monotone in the earlier time (Bamler II,
monotonicity of `W₁` along conjugate heat flows, `ConjugateHeatFlow.wassersteinOne_le`). -/
theorem box216_wassersteinOne_kernel_mono {I : Set ℝ} (F : MetricFlow I) {r' r t : I}
    (h1 : r' ≤ r) (h2 : r ≤ t) (x y : F.Slice t) :
    ProbabilityMeasure.wassersteinOne (F.kernelProbability r' t (h1.trans h2) x)
        (F.kernelProbability r' t (h1.trans h2) y) ≤
      ProbabilityMeasure.wassersteinOne (F.kernelProbability r t h2 x)
        (F.kernelProbability r t h2 y) := by
  have hS : I ∩ Iic (t : ℝ) ⊆ I := inter_subset_left
  have hle : ∀ s ∈ I ∩ Iic (t : ℝ), s ≤ (t : ℝ) := fun s hs => hs.2
  exact ConjugateHeatFlow.wassersteinOne_le (F.restrict hS) (kernelFlowFrom F t x hS hle)
    (kernelFlowFrom F t y hS hle) ⟨r', r'.2, h1.trans h2⟩ ⟨r, r.2, h2⟩ h1

/-- The dual `W₁` distance is invariant under push-forward by an isometric equivalence. -/
theorem box216_wassersteinOne_map_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (μ ν : ProbabilityMeasure X) :
    ProbabilityMeasure.wassersteinOne (μ.map e) (ν.map e) =
      ProbabilityMeasure.wassersteinOne μ ν := by
  refine le_antisymm ?_ ?_
  · simpa using ProbabilityMeasure.wassersteinOne_map_le μ ν e.isometry.lipschitzWith
  · have h := ProbabilityMeasure.wassersteinOne_map_le (μ.map e) (ν.map e)
      e.symm.isometry.lipschitzWith
    have hmap : ∀ ξ : ProbabilityMeasure X, (ξ.map e).map e.symm = ξ := fun ξ => by
      apply Subtype.ext
      change ((ξ : Measure X).map e).map e.symm = ξ
      rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
        e.symm_comp_self, Measure.map_id]
    rw [hmap, hmap] at h
    simpa using h

/-- **Child A, proved: the row kernel distance is the smooth one.** -/
theorem box216RowKernelWasserstein : Box216RowKernelWassersteinStatement := by
  intro n _ Y₀ τ₀ Tinf L i r t₁ t₂ h₁ h₂ z₁ z₂
  let S := L.toSmoothSeq
  have hr : (r : ℝ) ∈ limitTimes (S.T i) := r.2
  have hT : (r : ℝ) / 2 ∈ limitTimes (S.T i) := by
    refine ⟨by linarith [hr.1], lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hr.2⟩
    linarith [hr.1]
  have htT : r < (⟨_, hT⟩ : limitTimes (S.T i)) := by
    change (r : ℝ) < (r : ℝ) / 2
    linarith [hr.1]
  have hfull : ((S.μ i).probability r : Measure ((S.rowFlow i).Slice r)).support = univ := by
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ r ⟨_, hT⟩ htT]
    unfold metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ htT
  let e := ofConjugateHeatFlowSupportSliceIsometry (S.μ i) r hfull
  have hmap : ∀ (t : limitTimes (S.T i)) (h : r ≤ t) (z : (S.pair i).flow.Slice t),
      ((S.pair i).flow.kernelProbability r t h z).map e =
        (S.rowFlow i).kernelProbability r t h z.val := fun t h z => by
    apply Subtype.ext
    exact ofConjugateHeatFlowSupport_map_kernel (S.μ i) r t h z
  rw [← box216_wassersteinOne_map_isometryEquiv e, hmap, hmap]
  have hk : ∀ (t : limitTimes (S.T i)) (h : r ≤ t) (x : L.toSmoothSeq.M i),
      (S.rowFlow i).kernelProbability r t h x = conjugateKernelProbabilityOn (L.g i) (L.K i)
        (L.toSmoothSeq.isKernel i) (limitTimes_ordConnected _) r.2 t.2 h x := fun t h x => by
    apply Subtype.ext
    exact metricFlowOfRicciFlowOn_kernel _ _ _ h x
  exact congrArg₂ ProbabilityMeasure.wassersteinOne (hk t₁ h₁.le z₁.val) (hk t₂ h₂.le z₂.val)

/-- The scalar lower bound of the maximum principle on a row that exists on `(-R, 0)`
(Bamler I, `Lem_lower_scal`; `IsRicciFlowOn.scalar_lower_bound_csInf`). -/
theorem box216_row_scalar_ge {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {R : ℝ}
    (hRT : ENNReal.ofReal R < L.toSmoothSeq.T i) {s : ℝ} (hs : s ∈ Ioo (-R) 0)
    (y : L.toSmoothSeq.M i) :
    -((n : ℝ) / (2 * (s + R))) ≤ metricScalarAt (L.g i s) y := by
  have hsub : Ioo (-R) 0 ⊆ limitTimes (L.toSmoothSeq.T i) := fun r hr =>
    ⟨hr.2, (ENNReal.ofReal_le_ofReal (by linarith [hr.1])).trans_lt hRT⟩
  have hlo : -R < (0 : ℝ) := hs.1.trans hs.2
  have h := ((L.toSmoothSeq.isRicciFlowOn i).mono hsub).scalar_lower_bound_csInf ordConnected_Ioo
    bddBelow_Ioo hs (by rw [csInf_Ioo hlo]; exact hs.1) y
  rw [csInf_Ioo hlo, finrank_euclideanSpace_fin, sub_neg_eq_add, neg_div] at h
  exact h

/-- The set of times lying eventually in sets of vanishing volume is null. -/
theorem box216_volume_eventually_mem_eq_zero {E : ℕ → Set ℝ}
    (hE : Tendsto (fun k => volume (E k)) atTop (𝓝 0)) :
    volume {r : ℝ | ∀ᶠ k in atTop, r ∈ E k} = 0 := by
  have hset : {r : ℝ | ∀ᶠ k in atTop, r ∈ E k} = ⋃ N : ℕ, ⋂ k ≥ N, E k := by
    ext r
    simp [eventually_atTop]
  rw [hset]
  refine measure_iUnion_null fun N => ?_
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hE ?_)
  filter_upwards [eventually_ge_atTop N] with k hk
  exact measure_mono (biInter_subset_of_mem hk)

/-- **Unpacking the point convergence** of `X` within `𝔉` on a compact window `[a, b]` below
the limit time (Bamler II, Def 6.10 with Def 6.7): exceptional sets of vanishing volume outside
which, eventually, the times are row times before the row point, embedded for the row and the
limit, and the embedded kernels are `ε`-close in primal `W₁`. -/
theorem box216_kernel_primal_close {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hc : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    {a b : ℝ} (hab : Icc a b ⊆ L.limit.times ∩ Iio ((X none).time : ℝ)) :
    ∃ E : ℕ → Set ℝ, Tendsto (fun k => volume (E k)) atTop (𝓝 0) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ (r : ℝ) (hr : r ∈ L.limit.times)
        (hrt : r < ((X none).time : ℝ)), r ∈ Icc a b → r ∉ E k →
        ∃ (hri : r ∈ limitTimes (L.toSmoothSeq.T k)) (h : r < ((X (some k)).time : ℝ))
          (hck : r ∈ L.C.times (some k)) (hcn : r ∈ L.C.times none),
          ProbabilityMeasure.wassersteinOnePrimal
            (((L.toSmoothSeq.pair k).flow.kernelProbability ⟨r, hri⟩ (X (some k)).time h.le
              (X (some k)).point).map (L.C.embedding (some k) ⟨r, hck⟩))
            ((L.flow.kernelProbability ⟨r, hr⟩ (X none).time
              (show (⟨r, hr⟩ : L.limit.times) ≤ (X none).time from hrt.le) (X none).point).map
                (L.C.embedding none ⟨r, hcn⟩)) ≤ ε := by
  obtain ⟨-, hcc⟩ := (Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc
  obtain ⟨-, -, E, -, hEv, hvol, hW⟩ := hcc a b hab
  refine ⟨E, hvol, fun ε hε => ?_⟩
  filter_upwards [hEv, hW ε hε] with k hk hWk
  intro r hr hrt hrI hrE
  obtain ⟨-, heq, hcommon⟩ := hk
  have hA : r ∈ limitTimes Tinf := L.limit.subset hr
  have hr0 : r ∈ ((pairFamily L.toSmoothSeq Tinf L.limit none).times ∩
      Iio ((X none).time : ℝ) ∩ (limitTimes Tinf ∩ Icc a b)) \ E k :=
    ⟨⟨⟨hr, hrt⟩, hA, hrI⟩, hrE⟩
  have hrk := heq.symm ▸ hr0
  have hcm := hcommon hr0
  exact ⟨hrk.1.1.1, hrk.1.1.2, hcm.1.1, hcm.2.1, hWk r hrk.1.1 hr0.1.1 hcm hrE⟩

/-- **Liminf of the row kernel distances, proved** (`Box216KernelWassersteinLiminfStatement`). -/
theorem box216KernelWassersteinLiminf : Box216KernelWassersteinLiminfStatement := by
  intro n _ Y₀ τ₀ Tinf L t x₁ x₂ X₁ X₂ hX₁ hX₂ hc₁ hc₂
  have ht0 : (t : ℝ) < 0 := (L.limit.subset t.2).1
  have hB₁ := fun a b => box216_kernel_primal_close L X₁ hc₁ (a := a) (b := b)
  have hB₂ := fun a b => box216_kernel_primal_close L X₂ hc₂ (a := a) (b := b)
  rw [hX₁] at hB₁
  rw [hX₂] at hB₂
  choose E₁ hE₁ using fun (pq : ℚ × ℚ) (h : Icc (pq.1 : ℝ) pq.2 ⊆ L.limit.times ∩ Iio (t : ℝ)) =>
    hB₁ pq.1 pq.2 h
  choose E₂ hE₂ using fun (pq : ℚ × ℚ) (h : Icc (pq.1 : ℝ) pq.2 ⊆ L.limit.times ∩ Iio (t : ℝ)) =>
    hB₂ pq.1 pq.2 h
  classical
  let E : ℚ × ℚ → ℕ → Set ℝ := fun pq k =>
    if h : Icc (pq.1 : ℝ) pq.2 ⊆ L.limit.times ∩ Iio (t : ℝ) then E₁ pq h k ∪ E₂ pq h k else ∅
  have hnull : ∀ᵐ r : ℝ, ∀ pq : ℚ × ℚ, ¬ ∀ᶠ k in atTop, r ∈ E pq k := by
    refine ae_all_iff.2 fun pq => ?_
    rw [ae_iff]
    simp only [not_not]
    refine box216_volume_eventually_mem_eq_zero ?_
    by_cases h : Icc (pq.1 : ℝ) pq.2 ⊆ L.limit.times ∩ Iio (t : ℝ)
    · have hE' : ∀ k, E pq k = E₁ pq h k ∪ E₂ pq h k := fun k => dite_eq_left_of_eq_true (eq_true h)
      simp only [hE']
      have hsum : Tendsto (fun k => volume (E₁ pq h k) + volume (E₂ pq h k)) atTop (𝓝 0) := by
        simpa using (hE₁ pq h).1.add (hE₂ pq h).1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) fun _ => measure_union_le _ _
    · have hE' : ∀ k, E pq k = ∅ := fun k => dite_eq_right_of_eq_false (eq_false h)
      simp only [hE', measure_empty]
      exact tendsto_const_nhds
  filter_upwards [hnull] with r hr hr' hrt ε hε
  -- a rational window `[p, q]` around `r` below `t`
  have hA : r ∈ limitTimes Tinf := L.limit.subset hr'
  obtain ⟨R, -, hR1, hR2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hA.2
  have hrR : -r < R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hA.1])).1 hR1
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show -R < r by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrt
  have hpq : Icc ((p, q).1 : ℝ) (p, q).2 ⊆ L.limit.times ∩ Iio (t : ℝ) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.1 hy
    have hy1' : (p : ℝ) ≤ y := hy1
    have hy2' : y ≤ (q : ℝ) := hy2
    refine ⟨?_, show y < (t : ℝ) by linarith⟩
    rw [L.times_eq]
    exact ⟨by linarith, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hR2⟩
  have hrI : r ∈ Icc ((p, q).1 : ℝ) (p, q).2 := ⟨hp2.le, hq1.le⟩
  have hfreq : ∃ᶠ k in atTop, r ∉ E₁ (p, q) hpq k ∪ E₂ (p, q) hpq k := by
    have h' : ∀ k, E (p, q) k = E₁ (p, q) hpq k ∪ E₂ (p, q) hpq k := fun k =>
      dite_eq_left_of_eq_true (eq_true hpq)
    have := hr (p, q)
    simp only [h'] at this
    exact Filter.not_eventually.1 this
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  have hfin : ProbabilityMeasure.wassersteinOne
      (L.flow.kernelProbability ⟨r, hr'⟩ t (show (⟨r, hr'⟩ : L.limit.times) ≤ t from hrt.le) x₁)
      (L.flow.kernelProbability ⟨r, hr'⟩ t
        (show (⟨r, hr'⟩ : L.limit.times) ≤ t from hrt.le) x₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top x₁ x₂) (wassersteinOne_kernel_le_edist L.flow _ t _ x₁ x₂)
  refine (hfreq.and_eventually (((hE₁ (p, q) hpq).2 _ hε2).and
    ((hE₂ (p, q) hpq).2 _ hε2))).mono ?_
  rintro k ⟨hk, hk1, hk2⟩
  rw [mem_union, not_or] at hk
  obtain ⟨hri, h1, hck, hcn, hW1⟩ := hk1 r hr' hrt hrI hk.1
  obtain ⟨hri', h2, hck', hcn', hW2⟩ := hk2 r hr' hrt hrI hk.2
  refine ⟨hri, h1, h2, ?_⟩
  have hφ : Isometry (α := (L.toSmoothSeq.pair k).flow.Slice ⟨r, hri⟩)
      (L.C.embedding (some k) ⟨r, hck⟩) := L.C.isometry_embedding (some k) ⟨r, hck⟩
  have hψ : Isometry (α := L.flow.Slice ⟨r, hr'⟩) (L.C.embedding none ⟨r, hcn⟩) :=
    L.C.isometry_embedding none ⟨r, hcn⟩
  set K₁ := (L.toSmoothSeq.pair k).flow.kernelProbability ⟨r, hri⟩ (X₁ (some k)).time h1.le
    (X₁ (some k)).point with hK₁
  set K₂ := (L.toSmoothSeq.pair k).flow.kernelProbability ⟨r, hri⟩ (X₂ (some k)).time h2.le
    (X₂ (some k)).point with hK₂
  set N₁ := L.flow.kernelProbability ⟨r, hr'⟩ t
    (show (⟨r, hr'⟩ : L.limit.times) ≤ t from hrt.le) x₁ with hN₁
  set N₂ := L.flow.kernelProbability ⟨r, hr'⟩ t
    (show (⟨r, hr'⟩ : L.limit.times) ≤ t from hrt.le) x₂ with hN₂
  have hW1' : ProbabilityMeasure.wassersteinOnePrimal (K₁.map (L.C.embedding (some k) ⟨r, hck⟩))
      (N₁.map (L.C.embedding none ⟨r, hcn⟩)) ≤ ENNReal.ofReal (ε / 2) := hW1
  have hW2' : ProbabilityMeasure.wassersteinOnePrimal (K₂.map (L.C.embedding (some k) ⟨r, hck⟩))
      (N₂.map (L.C.embedding none ⟨r, hcn⟩)) ≤ ENNReal.ofReal (ε / 2) := hW2
  have hrow : ProbabilityMeasure.wassersteinOne K₁ K₂ =
      ProbabilityMeasure.wassersteinOnePrimal (K₁.map (L.C.embedding (some k) ⟨r, hck⟩))
        (K₂.map (L.C.embedding (some k) ⟨r, hck⟩)) := by
    rw [ProbabilityMeasure.wassersteinOnePrimal_map_eq_of_complete_source K₁ K₂ hφ,
      ProbabilityMeasure.wassersteinOnePrimal_eq_wassersteinOne]
  have hlim : ProbabilityMeasure.wassersteinOnePrimal (N₁.map (L.C.embedding none ⟨r, hcn⟩))
      (N₂.map (L.C.embedding none ⟨r, hcn⟩)) = ProbabilityMeasure.wassersteinOne N₁ N₂ := by
    rw [ProbabilityMeasure.wassersteinOnePrimal_map_eq_of_complete_source N₁ N₂ hψ,
      ProbabilityMeasure.wassersteinOnePrimal_eq_wassersteinOne]
  have htri₁ := ProbabilityMeasure.wassersteinOnePrimal_map_triangle K₁ N₁ K₂ hφ hψ hφ
  have htri₂ := ProbabilityMeasure.wassersteinOnePrimal_map_triangle N₁ N₂ K₂ hψ hψ hφ
  have hcomm := ProbabilityMeasure.wassersteinOnePrimal_map_comm K₂ N₂ hφ hψ
  have hbound : ProbabilityMeasure.wassersteinOne K₁ K₂ ≤
      ENNReal.ofReal ((ProbabilityMeasure.wassersteinOne N₁ N₂).toReal + ε) := by
    rw [hrow, ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hfin]
    calc _ ≤ _ := htri₁
      _ ≤ ENNReal.ofReal (ε / 2) + (ProbabilityMeasure.wassersteinOne N₁ N₂ +
          ENNReal.ofReal (ε / 2)) := by
        refine add_le_add hW1' (htri₂.trans (add_le_add hlim.le ?_))
        rw [← hcomm]
        exact hW2'
      _ = ProbabilityMeasure.wassersteinOne N₁ N₂ + ENNReal.ofReal ε := by
        rw [← add_assoc, add_comm (ENNReal.ofReal (ε / 2)), add_assoc,
          ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

/-- **The limit Nash comparison of Bamler I, Thm 5.9** (`Box216NashLimitComparisonStatement`),
over the null condition of box #3 and the two kernel-distance statements. -/
theorem box216NashLimitComparison_of_children (hnull : Box210NullEveryStatement)
    (hrow : Box216RowKernelWassersteinStatement) (hW : Box216KernelWassersteinLiminfStatement) :
    Box216NashLimitComparisonStatement := by
  intro n _ Y₀ τ₀ Tinf L t r hrt τ hs hsr
  have hrt' : (r : ℝ) < t := hrt
  have hτ : 0 < τ := by linarith
  set s : ℝ := (t : ℝ) - τ with hsdef
  have hs' : s ∈ limitTimes Tinf := by rw [← L.times_eq]; exact hs
  obtain ⟨R, -, hsR, hRT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs'.2
  have hsR' : -s < R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hs'.1])).1 hsR
  set m : ℝ := (s + r) / 2 with hmdef
  have hmr : m < r := by linarith
  have hsm : s < m := by linarith
  set Rmin : ℝ := -((n : ℝ) / (2 * (s + R))) with hRmin
  set c : ℝ := Real.sqrt ((n : ℝ) / (2 * (m - s)) - Rmin) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨c, hc0, fun x₁ x₂ => ?_⟩
  -- row approximants at the common time `t`
  have hS := box210Setting L
  obtain ⟨X₁, hX₁, hc₁, ht₁⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated
    (show (pairFamily L.toSmoothSeq Tinf L.limit none).flow.SpaceTime from ⟨t, x₁⟩)
  obtain ⟨X₂, hX₂, hc₂, ht₂⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated
    (show (pairFamily L.toSmoothSeq Tinf L.limit none).flow.SpaceTime from ⟨t, x₂⟩)
  -- entropies converge (box #3)
  have hb₁ : ((X₁ none).time : ℝ) - τ ∈ L.limit.times := by rw [hX₁]; exact hs
  have hb₂ : ((X₂ none).time : ℝ) - τ ∈ L.limit.times := by rw [hX₂]; exact hs
  obtain ⟨-, hN₁⟩ := box211_rowNash_tendsto box210IntrinsicConvergence hnull L X₁ hc₁ hτ hb₁
  obtain ⟨-, hN₂⟩ := box211_rowNash_tendsto box210IntrinsicConvergence hnull L X₂ hc₂ hτ hb₂
  rw [hX₁] at hN₁
  rw [hX₂] at hN₂
  have hN := hN₁.sub hN₂
  -- the limit kernel distance at `r` is finite
  have hfin : ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
      (L.flow.kernelProbability r t hrt.le x₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top x₁ x₂)
      (wassersteinOne_kernel_le_edist L.flow r t hrt.le x₁ x₂)
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  -- choose `r' ∈ (m, r)` with a small log loss, avoiding the exceptional sets
  have hlog : Tendsto (fun r' : ℝ => (n : ℝ) / 2 * Real.log (τ / (r' - s))) (𝓝[<] (r : ℝ))
      (𝓝 ((n : ℝ) / 2 * Real.log (τ / ((r : ℝ) - s)))) := by
    have hcont : ContinuousAt (fun r' : ℝ => (n : ℝ) / 2 * Real.log (τ / (r' - s))) r := by
      have h1 : (r : ℝ) - s ≠ 0 := by linarith
      have h2 : τ / ((r : ℝ) - s) ≠ 0 := div_ne_zero hτ.ne' h1
      fun_prop (disch := assumption)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r' in 𝓝[<] (r : ℝ), m < r' :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hmr) fun r' hr' => hr'.1
  have h2 := hlog.eventually (gt_mem_nhds (lt_add_of_pos_right
    ((n : ℝ) / 2 * Real.log (τ / ((r : ℝ) - s))) (half_pos hδ)))
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h1.and h2)
  have hpos : volume (Ioo l (r : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hl)).ne'
  have : (ae (volume.restrict (Ioo l (r : ℝ)))).NeBot :=
    ae_neBot.2 fun h => hpos (Measure.restrict_eq_zero.1 h)
  have hae := hW L t x₁ x₂ X₁ X₂ hX₁ hX₂ hc₁ hc₂
  obtain ⟨r', hr'I, hr'P⟩ :=
    ((ae_restrict_mem (measurableSet_Ioo (a := l) (b := (r : ℝ)))).and
      (ae_restrict_of_ae hae)).exists
  obtain ⟨hmr', hlog'⟩ := hlsub hr'I
  have hr'r : r' < r := hr'I.2
  have hr'mem : r' ∈ L.limit.times := L.ordConnected.out hs r.2 ⟨by linarith, hr'r.le⟩
  have hr't : r' < (t : ℝ) := hr'r.trans hrt'
  set ε : ℝ := δ / (2 * (c + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hP := hr'P hr'mem hr't ε hε
  have hrr : (⟨r', hr'mem⟩ : L.limit.times) ≤ r := hr'r.le
  have hmono := ENNReal.toReal_mono hfin (box216_wassersteinOne_kernel_mono L.flow hrr hrt.le x₁ x₂)
  -- the frequent row bound
  have hfreq : ∃ᶠ j in atTop,
      pointedNashEntropy (L.g j) (L.K j) (((X₁ (some j)).time : ℝ) - τ) (X₁ (some j)).time
          (X₁ (some j)).point.val -
        pointedNashEntropy (L.g j) (L.K j) (((X₂ (some j)).time : ℝ) - τ) (X₂ (some j)).time
          (X₂ (some j)).point.val ≤
      c * ((ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
        (L.flow.kernelProbability r t hrt.le x₂)).toReal + ε) +
        (n : ℝ) / 2 * Real.log (τ / (r' - s)) := by
    have hRj : ∀ᶠ j in atTop, ENNReal.ofReal R < L.toSmoothSeq.T j :=
      L.T_tendsto.eventually (lt_mem_nhds hRT)
    refine (hP.and_eventually ((ht₁.and ht₂).and hRj)).mono ?_
    rintro j ⟨⟨hri, hj₁, hj₂, hWj⟩, ⟨hjt₁, hjt₂⟩, hjR⟩
    have hjt₁' : ((X₁ (some j)).time : ℝ) = t := hjt₁
    have hjt₂' : ((X₂ (some j)).time : ℝ) = t := hjt₂
    have hsj : s ∈ limitTimes (L.toSmoothSeq.T j) :=
      ⟨by linarith [hs'.1], (ENNReal.ofReal_le_ofReal hsR'.le).trans_lt hjR⟩
    have hR : ∀ y, Rmin ≤ metricScalarAt (L.g j s) y := fun y =>
      box216_row_scalar_ge L j hjR ⟨by linarith, hs'.1⟩ y
    have hcmp := pointedNashEntropy_comparison_all_dimensions_on
      (L.toSmoothSeq.isRicciFlowOn j) (L.toSmoothSeq.isKernel j) (limitTimes_ordConnected _)
      hsj hri (X₁ (some j)).time.2 (X₂ (some j)).time.2 (by linarith) hj₁.le hj₂.le Rmin hR
      (X₁ (some j)).point.val (X₂ (some j)).point.val
    have hid := hrow L j ⟨r', hri⟩ (X₁ (some j)).time (X₂ (some j)).time hj₁ hj₂
      (X₁ (some j)).point (X₂ (some j)).point
    rw [finrank_euclideanSpace_fin] at hcmp
    have e₁ : ((X₁ (some j)).time : ℝ) - τ = s := by rw [hjt₁']
    have e₂ : ((X₂ (some j)).time : ℝ) - τ = s := by rw [hjt₂']
    have hlogeq : Real.log ((((X₂ (some j)).time : ℝ) - s) / (r' - s)) =
        Real.log (τ / (r' - s)) := by
      rw [hjt₂', hsdef, sub_sub_cancel]
    rw [hlogeq] at hcmp
    rw [e₁, e₂]
    have hcr : Real.sqrt ((n : ℝ) / (2 * (r' - s)) - Rmin) ≤ c := by
      refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ _)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith) (by linarith)
    have hWs := (congrArg ENNReal.toReal hid).symm.trans_le hWj
    have hWr' : (ProbabilityMeasure.wassersteinOne
        (L.flow.kernelProbability ⟨r', hr'mem⟩ t
          (show (⟨r', hr'mem⟩ : L.limit.times) ≤ t from hr't.le) x₁)
        (L.flow.kernelProbability ⟨r', hr'mem⟩ t
          (show (⟨r', hr'mem⟩ : L.limit.times) ≤ t from hr't.le) x₂)).toReal ≤
        (ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
          (L.flow.kernelProbability r t hrt.le x₂)).toReal := hmono
    have hWle := hWs.trans (add_le_add hWr' le_rfl)
    have hprod := mul_le_mul hcr hWle ENNReal.toReal_nonneg hc0
    exact hcmp.trans (add_le_add hprod le_rfl)
  have hle : L.nash t x₁ τ - L.nash t x₂ τ ≤
      c * ((ProbabilityMeasure.wassersteinOne (L.flow.kernelProbability r t hrt.le x₁)
        (L.flow.kernelProbability r t hrt.le x₂)).toReal + ε) +
        (n : ℝ) / 2 * Real.log (τ / (r' - s)) := by
    by_contra hcon
    obtain ⟨j, hj1, hj2⟩ :=
      (hfreq.and_eventually (hN.eventually (lt_mem_nhds (not_le.1 hcon)))).exists
    linarith
  have hcε : c * ε < δ / 2 := by
    rw [hεdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [hle, hcε, hlog']

example : True := trivial

/-- **The limit Nash comparison of Bamler I, Thm 5.9** (`Box216NashLimitComparisonStatement`),
over the null condition `Box210NullEveryStatement` of box #3 only. -/
theorem box216NashLimitComparison (hnull : Box210NullEveryStatement) :
    Box216NashLimitComparisonStatement :=
  box216NashLimitComparison_of_children hnull box216RowKernelWasserstein
    box216KernelWassersteinLiminf

/-- **`x ↦ 𝒩_x(τ)` is continuous on a slice of the limit** (`Box216NashSliceContinuityStatement`),
over the null condition `Box210NullEveryStatement` of box #3 only. -/
theorem box216NashSliceContinuity (hnull : Box210NullEveryStatement) :
    Box216NashSliceContinuityStatement :=
  box216NashSliceContinuity_of_comparison (box216NashLimitComparison hnull)

end RicciFlow.Bamler.Structure
