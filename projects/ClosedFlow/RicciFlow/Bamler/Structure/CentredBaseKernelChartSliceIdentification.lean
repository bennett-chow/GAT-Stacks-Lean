/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartIdentificationCapture
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageSeqContinuityProof
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseWindow
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # The slice identification (β-i-a), over one approximation child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

`centredBaseKernelChartSliceIdentification_of_approx` proves the open child
`CentredBaseKernelChartSliceIdentificationStatement`
(`CentredBaseKernelChartIdentificationChildren.lean`) over one named open child,
`CentredBaseKernelChartSliceApproxStatement`.

## Route

* **Equicontinuity, proved** (`SliceConvergence.exists_open_edist_chart_lt`): `Lc.metric_converges`
  (its `C⁰` part, in the chart at `x`) bounds the pulled back row metrics on a coordinate ball, so
  the chart images of coordinate segments are short (`riemannianEDistOf_le_of_pullback_segment`):
  for every `r > 0` there is a neighbourhood `U` of `x` with `d_{T + s}(chartᵢ a, chartᵢ x) < r`
  for `a ∈ U`, eventually in `i`.
* **Nets and diagonal, proved** (`exists_strictMono_diagonal`): for each `m` a finite `F_m ⊆ K`
  such that every `x ∈ K` is, eventually, `1/(m+1)`-close in the rows to the chart image of some
  `d ∈ F_m`. The pointwise capture `centredBaseKernelChartSeqCapture` and a diagonal subsequence
  `κ₁` make the chart images of every `d ∈ ⋃ F_m` converge within `C` along every further
  subsequence of `κ₁` (finite modification: `centredLimitPointsConverge_of_tail`).
* **Approximation (the child)**: a point `x ∈ K` whose chart images are approximated, uniformly in
  the late rows, by chart images of net points that converge along every subsequence of `κ₁`,
  itself converges along every subsequence of `κ₁`.
* **Perturbation, proved** (`PointConvergesWithin.of_tendsto_edist`): `x'ₙ → x` makes
  `d(chart x'ₙ, chart x) → 0`, so `chart x'ₙ` has the limit of `chart x`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*` consumer, all-`φ` or all-`Δ`
input, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Manifold
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

/-! ## A diagonal subsequence -/

/-- **A diagonal subsequence.** If every property `P k` can be achieved along a further
subsequence of any subsequence, is stable under further subsequences, and passes from a tail
`n ↦ σ (n + M)` to `σ` (for `σ ≥ N₀`), then one subsequence `κ₁ ≥ N₀` has all of them. -/
theorem exists_strictMono_diagonal (P : ℕ → (ℕ → ℕ) → Prop) (N₀ : ℕ)
    (hcap : ∀ k σ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (σ ∘ τ))
    (hsub : ∀ k σ τ, StrictMono τ → P k σ → P k (σ ∘ τ))
    (htail : ∀ k σ (M : ℕ), StrictMono σ → (∀ n, N₀ ≤ σ n) → P k (fun n => σ (n + M)) →
      P k σ) :
    ∃ κ₁ : ℕ → ℕ, StrictMono κ₁ ∧ (∀ n, N₀ ≤ κ₁ n) ∧ ∀ k, P k κ₁ := by
  choose τ hτ hPτ using hcap
  let S : ℕ → {σ : ℕ → ℕ // StrictMono σ} := fun k =>
    Nat.rec (motive := fun _ => {σ : ℕ → ℕ // StrictMono σ})
      ⟨fun n => n + N₀, fun a b hab => Nat.add_lt_add_right hab N₀⟩
      (fun k S => ⟨S.1 ∘ τ k S.1 S.2, S.2.comp (hτ k S.1 S.2)⟩) k
  have hS : ∀ k, (S (k + 1)).1 = (S k).1 ∘ τ k (S k).1 (S k).2 := fun k => rfl
  have hPS : ∀ k, P k (S (k + 1)).1 := fun k => hPτ k (S k).1 (S k).2
  have hrange : ∀ k j, k ≤ j → ∀ m, ∃ m', (S j).1 m = (S k).1 m' := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun m => ⟨m, rfl⟩
    | succ j _ ih => exact fun m => ih (τ j (S j).1 (S j).2 m)
  let κ₁ : ℕ → ℕ := fun n => (S n).1 n
  have hmono : StrictMono κ₁ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (S n).1 n < (S (n + 1)).1 (n + 1)
    rw [hS]
    exact (S n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((hτ n _ _).id_le (n + 1)))
  have hN : ∀ n, N₀ ≤ κ₁ n := by
    intro n
    obtain ⟨m', hm'⟩ := hrange 0 n (Nat.zero_le n) n
    change N₀ ≤ (S n).1 n
    rw [hm']
    change N₀ ≤ m' + N₀
    omega
  refine ⟨κ₁, hmono, hN, fun k => ?_⟩
  have hex : ∀ n, ∃ m', κ₁ (n + (k + 1)) = (S (k + 1)).1 m' := fun n =>
    hrange (k + 1) (n + (k + 1)) (Nat.le_add_left _ _) _
  choose μ hμ using hex
  have hμmono : StrictMono μ := by
    intro a b hab
    have h1 : κ₁ (a + (k + 1)) < κ₁ (b + (k + 1)) :=
      hmono (show a + (k + 1) < b + (k + 1) by omega)
    rw [hμ a, hμ b] at h1
    exact (S (k + 1)).2.lt_iff_lt.1 h1
  have h1 : P k ((S (k + 1)).1 ∘ μ) := hsub k _ μ hμmono (hPS k)
  have h2 : (S (k + 1)).1 ∘ μ = fun n => κ₁ (n + (k + 1)) := funext fun n => (hμ n).symm
  rw [h2] at h1
  exact htail k κ₁ (k + 1) hmono hN h1

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Equicontinuity of the slice charts -/

/-- **The slice charts are equicontinuous at every point** (from the `C⁰` part of
`metric_converges` in the chart at `x`): for every `r > 0` there is an open neighbourhood `U` of
`x` such that, eventually, `d_{T + t}(chartᵢ a, chartᵢ x) < r` for all `a ∈ U`. -/
theorem SliceConvergence.exists_open_edist_chart_lt {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g) (x : N) {r : ℝ}
    (hr : 0 < r) :
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∀ᶠ i in atTop, ∀ a ∈ U,
      riemannianEDistOf ((X (φ i)).S.base.metric ((X (φ i)).T + t)) (L.chart i a)
        (L.chart i x) < ENNReal.ofReal r := by
  set e := chartAt (EuclideanSpace ℝ (Fin d)) x with he
  obtain ⟨r₀, hr₀, hr₀e⟩ := Metric.isOpen_iff.1 e.open_target (e x) (mem_chart_target _ x)
  set Ke := closedBall (e x) (r₀ / 2) with hKe
  have hKet : Ke ⊆ e.target := (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀e
  have hKec : IsCompact Ke := isCompact_closedBall _ _
  have hcont : ContinuousOn (pullbackMetricCoefficients g e.symm) Ke :=
    (g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      e.open_target contMDiffOn_chart_symm).continuousOn.mono hKet
  obtain ⟨Λ, hΛ, hev⟩ := exists_eventually_bilin_le_of_mapCP hKec
    (fun i => pullbackMetricCoefficients ((X (φ i)).S.base.metric ((X (φ i)).T + t))
      (L.chart i ∘ e.symm))
    _ hcont (L.metric_converges e (chart_mem_atlas _ x) Ke hKet hKec 0)
  have hKeimg : IsCompact (e.symm '' Ke) :=
    hKec.image_of_continuousOn (e.continuousOn_symm.mono hKet)
  set Λ' : ℝ := Real.sqrt Λ + 1 with hΛ'
  have hΛ'0 : 0 < Λ' := by positivity
  set δ : ℝ := min (r₀ / 2) (r / (2 * Λ')) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) δ, e.isOpen_inter_preimage isOpen_ball,
    ⟨mem_chart_source _ x, mem_ball_self hδ0⟩, ?_⟩
  filter_upwards [hev, L.exhausts _ hKeimg] with i hiΛ hiK a ha
  set U := e.target ∩ e.symm ⁻¹' L.domain i
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm (L.domain_open i)
  have hKU : Ke ⊆ U := fun q' hq' => ⟨hKet hq', hiK ⟨q', hq', rfl⟩⟩
  have hsm : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i ∘ e.symm) U :=
    (L.chart_smooth i).comp (contMDiffOn_chart_symm.mono inter_subset_left) fun u hu => hu.2
  have hxK : e x ∈ Ke := mem_closedBall_self (by positivity)
  have haK : e a ∈ Ke := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) ha.2)
  have hseg : segment ℝ (e a) (e x) ⊆ Ke :=
    (convex_closedBall (e x) (r₀ / 2)).segment_subset haK hxK
  have h := riemannianEDistOf_le_of_pullback_segment _ hUo
    (hsm.of_le (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) (hseg.trans hKU) hΛ.le
    fun z hz => hiΛ z (hseg hz) (e x - e a)
  simp only [Function.comp_apply] at h
  rw [e.left_inv ha.1, e.left_inv (mem_chart_source _ x)] at h
  refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 ?_)
  have h1 : ‖e x - e a‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact ha.2
  have h2 : δ ≤ r / (2 * Λ') := min_le_right _ _
  calc Real.sqrt Λ * ‖e x - e a‖ ≤ Λ' * ‖e x - e a‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ Λ' * (r / (2 * Λ')) :=
        mul_le_mul_of_nonneg_left (h1.le.trans h2) hΛ'0.le
    _ = r / 2 := by field_simp
    _ < r := half_lt_self hr

/-- **Sequential equicontinuity of the slice charts**: if `xₙ → x` and `jₙ → ∞`, then
`d_{T + t}(chart_{jₙ} xₙ, chart_{jₙ} x) → 0`. -/
theorem SliceConvergence.eventually_edist_chart_lt_of_tendsto {Y : ℝ}
    {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g) {x : N}
    {xs : ℕ → N} (hxs : Tendsto xs atTop (𝓝 x)) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, riemannianEDistOf ((X (φ (j n))).S.base.metric ((X (φ (j n))).T + t))
      (L.chart (j n) (xs n)) (L.chart (j n) x) < ENNReal.ofReal r := by
  obtain ⟨U, hU, hxU, hev⟩ := L.exists_open_edist_chart_lt x hr
  filter_upwards [hxs.eventually (hU.mem_nhds hxU), hj.eventually hev] with n hn hn'
  exact hn' _ hn

/-! ## Convergence within `C` of row points: congruence and finite modification -/

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem csi_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem csi_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← csi_shiftMetric_eq]
  rfl

/-- Convergence within `C` of chart points depends on the index map only through its values. -/
theorem centredLimitPointsConverge_index_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {N : Type*} (chart : ∀ i, N → (Z (φ i)).M) (f : ℕ → N) {s : ℕ → ℝ}
    {q : R.flow.SpaceTime} {σ₁ σ₂ : ℕ → ℕ} (h : σ₁ = σ₂)
    (hc : CentredLimitPointsConverge C σ₁ s (fun n => chart (σ₁ n) (f n)) q) :
    CentredLimitPointsConverge C σ₂ s (fun n => chart (σ₂ n) (f n)) q := by
  subst h
  exact hc

/-- Convergence within `C` of row points passes to further subsequences. -/
theorem centredLimitPointsConverge_comp_sliceId [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (σ n))).M} {q : R.flow.SpaceTime}
    (h : CentredLimitPointsConverge C σ s x q) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    CentredLimitPointsConverge C (σ ∘ κ) (s ∘ κ) (fun k => x (κ k)) q := by
  obtain ⟨xs, hxs, hc⟩ := h
  exact ⟨fun k => xs (κ k), fun k => hxs (κ k), pointConvergesWithin_reindex_comp hκ hc⟩

/-- **Finite modification.** At a fixed slab time `s₀ < 0` lying in all the used slabs,
convergence within `C` passes from the tail `n ↦ n + M` to the whole sequence. -/
theorem centredLimitPointsConverge_of_tail [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s₀ : ℝ} (hs0 : s₀ < 0) (hslab : ∀ n, s₀ ∈ Icc (Z (φ (σ n))).shiftStart 0)
    {x : ∀ n, (Z (φ (σ n))).M} {q : R.flow.SpaceTime} (M : ℕ)
    (h : CentredLimitPointsConverge C (fun n => σ (n + M)) (fun _ => s₀) (fun n => x (n + M))
      q) :
    CentredLimitPointsConverge C σ (fun _ => s₀) x q := by
  obtain ⟨xs, hxs, hc⟩ := h
  let ys : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime := fun n =>
    (Z (φ (σ n))).slabPointAt ⟨s₀, hslab n⟩ hs0 (x n)
  have hys : (fun n => ys (n + M)) = xs := by
    funext n
    obtain ⟨h1, h2⟩ := hxs n
    revert h1 h2
    generalize xs n = w
    rcases w with ⟨⟨t, ht⟩, ⟨pv, hpv⟩⟩
    intro h1 h2
    change t = s₀ at h1
    change pv = x (n + M) at h2
    subst h1
    subst h2
    rfl
  refine ⟨ys, fun n => ⟨rfl, rfl⟩, ?_⟩
  refine pointConvergesWithin_of_tail M ?_
  have h1 := (pointConvergesWithin_reindex_map_map_iff (P := fun o => limitRowFamily Z φ R o)
    (C := C) (σ := σ) (κ := (· + M)) q (fun n => ys (n + M))).2 (by rw [hys]; exact hc)
  exact (pointConvergesWithin_congr
    (extend_comp (P := fun o => limitRowFamily Z φ R (o.map σ)) (· + M) q ys) ∅).2 h1

/-! ## The approximation child -/

/-- **Child (approximation by convergent net points).** Binders of
`CentredBaseKernelChartSliceIdentificationStatement`, a subsequence `κ₁`, a point `x ∈ K` and
points `ds m ∈ K` such that (i) for every `r > 0` some `ds m` has, eventually in the row index,
chart image `r`-close to that of `x` in `g(T + s)`, and (ii) every `ds m` has chart images
converging within `C`, at time `s`, to a regular chart point along every further subsequence of
`κ₁`. Then the chart images of `x` converge within `C`, at time `s`, to one regular chart point
along every further subsequence of `κ₁`.

*Why true (route).* Bamler II Theorem 9.31(c). Let `q_m = c_m(y_m, s)` be the limits of (ii). By
the pointwise capture (`centredBaseKernelChartSeqCapture`, constant sequence `x`) every
subsequence of `κ₁` has a further subsequence along which `chart x` converges within `C` to a
regular point `q'` at time `s`. Convergence within `C` to points of `ℛ_s ⊆ ℛ*` is
`ψ_k`-convergence (`limitRowConvergeImageClose`, `D.point_tendsto` for glued maps `D` along the
whole sequence, `limitRowSpacetimeWholeSequence'`), and the glued slice maps are almost
isometric on compact subsets of `ℛ*_s` (`D.slice_metric`, `limitRowSpacetimeMapsSliceCapture`),
so two row sequences with limits `q'`, `q_m` and eventual row distance `< r` have
`d_s(q', q_m) ≤ r` once `r` is below the local injectivity scale. With (i), `q_m → q'` in `R_s`,
so `q'` does not depend on the subsequence; call it `q`. A property of a sequence that holds
along a further subsequence of every subsequence holds for the sequence
(`eventually_of_forall_subseq`, applied to the kernel `W₁` distances and exceptional sets of
`PointConvergesWithin`), so `chart x → q` along every subsequence of `κ₁`. Size: 300–450.

*Refute verdict.* Not vacuous: static flat rows, `Lc.chart` the identity coordinates. Not false
on junk: (ii) for `ds 0` makes every used row slab contain `s` (convergence within `C` needs row
points at time `s` for every index), so the conclusion's row points exist; `x ∈ K`, so the
floors of `Lc.radius_lower` and `Lc.density_lower` apply to `x` and the capture is available.
(i) only reads late rows. `c₁`, `y₁` may depend on `x` but not on the subsequence. -/
def CentredBaseKernelChartSliceApproxStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∀ x ∈ K, ∀ ds : ℕ → c.Carrier, (∀ m, ds m ∈ K) →
    (∀ r : ℝ, 0 < r → ∃ m, ∀ᶠ i in atTop,
      riemannianEDistOf
        ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + s))
        (Lc.chart i x) (Lc.chart i (ds m)) < ENNReal.ofReal r) →
    (∀ m, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) (ds m)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))) →
    ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) x) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))

/-! ## Closing -/

/-- **(β-i-a) over the approximation child.** `CentredBaseKernelChartSliceIdentificationStatement`
from `CentredBaseKernelChartSliceApproxStatement`, with the proved pointwise capture
`centredBaseKernelChartSeqCapture`. Conditional on the approximation child. -/
theorem centredBaseKernelChartSliceIdentification_of_approx
    (hA : CentredBaseKernelChartSliceApproxStatement.{u} E) :
    CentredBaseKernelChartSliceIdentificationStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K hK
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hs0 : s < 0 := by linarith
  -- the used slabs contain `s`
  obtain ⟨N₀, hN₀⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim s
  have hslab : ∀ i, N₀ ≤ i → s ∈ Icc (h.limitRow Y hent (φ (κ i))).shiftStart 0 := by
    intro i hi
    have h1 := (hN₀ N₀ le_rfl).1 (κ i - N₀)
    rw [Nat.sub_add_cancel (hi.trans (hκ.id_le i))] at h1
    exact ⟨h1.le, hs0.le⟩
  -- finite nets of `K` for the row distances
  have hnet : ∀ m : ℕ, ∃ F : Finset c.Carrier, (∀ d ∈ F, d ∈ K) ∧ ∀ x ∈ K, ∃ d ∈ F,
      ∀ᶠ i in atTop, riemannianEDistOf
        ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + s))
        (Lc.chart i x) (Lc.chart i d) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    choose U hUo hdU hev using fun d : c.Carrier =>
      Lc.exists_open_edist_chart_lt d (r := 1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨F, hFK, hcov⟩ := hK.elim_nhds_subcover U fun d _ => (hUo d).mem_nhds (hdU d)
    refine ⟨F, hFK, fun x hx => ?_⟩
    obtain ⟨d, hdF, hxd⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨d, hdF, (hev d).mono fun i hi => hi x hxd⟩
  choose F hFK hFcov using hnet
  rcases K.eq_empty_or_nonempty with hKe | ⟨x₀, hx₀⟩
  · refine ⟨id, strictMono_id, fun x hx => ?_⟩
    rw [hKe] at hx
    exact absurd hx (notMem_empty x)
  -- an enumeration of the net points
  have hDne : (⋃ m, (F m : Set c.Carrier)).Nonempty := by
    obtain ⟨d, hdF, -⟩ := hFcov 0 x₀ hx₀
    exact ⟨d, mem_iUnion.2 ⟨0, hdF⟩⟩
  obtain ⟨dk, hdk⟩ := (countable_iUnion fun m => (F m).countable_toSet).exists_eq_range hDne
  have hdkK : ∀ k, dk k ∈ K := fun k => by
    have h1 : dk k ∈ ⋃ m, (F m : Set c.Carrier) := by rw [hdk]; exact mem_range_self k
    obtain ⟨m, hm⟩ := mem_iUnion.1 h1
    exact hFK m _ hm
  -- the diagonal subsequence
  let P : ℕ → (ℕ → ℕ) → Prop := fun k σ =>
    ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (σ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (σ (ψ n))) (dk k)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))
  have hcap : ∀ k σ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (σ ∘ τ) := by
    intro k σ hσ
    obtain ⟨κ₂, hκ₂, c₁, hs₁, y₁, hc⟩ := centredBaseKernelChartSeqCapture hdim A X e y w T₀ L z
      p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K hK σ hσ (fun _ => dk k) fun _ => hdkK k
    exact ⟨κ₂, hκ₂, c₁, hs₁, y₁, fun ψ hψ => centredLimitPointsConverge_comp_sliceId hc hψ⟩
  have hsub : ∀ k σ τ, StrictMono τ → P k σ → P k (σ ∘ τ) := by
    rintro k σ τ hτ ⟨c₁, hs₁, y₁, hc⟩
    exact ⟨c₁, hs₁, y₁, fun ψ hψ => hc (τ ∘ ψ) (hτ.comp hψ)⟩
  have htail : ∀ k σ (M : ℕ), StrictMono σ → (∀ n, N₀ ≤ σ n) →
      P k (fun n => σ (n + M)) → P k σ := by
    rintro k σ M hσ hσN ⟨c₁, hs₁, y₁, hc⟩
    refine ⟨c₁, hs₁, y₁, fun ψ hψ => ?_⟩
    have hψM : ∀ n, M ≤ ψ (n + M) := fun n => (Nat.le_add_left M n).trans (hψ.id_le _)
    let ψ' : ℕ → ℕ := fun n => ψ (n + M) - M
    have hψ' : StrictMono ψ' := by
      intro a b hab
      have h1 := hψ (Nat.add_lt_add_right hab M)
      have h2 := hψM a
      have h3 := hψM b
      change ψ (a + M) - M < ψ (b + M) - M
      omega
    have heq : κ ∘ ((fun n => σ (n + M)) ∘ ψ') = fun n => κ (σ (ψ (n + M))) := by
      funext n
      change κ (σ (ψ (n + M) - M + M)) = κ (σ (ψ (n + M)))
      rw [Nat.sub_add_cancel (hψM n)]
    have h2 := centredLimitPointsConverge_index_congr Lc.chart (fun _ => dk k) heq (hc ψ' hψ')
    exact centredLimitPointsConverge_of_tail hs0 (fun n => hslab _ (hσN _)) M h2
  obtain ⟨κ₁, hκ₁, -, hP⟩ := exists_strictMono_diagonal P N₀ hcap hsub htail
  refine ⟨κ₁, hκ₁, fun x hx => ?_⟩
  -- the limit of the chart images of `x`, from the approximation child
  choose ds hdsF hdsc using fun m => hFcov m x hx
  have hclose : ∀ r : ℝ, 0 < r → ∃ m, ∀ᶠ i in atTop,
      riemannianEDistOf
        ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + s))
        (Lc.chart i x) (Lc.chart i (ds m)) < ENNReal.ofReal r := by
    intro r hr
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    exact ⟨m, (hdsc m).mono fun i hi => hi.trans_le (ENNReal.ofReal_le_ofReal hm.le)⟩
  have hconv : ∀ m, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) (ds m)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) := by
    intro m
    have h1 : ds m ∈ range dk := by rw [← hdk]; exact mem_iUnion.2 ⟨m, hdsF m⟩
    obtain ⟨k, hk⟩ := h1
    rw [← hk]
    exact hP k
  obtain ⟨c₁, hs₁, y₁, hcx⟩ := hA hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs
    hs' Lc K hK κ₁ hκ₁ x hx ds (fun m => hFK m _ (hdsF m)) hclose hconv
  refine ⟨c₁, hs₁, y₁, fun ψ hψ xs hxsK hxs => ?_⟩
  -- perturbation from `x` to `xs n`
  obtain ⟨ys, hys, hc⟩ := hcx ψ hψ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n => (hys n).1.trans_lt hs0
  let zs : ∀ n, (h.limitRow Y hent (φ (κ (κ₁ (ψ n))))).slabPair.flow.SpaceTime := fun n =>
    (h.limitRow Y hent (φ (κ (κ₁ (ψ n))))).slabPointAt (ys n).time (hyneg n)
      (Lc.chart (κ (κ₁ (ψ n))) (xs n))
  unfold CentredLimitPointsConverge
  refine ⟨zs, fun n => ⟨(hys n).1, rfl⟩, ?_⟩
  set q := c₁.toSpaceTime (y₁, ⟨s, hs₁⟩) with hq
  let Xo : ∀ o : Option ℕ,
      (limitRowFamily (h.limitRow Y hent) φ R (o.map (κ ∘ (κ₁ ∘ ψ)))).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map (κ ∘ (κ₁ ∘ ψ)))) q ys
  let yo : ∀ o : Option ℕ,
      (limitRowFamily (h.limitRow Y hent) φ R (o.map (κ ∘ (κ₁ ∘ ψ)))).flow.Slice (Xo o).time :=
    fun o => match o with
    | none => q.point
    | some n => (zs n).point
  have hj : Tendsto (fun n => κ (κ₁ (ψ n))) atTop atTop :=
    (hκ.comp (hκ₁.comp hψ)).tendsto_atTop
  have hd : Tendsto (fun n => edist (yo (some n)) (Xo (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [Lc.eventually_edist_chart_lt_of_tendsto hxs hj
      (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := csi_slab_edist_eq (h.limitRow Y hent (φ (κ (κ₁ (ψ n))))) (ys n).time s
      (hys n).1 (zs n).point (ys n).point
    refine (le_of_eq he).trans ?_
    rw [(hys n).2]
    exact (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have h1 := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(Xo o).time, yo o⟩ :
      (limitRowFamily (h.limitRow Y hent) φ R (o.map (κ ∘ (κ₁ ∘ ψ)))).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily (h.limitRow Y hent) φ R (o.map (κ ∘ (κ₁ ∘ ψ)))) q zs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h1

end RicciFlow.Bamler.Structure
