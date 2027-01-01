/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRoomPoleData
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmExists

/-! # Rows truncated at a pole time, and their curvature radius

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit`
(l.4471–4480, rows on `I_i = (-T_i, 0]`) and `Lem_tdrrm` (l.4741–4748), at a pole time `T`.

* `NoncollapsedRFLimit.truncInterval`, `truncSolution`: the `m`-th row on `(-T_m, 0) ∩ (-∞, T]`,
  with its order-connectedness, regular interior, Ricci flow, heat kernel and greatest time.
* `NoncollapsedRFLimit.truncRadius`: its curvature radius, written without the greatest-time
  proof; `curvatureRadius_truncSolution` identifies the two.
* `parabolicBoundRadius_min_eq_of_window`: two time sets that agree on `[t - ρ², t + ρ²]` give
  the same radius below `ρ`. Hence `truncRadius_min_eq`: if `t + ρ² ≤ T`, the truncated and the
  two-sided row radii agree below `ρ`.
* `NoncollapsedRFLimit.IsTruncSubseqRadius`: `Lem_tdrrm` (a) for the truncated rows along `ψ`.
* `NoncollapsedRFLimit.truncRadius_le_of_rad`: **the last field of the pole data.** If
  `t(z) + σ ≤ T`, `r² < σ` and `r̃(z) ≤ r`, then `R(z) ≤ r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

/-! ## Radii on two time sets that agree near `t` -/

/-- One half of `parabolicBoundRadius_min_eq_of_window`. -/
theorem min_parabolicBoundRadius_le_of_window {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} {x : X} {t ρ : ℝ}
    (hIJ : ∀ s, |s - t| ≤ ρ ^ 2 → s ∈ J → s ∈ I) :
    min (parabolicBoundRadius d F I x t) (ENNReal.ofReal ρ) ≤ parabolicBoundRadius d F J x t := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨q, hq0, hcq, hqm⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hqpos : 0 < q := ENNReal.ofReal_pos.1 ((zero_le : (0 : ℝ≥0∞) ≤ c).trans_lt hcq)
  have hqI : IsParabolicBoundRadius d F I x t q :=
    isParabolicBoundRadius_of_lt hqpos (hqm.trans_le (min_le_left _ _))
  have hqρ : q < ρ := (ENNReal.ofReal_lt_ofReal_iff'.1 (hqm.trans_le (min_le_right _ _))).1
  have hq2 : q ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hq0 hqρ.le 2
  have hqJ : IsParabolicBoundRadius d F J x t q :=
    ⟨hqpos, fun s hs hst y hy => hqI.2 s (hIJ s (hst.trans hq2) hs) hst y hy⟩
  exact hcq.trans_le hqJ.le_radius

/-- **Two time sets that agree on `[t - ρ², t + ρ²]` give the same radius below `ρ`.** -/
theorem parabolicBoundRadius_min_eq_of_window {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} {x : X} {t ρ : ℝ}
    (hIJ : ∀ s, |s - t| ≤ ρ ^ 2 → (s ∈ I ↔ s ∈ J)) :
    min (parabolicBoundRadius d F I x t) (ENNReal.ofReal ρ) =
      min (parabolicBoundRadius d F J x t) (ENNReal.ofReal ρ) :=
  le_antisymm
    (le_min (min_parabolicBoundRadius_le_of_window fun s hs h => (hIJ s hs).2 h)
      (min_le_right _ _))
    (le_min (min_parabolicBoundRadius_le_of_window fun s hs h => (hIJ s hs).1 h)
      (min_le_right _ _))

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-! ## The truncated rows -/

/-- **The `m`-th row time interval truncated at `T`**: `(-T_m, 0) ∩ (-∞, T]`, regular on
`(-T_m, 0) ∩ (-∞, T)`, with initial time `T`. -/
def truncInterval (m : ℕ) (T : ℝ) (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    RealTimeInterval where
  carrier := limitTimes (L.toSmoothSeq.T m) ∩ Iic T
  regular := limitTimes (L.toSmoothSeq.T m) ∩ Iio T
  initial := T
  initial_mem := ⟨hT, mem_Iic.2 le_rfl⟩
  regular_subset := inter_subset_inter_right _ Iio_subset_Iic_self
  regular_isOpen := (isOpen_limitTimes _).inter isOpen_Iio
  regular_mem_nhds := fun h => mem_of_superset
    (((isOpen_limitTimes _).inter isOpen_Iio).mem_nhds h)
    (inter_subset_inter_right _ Iio_subset_Iic_self)

/-- **The `m`-th row truncated at `T`**: the same metrics `g_{m,t}` on the truncated interval. -/
def truncSolution (m : ℕ) (T : ℝ) (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := L.toSmoothSeq.M m)
      (L.truncInterval m T hT) :=
  ⟨⟨L.g m⟩⟩

variable {L} in
theorem truncInterval_ordConnected {m : ℕ} {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    (L.truncInterval m T hT).carrier.OrdConnected :=
  (limitTimes_ordConnected _).inter ordConnected_Iic

variable {L} in
theorem interior_truncInterval_subset {m : ℕ} {T : ℝ}
    (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    interior (L.truncInterval m T hT).carrier ⊆ (L.truncInterval m T hT).regular := by
  intro s hs
  change s ∈ interior (limitTimes (L.toSmoothSeq.T m) ∩ Iic T) at hs
  rw [interior_inter, (isOpen_limitTimes _).interior_eq, interior_Iic] at hs
  exact hs

variable {L} in
theorem truncSolution_isRicciFlowOn {m : ℕ} {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (L.truncSolution m T hT).base.metric
      (L.truncInterval m T hT).carrier :=
  (L.toSmoothSeq.isRicciFlowOn m).mono inter_subset_left

variable {L} in
theorem truncSolution_isKernel {m : ℕ} {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    IsEvolvingHeatKernelOn (L.truncSolution m T hT).base.metric
      (L.truncInterval m T hT).carrier (L.K m) :=
  (L.toSmoothSeq.isKernel m).mono inter_subset_left

variable {L} in
theorem truncInterval_isGreatest {m : ℕ} {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) :
    IsGreatest (L.truncInterval m T hT).carrier T :=
  ⟨⟨hT, mem_Iic.2 le_rfl⟩, fun _ h => h.2⟩

/-- **The curvature radius of the `m`-th row truncated at `T`**, at `(x, t)`: Bamler's
two-sided radius with the time window intersected with `(-T_m, 0) ∩ (-∞, T]`. -/
def truncRadius (m : ℕ) (T : ℝ) (x : L.toSmoothSeq.M m) (t : ℝ) : ℝ≥0∞ :=
  parabolicBoundRadius (fun s => riemannianEDistOf ((L.rowSolution m).base.metric s))
    (fun s y => Real.sqrt (normSq0S ((L.rowSolution m).base.metric s) y 4
      ((L.rowSolution m).base.rm04 s y)))
    (limitTimes (L.toSmoothSeq.T m) ∩ Iic T) x t

theorem curvatureRadius_truncSolution (m : ℕ) (T : ℝ)
    (hT : T ∈ limitTimes (L.toSmoothSeq.T m)) (x : L.toSmoothSeq.M m) (t : ℝ) :
    curvatureRadius (L.truncSolution m T hT) x t = L.truncRadius m T x t :=
  rfl

/-- **Below `ρ`, the truncated and the two-sided row radii agree when `t + ρ² ≤ T`.** -/
theorem truncRadius_min_eq (m : ℕ) {T : ℝ} (x : L.toSmoothSeq.M m) {t ρ : ℝ}
    (ht : t + ρ ^ 2 ≤ T) :
    min (L.truncRadius m T x t) (ENNReal.ofReal ρ) =
      min (curvatureRadius (L.rowSolution m) x t) (ENNReal.ofReal ρ) := by
  refine parabolicBoundRadius_min_eq_of_window fun s hs => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have := le_abs_self (s - t)
  change s ≤ T
  linarith

theorem mem_truncInterval_carrier {m : ℕ} {T : ℝ} (hT : T ∈ limitTimes (L.toSmoothSeq.T m))
    {s : ℝ} : s ∈ (L.truncInterval m T hT).carrier ↔ s ∈ limitTimes (L.toSmoothSeq.T m) ∧ s ≤ T :=
  Iff.rfl

/-! ## `Lem_tdrrm` (a) for the truncated rows, and the comparison with `r̃` -/

/-- **`Lem_tdrrm` (a) for the rows truncated at `T`, along `ψ`** (l.4743–4744, with
`I_i = (-T_i, T]`): for every family converging within `𝔉 ∘ ψ` to a point before `T`, the
truncated row radii converge to `R₀` of the limit point. -/
def IsTruncSubseqRadius (ψ : ℕ → ℕ) (T : ℝ) (R₀ : L.flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime,
    ((X none).time : ℝ) < T →
    (L.C.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅ →
    Tendsto (fun k => L.truncRadius (ψ k) T (X (some k)).point.val (X (some k)).time) atTop
      (𝓝 (R₀ (X none)))

/-- **The last field of the pole data.** Let `r̃` be the radius along `κ` and `R₀` the truncated
radius along `κ ∘ φ`. If `t(z) + σ ≤ T`, `r² < σ` and `r̃(z) ≤ r`, then `R₀(z) ≤ r`. Take row
points converging to `z` and `r < ρ < √σ`. Eventually `t_k + ρ² ≤ T`, so the truncated and the
two-sided radii agree below `ρ` (`truncRadius_min_eq`); in the limit
`min (R₀ z) ρ = min (r̃ z) ρ ≤ r < ρ`. -/
theorem truncRadius_le_of_rad {κ : ℕ → ℕ} (hκ : StrictMono κ) {rad : L.flow.SpaceTime → ℝ≥0∞}
    (hrad : IsSubseqCurvatureRadius L κ rad) {φ : ℕ → ℕ} (hφ : StrictMono φ) {T : ℝ}
    {R₀ : L.flow.SpaceTime → ℝ≥0∞} (hR : L.IsTruncSubseqRadius (κ ∘ φ) T R₀)
    (z : L.flow.SpaceTime) {σ : ℝ} (hz : (z.time : ℝ) + σ ≤ T) (r : ℝ≥0)
    (hr : (r : ℝ) ^ 2 < σ) (hzr : rad z ≤ (r : ℝ≥0∞)) : R₀ z ≤ (r : ℝ≥0∞) := by
  have hS := L.toSetting (empty_subset L.J)
  obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
  have hψ : StrictMono (κ ∘ φ) := hκ.comp hφ
  have h1 := hrad (fun o => X (o.map κ)) (hconv.comp_strictMono hκ)
  have hσ0 : 0 < σ := lt_of_le_of_lt (sq_nonneg _) hr
  have hzT : ((X none).time : ℝ) < T := by linarith
  have h2 := hR (fun o => X (o.map (κ ∘ φ))) hzT (hconv.comp_strictMono hψ)
  have h1' := h1.comp hφ.tendsto_atTop
  have htime : Tendsto (fun k => ((X (some (κ (φ k)))).time : ℝ)) atTop
      (𝓝 ((X none).time : ℝ)) :=
    ((pointConvergesWithin_iff _ _ _ _).1 hconv).1.comp hψ.tendsto_atTop
  set ρ : ℝ := ((r : ℝ) + Real.sqrt σ) / 2 with hρ
  have hrs : (r : ℝ) < Real.sqrt σ := (Real.lt_sqrt r.coe_nonneg).2 hr
  have hrρ : (r : ℝ) < ρ := by rw [hρ]; linarith
  have hρs : ρ < Real.sqrt σ := by rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := r.coe_nonneg.trans hrρ.le
  have hρσ : ρ ^ 2 < σ := by
    have := Real.sq_sqrt hσ0.le
    nlinarith [Real.sqrt_nonneg σ]
  have hev : ∀ᶠ k in atTop, ((X (some (κ (φ k)))).time : ℝ) + ρ ^ 2 ≤ T := by
    have hlt : ((X none).time : ℝ) < T - ρ ^ 2 := by linarith
    filter_upwards [htime.eventually (gt_mem_nhds hlt)] with k hk
    linarith
  have hmin1 : Tendsto (fun k => min (L.truncRadius (κ (φ k)) T
      (X (some (κ (φ k)))).point.val (X (some (κ (φ k)))).time) (ENNReal.ofReal ρ)) atTop
      (𝓝 (min (R₀ (X none)) (ENNReal.ofReal ρ))) :=
    h2.min tendsto_const_nhds
  have hmin2 : Tendsto (fun k => min (L.rowRadius (κ (φ k)) (X (some (κ (φ k)))))
      (ENNReal.ofReal ρ)) atTop (𝓝 (min (rad (X none)) (ENNReal.ofReal ρ))) :=
    h1'.min tendsto_const_nhds
  have heq : min (R₀ (X none)) (ENNReal.ofReal ρ) = min (rad (X none)) (ENNReal.ofReal ρ) := by
    refine tendsto_nhds_unique (hmin1.congr' ?_) hmin2
    filter_upwards [hev] with k hk
    exact L.truncRadius_min_eq _ _ hk
  have hrρ' : (r : ℝ≥0∞) < ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (r.coe_nonneg.trans_lt hrρ)).2 hrρ
  by_contra hcon
  rw [not_le] at hcon
  have h3 : (r : ℝ≥0∞) < min (R₀ (X none)) (ENNReal.ofReal ρ) := lt_min hcon hrρ'
  rw [heq] at h3
  exact absurd ((min_le_left _ _).trans hzr) (not_le.2 h3)

end NoncollapsedRFLimit

end RicciFlow.Bamler.Structure
