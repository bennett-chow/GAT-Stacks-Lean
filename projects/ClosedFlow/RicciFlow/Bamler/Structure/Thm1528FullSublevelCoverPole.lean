/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverProof
import RicciFlow.Bamler.Structure.ContinuousEventualOriginalRadiusSublevelCover
import RicciFlow.Bamler.Structure.ModelChangeTransport
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer
import RicciFlow.Bamler.MetricFlow.CorrespondenceAEIsometry
import RicciFlow.Bamler.MetricFlow.PointConvergenceTail

/-! # Proposition 15.26 for rows ending at their pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4945) for Theorem 15.28(a)
(`Thm_SS_dimension_bound_limit`), in the setting of Subsection `subsec_setup_limit`
(l.4471–4480, `I_i = (-T_i, 0]`).

`Thm1528FullSublevelCoverPoleStatement` is `Thm1528FullSublevelCoverStatement` with two added
premises: every row ends at its pole time (`IsGreatest (Z i).D.carrier (Z i).T`, as
`I_i = (-T_i, 0]` in the source) and `Δ ≤ n + 2` (so that `k = n + 2 - Δ ∈ ℕ`). The constants
`r̄, C` are chosen from `(Y, A, T, ε)` before the rows, exactly as in the frozen statement.
`thm1528FullSublevelCoverPole` proves it by transporting the original-sequence lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`.

## The transport

* **Sources.** Row `i` is read on its translated slab `[shiftStart, 0]` in the model
  `ℝ^{dim E}` (`LimitRow.poleSolution`, `LimitRow.poleFlow`). Its greatest time is the pole `0`,
  so the lemma's `hT` holds; entropy, Ricci flow and kernel are the row's.
* **Correspondence.** The slab source is almost-everywhere flow isometric to the row's slab
  pair on `(shiftStart, 0)` (`LimitRow.poleAEFlowIsometry`, compatible with the pole kernels);
  the limit is kept with the identity. `thm1528Pole_exists_transport` carries `C` to the
  sources: `𝔽`-distances only decrease (`fDistanceWithin_restrictTime_transportAEFlowIsometry_le`),
  and point convergence in the transported correspondence gives point convergence in `C` of
  the image points (`thm1528Pole_pointConvergesWithin_of_transport`, proved here from the
  definitions; the null times only shrink the common times).
* **Radius.** On the slab, the two-sided curvature radius is at least that of the row
  (`LimitRow.pole_curvatureRadius_ge`). Since the row ends at its pole, the two radii agree after
  truncation at any `ρ` with `ρ² ≤ t - shiftStart` (`LimitRow.pole_min_curvatureRadius_le`), and
  `shiftStart → -∞`; hence the slab radii have the limits of the row radii
  (`thm1528Pole_tendsto_of_min_le`). A source sequence converging to `z` is, on a far tail,
  a window sequence of `C`, so `Thm1528IsFullRadius` gives that limit.
* **Pole.** The limit's singleton pole slice makes `R.conjugate` the pole kernel, with full
  support (`thm1528_conjugate_eq_poleKernel`, `thm1528_poleKernel_support`).

## Faithfulness

The pole premise is the source's `I_i = (-T_i, 0]`; without it, the row radius can be smaller
than any slab radius near the pole (`Thm1528FullSublevelCoverProof.lean`). The guard
`Δ ≤ n + 2` is the range in which Assumption 15.6 can hold (`3 ≤ Δ ≤ n + 2` in the source); it
is used only for `k = n + 2 - Δ`. Nothing else is changed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## Truncated radii -/

/-- **Truncated agreement of bound radii.** If every time of `I` within `ρ²` of `t` lies in
`J`, then the radius on `J`, truncated at `ρ`, is at most the radius on `I`. -/
theorem thm1528Pole_min_parabolicBoundRadius_le {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} {x : X} {t ρ : ℝ}
    (hwin : ∀ s ∈ I, |s - t| ≤ ρ ^ 2 → s ∈ J) :
    min (parabolicBoundRadius d F J x t) (ENNReal.ofReal ρ) ≤
      parabolicBoundRadius d F I x t := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have hc'J : c' < parabolicBoundRadius d F J x t := hc'.trans_le (min_le_left _ _)
  have hc'ρ : c' < ENNReal.ofReal ρ := hc'.trans_le (min_le_right _ _)
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'ρ
  have hc0 : (0 : ℝ≥0∞) ≤ c := by positivity
  have hc'0 : 0 < c' := hc0.trans_lt hcc'
  have hρ : 0 < ρ := ENNReal.ofReal_pos.mp (hc'0.trans hc'ρ)
  have hr : 0 < c'.toReal := ENNReal.toReal_pos hc'0.ne' hc'top
  have hrc : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hc'top
  have hJr : IsParabolicBoundRadius d F J x t c'.toReal :=
    isParabolicBoundRadius_of_lt hr (by rw [hrc]; exact hc'J)
  have hrρ : c'.toReal ≤ ρ := ENNReal.toReal_le_of_le_ofReal hρ.le hc'ρ.le
  have hIr : IsParabolicBoundRadius d F I x t c'.toReal :=
    ⟨hr, fun s hs hst y hy =>
      hJr.2 s (hwin s hs (hst.trans (pow_le_pow_left₀ hr.le hrρ 2))) hst y hy⟩
  have h := hIr.le_radius
  rw [hrc] at h
  exact hcc'.trans_le h

/-- **Limits of truncated-equal radii.** If `f ≤ g`, `f → L`, and for every `ρ` eventually
`min (g k) ρ ≤ f k`, then `g → L`. -/
theorem thm1528Pole_tendsto_of_min_le {f g : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 L)) (hfg : ∀ k, f k ≤ g k)
    (hmin : ∀ ρ : ℝ, ∀ᶠ k in atTop, min (g k) (ENNReal.ofReal ρ) ≤ f k) :
    Tendsto g atTop (𝓝 L) := by
  rw [tendsto_order] at hf ⊢
  refine ⟨fun b hb => (hf.1 b hb).mono fun k hk => hk.trans_le (hfg k), fun b hb => ?_⟩
  have hLtop : L ≠ ⊤ := ne_top_of_lt hb
  have hL0 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
  have hLρ : L < ENNReal.ofReal (L.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hLtop, ENNReal.toReal_ofReal hL0]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨c, hLc, hcb⟩ := exists_between (lt_min hb hLρ)
  filter_upwards [hf.2 c hLc, hmin (L.toReal + 1)] with k hk hm
  have h1 : min (g k) (ENNReal.ofReal (L.toReal + 1)) < c := hm.trans_lt hk
  have h2 : g k < ENNReal.ofReal (L.toReal + 1) :=
    (min_lt_iff.mp (h1.trans (hcb.trans_le (min_le_right _ _)))).resolve_right (lt_irrefl _)
  rw [min_eq_left h2.le] at h1
  exact h1.trans (hcb.trans_le (min_le_left _ _))

/-! ## Point convergence under almost-everywhere transport -/

/-- The image of a point at a common time under an almost-everywhere flow isometry. -/
def thm1528PoleAEImage {I₁ I₂ : Set ℝ} {G : MetricFlow.{u} I₁} {F : MetricFlow.{u} I₂}
    (e : AEFlowIsometry G F) (x : G.SpaceTime) (h : (x.time : ℝ) ∈ e.times) : F.SpaceTime :=
  ⟨⟨x.time, e.subset_right h⟩, e.iso.slice ⟨x.time, h⟩ x.point⟩

/-- The backward kernel of an image point, pushed into an ambient slice, is the pushforward of
the backward kernel of the point along the slice isometry. -/
theorem thm1528Pole_map_kernel_aeImage {I₁ I₂ : Set ℝ} {G : MetricFlow.{u} I₁}
    {F : MetricFlow.{u} I₂} (e : AEFlowIsometry G F) (X : G.SpaceTime)
    (hX : (X.time : ℝ) ∈ e.times) (w : F.SpaceTime) (hw : w = thm1528PoleAEImage e X hX)
    {t : ℝ} (ht : t ∈ e.times) {Z : Type*} [MeasurableSpace Z]
    (emb : F.Slice ⟨t, e.subset_right ht⟩ → Z) (hemb : Measurable emb)
    (h₁ : (⟨t, e.subset_left ht⟩ : I₁) ≤ X.time)
    (h₂ : (⟨t, e.subset_right ht⟩ : I₂) ≤ w.time) :
    (F.kernelProbability ⟨t, e.subset_right ht⟩ w.time h₂ w.point).map emb =
      (G.kernelProbability ⟨t, e.subset_left ht⟩ X.time h₁ X.point).map
        (emb ∘ e.iso.slice ⟨t, ht⟩) := by
  subst hw
  exact (congrArg (fun m => ProbabilityMeasure.map m emb)
    (e.iso.map_kernelProbability ⟨t, ht⟩ ⟨X.time, hX⟩ h₁ X.point).symm).trans
    (ProbabilityMeasure.map_map _ hemb (e.iso.measurable_slice ⟨t, ht⟩))

/-- **Point convergence pulled back along almost-everywhere flow isometries.** Points
converging within the transported correspondence `C.transportAEFlowIsometry e` have images
(at common times, eventually) converging within `C`. The exceptional sets are unchanged:
common times of the transport are common times of `C`, and at them the embedded kernels agree. -/
theorem thm1528Pole_pointConvergesWithin_of_transport
    {I S : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {G : ∀ o, MetricFlow.{u} (S o)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A) (e : ∀ o, AEFlowIsometry (G o) (F o))
    (hSI : ∀ o, S o = I o) (T : ∀ o, S o) (x : ∀ o, (G o).Slice (T o)) {J : Set ℝ}
    (hx : (C.transportAEFlowIsometry e).PointConvergesWithin T x J)
    (y : ∀ o, (F o).SpaceTime)
    (h0 : ∃ h : (T none : ℝ) ∈ (e none).times,
      y none = thm1528PoleAEImage (e none) ⟨T none, x none⟩ h)
    (he : ∀ᶠ k in atTop, ∃ h : (T (some k) : ℝ) ∈ (e (some k)).times,
      y (some k) = thm1528PoleAEImage (e (some k)) ⟨T (some k), x (some k)⟩ h) :
    C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J := by
  obtain ⟨hT, hc⟩ := ((C.transportAEFlowIsometry e).pointConvergesWithin_iff T x J).mp hx
  obtain ⟨h0e, hy0⟩ := h0
  have ht0 : ((y none).time : ℝ) = T none := by rw [hy0]; rfl
  have hte : ∀ᶠ k in atTop, ((y (some k)).time : ℝ) = T (some k) :=
    he.mono fun k ⟨_, hk⟩ => by rw [hk]; rfl
  have hmemSI : ∀ o s, s ∈ S o ↔ s ∈ I o := fun o s => by rw [hSI o]
  have hS0 : I none ∩ Iio ((y none).time : ℝ) = S none ∩ Iio (T none : ℝ) := by
    ext s
    simp only [mem_inter_iff, mem_Iio, ht0, hmemSI]
  have hSn : ∀ᶠ k in atTop,
      I (some k) ∩ Iio ((y (some k)).time : ℝ) = S (some k) ∩ Iio (T (some k) : ℝ) :=
    hte.mono fun k hk => by
      ext s
      simp only [mem_inter_iff, mem_Iio, hk, hmemSI]
  apply (C.pointConvergesWithin_iff _ _ J).mpr
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [ht0]
    exact hT.congr' (hte.mono fun k hk => hk.symm)
  have hab' : Icc a b ⊆ S none ∩ Iio (T none : ℝ) := by rw [← hS0]; exact hab
  obtain ⟨-, heJ, E, hE, hgood, hvol, hw⟩ := hc a b hab'
  refine ⟨inter_subset_right.trans hab, ?_, E, hE, ?_, hvol, ?_⟩
  · filter_upwards [heJ, hSn] with k hk hsk
    rw [hsk]
    exact hk
  · filter_upwards [hgood, hSn] with k hk hsk
    rw [hsk, hS0]
    refine ⟨hk.1, hk.2.1, fun t ht => ?_⟩
    exact Correspondence.mem_commonTimes_restrictTime_of_transport C e _ _ _ (hk.2.2 ht)
  · intro ε hε
    filter_upwards [hw ε hε, hgood, hSn, he] with k hk hg hsk hek
    intro t htn ht0' hct htE
    obtain ⟨hke, hyk⟩ := hek
    have htn' : t ∈ S (some k) ∩ Iio (T (some k) : ℝ) := by rw [← hsk]; exact htn
    have ht0'' : t ∈ S none ∩ Iio (T none : ℝ) := by rw [← hS0]; exact ht0'
    have hct' := hg.2.2 ⟨⟨ht0'', hct.2.2⟩, htE⟩
    refine (congrArg₂ ProbabilityMeasure.wassersteinOnePrimal ?_ ?_).trans_le
      (hk t htn' ht0'' hct' htE)
    · exact thm1528Pole_map_kernel_aeImage (e (some k)) ⟨T (some k), x (some k)⟩ hke
        (y (some k)) hyk hct'.1.1.2 _ ((C.restrictTime _).measurable_embedding _ _) _ _
    · exact thm1528Pole_map_kernel_aeImage (e none) ⟨T none, x none⟩ h0e
        (y none) hy0 hct'.2.1.2 _ ((C.restrictTime _).measurable_embedding _ _) _ _

/-- **The transported correspondence over a renamed ambient time set.** Almost-everywhere flow
isometries `e o : G o → F o` carry `C` to a correspondence of the `G o` over `A' = A` in which
`𝔽`-distances of compatible conjugate flows on compact windows are at most those in `C`, and
point convergence pulls back to `C` at common times. -/
theorem thm1528Pole_exists_transport
    {I S : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {G : ∀ o, MetricFlow.{u} (S o)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A) (A' : Set ℝ) (hA : A' = A)
    (e : ∀ o, AEFlowIsometry (G o) (F o)) (hSI : ∀ o, S o = I o) :
    ∃ C' : Correspondence.{u, v} G A',
      (∀ (μ : ∀ o, (F o).ConjugateHeatFlow) (ν : ∀ o, (G o).ConjugateHeatFlow),
        (∀ o, (e o).iso.mapConjugateHeatFlow ((ν o).restrict _ (e o).subset_left) =
          (μ o).restrict _ (e o).subset_right) →
        ∀ a b : ℝ,
        Tendsto (fun k => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
          (some k) none (μ (some k)) (μ none) ∅) atTop (𝓝 0) →
        Tendsto (fun k =>
          (C'.restrictTime (inter_subset_left : A' ∩ Icc a b ⊆ A')).fDistanceWithin
            (some k) none (ν (some k)) (ν none) ∅) atTop (𝓝 0)) ∧
      ∀ (T : ∀ o, S o) (x : ∀ o, (G o).Slice (T o)) (J : Set ℝ),
        C'.PointConvergesWithin T x J → ∀ y : ∀ o, (F o).SpaceTime,
        (∃ h : (T none : ℝ) ∈ (e none).times,
          y none = thm1528PoleAEImage (e none) ⟨T none, x none⟩ h) →
        (∀ᶠ k in atTop, ∃ h : (T (some k) : ℝ) ∈ (e (some k)).times,
          y (some k) = thm1528PoleAEImage (e (some k)) ⟨T (some k), x (some k)⟩ h) →
        C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J := by
  subst hA
  refine ⟨C.transportAEFlowIsometry e, fun μ ν hcomp a b h => ?_,
    fun T x J hx y h0 he => thm1528Pole_pointConvergesWithin_of_transport C e hSI T x hx y h0 he⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  exact Correspondence.fDistanceWithin_restrictTime_transportAEFlowIsometry_le C e _ (some k)
    none (μ (some k)) (μ none) (ν (some k)) (ν none) (hcomp _) (hcomp _)

/-- The identity of a metric flow as an almost-everywhere flow isometry. -/
def thm1528PoleAERefl {I : Set ℝ} (F : MetricFlow.{u} I) : AEFlowIsometry F F where
  times := I
  subset_left := subset_rfl
  subset_right := subset_rfl
  null_left := by simp
  null_right := by simp
  iso := FlowIsometry.refl _

/-- The identity carries every conjugate heat flow to itself. -/
theorem thm1528PoleAERefl_map {I : Set ℝ} (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) :
    (thm1528PoleAERefl F).iso.mapConjugateHeatFlow
        (μ.restrict _ (thm1528PoleAERefl F).subset_left) =
      μ.restrict _ (thm1528PoleAERefl F).subset_right := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  refine (FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans ?_
  exact Measure.map_id

/-! ## Limit rows as sources ending at their pole -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ} (X : LimitRow.{u} E Y)

private local instance : MeasurableSpace X.M := borel _
private local instance : BorelSpace X.M := ⟨rfl⟩

theorem thm1528Pole_shiftStart_lt_neg_one : X.shiftStart < 0 - 1 := by
  have h1 := X.tolerance_mem.1
  have h2 := X.tolerance_mem.2
  have h : 1 < X.tolerance⁻¹ := one_lt_inv₀ h1 |>.mpr h2
  simp only [shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- The closed translated slab `[shiftStart, 0]` of a row. -/
def poleInterval : RealTimeInterval :=
  RealTimeInterval.closed X.shiftStart 0 X.shiftStart_lt.le

/-- The translated row on its slab, in the model `E`. -/
def poleSlabSolution : SolutionOn (I := 𝓘(ℝ, E)) (M := X.M) X.poleInterval where
  base := parabolicFamily X.S.base X.T 1 one_pos

/-- The translated row on its slab, read in the model `ℝ^{dim E}`. -/
def poleSolution :
    SolutionOn (I := 𝓡 (Module.finrank ℝ E)) (M := ModelChanged E X.M) X.poleInterval :=
  modelChangedSolution X.poleSlabSolution

theorem pole_isRicciFlowOn :
    RicciFlow.Geometry.Flow.IsRicciFlowOn X.poleSolution.base.metric X.poleInterval.carrier :=
  isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn

theorem pole_isEvolvingHeatKernelOn :
    IsEvolvingHeatKernelOn X.poleSolution.base.metric X.poleInterval.carrier
      (X.shiftKernel : KernelFunction (ModelChanged E X.M)) :=
  isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
    X.shift_isRicciFlowOn.metric_local_extension

theorem pole_regular : interior X.poleInterval.carrier ⊆ X.poleInterval.regular := by
  change interior (Icc _ _) ⊆ Ioo _ _
  rw [interior_Icc]

theorem isGreatest_pole : IsGreatest X.poleInterval.carrier 0 :=
  isGreatest_Icc X.shiftStart_lt.le

/-- The unit entropy bound of the row at the translated pole, read in `ℝ^{dim E}`. -/
theorem pole_entropy :
    -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy X.poleSolution.base.metric
      (X.shiftKernel : KernelFunction (ModelChanged E X.M)) (0 - 1) 0
      (X.p : ModelChanged E X.M) := by
  have hs : splittingStart X.T X.tolerance 1 ≤ X.T - 1 := by
    have := X.shiftStart_eq
    have := X.thm1528Pole_shiftStart_lt_neg_one
    linarith
  have h2 := RicciFlow.Bamler.Entropy.pointedNashEntropy_parabolic_rescale X.heatKernel hs
    (sub_lt_self _ one_pos) le_rfl 1 one_pos X.T X.p
  rw [show (1 : ℝ) * (X.T - 1 - X.T) = 0 - 1 by ring,
    show (1 : ℝ) * (X.T - X.T) = 0 by ring] at h2
  have h1 := pointedNashEntropy_modelChanged X.shiftMetric X.shiftKernel (0 - 1) 0 X.p
  exact X.entropy.trans_eq (h1.trans h2).symm

/-- On the slab the curvature radius is at least that of the row. -/
theorem pole_curvatureRadius_ge (x : X.M) (t : ℝ) :
    curvatureRadius X.S x (X.T + t) ≤
      curvatureRadius X.poleSolution (x : ModelChanged E X.M) t := by
  have hT : X.T ∈ X.D.carrier := X.window ⟨X.start_lt.le, le_rfl⟩
  have h := curvatureRadius_parabolicSolution X.S X.T 1 one_pos hT t x
  have hp : parabolicTime X.T 1 t = X.T + t := by simp [parabolicTime]
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hp] at h
  rw [poleSolution, curvatureRadius_modelChanged, ← h]
  exact curvatureRadius_le_of_carrier_subset (parabolicSolution X.S X.T 1 one_pos hT)
    X.poleSlabSolution rfl
    (fun s hs => X.shift_slab_subset hs) x t

/-- **For rows ending at their pole**, the slab radius truncated at `ρ`, `ρ² ≤ t - shiftStart`,
is at most the row radius: every row time within `ρ²` of `t` lies in the slab. -/
theorem pole_min_curvatureRadius_le (hTD : IsGreatest X.D.carrier X.T) {x : X.M} {t ρ : ℝ}
    (hρ : ρ ^ 2 ≤ t - X.shiftStart) :
    min (curvatureRadius X.poleSolution (x : ModelChanged E X.M) t) (ENNReal.ofReal ρ) ≤
      curvatureRadius X.S x (X.T + t) := by
  have hT : X.T ∈ X.D.carrier := X.window ⟨X.start_lt.le, le_rfl⟩
  have h := curvatureRadius_parabolicSolution X.S X.T 1 one_pos hT t x
  have hp : parabolicTime X.T 1 t = X.T + t := by simp [parabolicTime]
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hp] at h
  rw [poleSolution, curvatureRadius_modelChanged, ← h]
  unfold curvatureRadius
  apply thm1528Pole_min_parabolicBoundRadius_le
  intro s hs hst
  have hs' : X.T + s / 1 ∈ X.D.carrier := hs
  rw [div_one] at hs'
  have h1 : X.T + s ≤ X.T := hTD.2 hs'
  have h2 := (abs_le.mp hst).1
  exact ⟨by linarith, by linarith⟩

variable [NeZero (Module.finrank ℝ E)]

/-- The metric flow of the slab source. -/
def poleFlow : MetricFlow.{u} X.poleInterval.carrier :=
  metricFlowOfRicciFlowOn ordConnected_Icc X.pole_isRicciFlowOn X.pole_isEvolvingHeatKernelOn

/-- The conjugate heat kernel of the slab source based at the pole. -/
def poleConjugate : X.poleFlow.ConjugateHeatFlow :=
  X.poleFlow.conjugateHeatKernelOfGreatest X.isGreatest_pole (show ModelChanged E X.M from X.p)

/-- Past the pole, the row's conjugate heat kernel has full support. -/
theorem thm1528Pole_slabConjugate_support_eq_univ (t : Ioo X.shiftStart 0) :
    (X.slabConjugate.probability ⟨t, Ioo_subset_Icc_self t.2⟩ :
      Measure (X.slabFlow.Slice ⟨t, Ioo_subset_Icc_self t.2⟩)).support = univ := by
  rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
    ⟨t, Ioo_subset_Icc_self t.2⟩ ⟨0, X.isGreatest_slab.1⟩ t.2.2]
  unfold slabFlow metricFlowOfRicciFlowOn
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
    (t := ⟨0, X.isGreatest_slab.1⟩) t.2.2

/-- **The slab source is the row's slab pair, almost everywhere**, on `(shiftStart, 0)`. -/
def poleAEFlowIsometry : MetricFlow.AEFlowIsometry X.poleFlow X.slabPair.flow where
  times := Ioo X.shiftStart 0
  subset_left := Ioo_subset_Icc_self
  subset_right := Ioo_subset_Icc_self
  null_left := by
    apply measure_mono_null (t := {X.shiftStart, 0})
    · intro t ht
      rcases eq_or_lt_of_le ht.1.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (eq_of_le_of_not_lt ht.1.2 fun h' => ht.2 ⟨h, h'⟩)
    · exact (Set.toFinite _).measure_zero _
  null_right := by
    apply measure_mono_null (t := {X.shiftStart, 0})
    · intro t ht
      rcases eq_or_lt_of_le ht.1.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (eq_of_le_of_not_lt ht.1.2 fun h' => ht.2 ⟨h, h'⟩)
    · exact (Set.toFinite _).measure_zero _
  iso :=
    (modelChangeFlowIsometry ordConnected_Ioo
      (X.shift_isRicciFlowOn.mono Ioo_subset_Icc_self)
      (X.shift_isEvolvingHeatKernelOn.mono Ioo_subset_Icc_self)
      (X.pole_isRicciFlowOn.mono Ioo_subset_Icc_self)
      (X.pole_isEvolvingHeatKernelOn.mono Ioo_subset_Icc_self)).trans
    (ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate Ioo_subset_Icc_self
      X.thm1528Pole_slabConjugate_support_eq_univ).symm

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf in
/-- The source kernel from the pole is carried to the slab pair's distinguished flow. -/
theorem poleAEFlowIsometry_map :
    X.poleAEFlowIsometry.iso.mapConjugateHeatFlow
        (X.poleConjugate.restrict _ X.poleAEFlowIsometry.subset_left) =
      X.slabPair.conjugate.restrict _ X.poleAEFlowIsometry.subset_right := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  refine (MetricFlow.FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans ?_
  have ht : (t : ℝ) ∈ Icc X.shiftStart 0 := Ioo_subset_Icc_self t.2
  apply (X.slabConjugate.restrictSupport_measurableEmbedding ⟨t, ht⟩).map_injective
  refine (Measure.map_map
    (X.slabConjugate.restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable
    (X.poleAEFlowIsometry.iso.slice t).continuous.measurable).trans ?_
  refine Measure.map_id'.trans ?_
  refine Eq.trans ?_ (X.slabConjugate.map_onSupport_probability ⟨t, ht⟩).symm
  have hsrc := (MetricFlow.conjugateHeatKernelOfGreatest_probability _ X.isGreatest_pole
    (show ModelChanged E X.M from X.p) ⟨t, Ioo_subset_Icc_self t.2⟩).trans
      (metricFlowOfRicciFlowOn_kernel ordConnected_Icc X.pole_isRicciFlowOn
        X.pole_isEvolvingHeatKernelOn _ _)
  have hslab := (MetricFlow.conjugateHeatKernelOfGreatest_probability _ X.isGreatest_slab
    (show X.M from X.p) ⟨t, ht⟩).trans (metricFlowOfRicciFlowOn_kernel ordConnected_Icc
      X.shift_isRicciFlowOn X.shift_isEvolvingHeatKernelOn _ _)
  refine (hsrc.trans ?_).trans hslab.symm
  have hv : sliceVolume X.poleSolution.base.metric = sliceVolume X.shiftMetric :=
    funext (sliceVolume_modelChanged X.shiftMetric)
  unfold conjugateKernelMeasure
  rw [hv]
  rfl

/-- A point of the slab pair's spacetime (at the pole time). -/
theorem slabPair_spaceTime_nonempty : Nonempty X.slabPair.flow.SpaceTime := by
  obtain ⟨p⟩ := X.slabPair.nonempty_slice ⟨0, X.isGreatest_slab.1⟩
  exact ⟨⟨⟨0, X.isGreatest_slab.1⟩, p⟩⟩

end LimitRow

/-! ## The statement and its proof -/

variable (E) in
/-- **Proposition 15.26 (`Prop_cover_sublevel_tdrrm`, l.4931–4935) for rows ending at their
pole.** `Thm1528FullSublevelCoverStatement` with the two added premises
`∀ i, IsGreatest (Z i).D.carrier (Z i).T` (the source's `I_i = (-T_i, 0]`, l.4475) and
`Δ ≤ n + 2`; the constants `r̄, C` depend on `(Y, A, T, ε)` only, as there. -/
def Thm1528FullSublevelCoverPoleStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → Δ ≤ n + 2 →
  ∀ (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ), 0 < ε → ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, Thm1528IsFullRadius Z φ R C rad →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ {z | (z.time : ℝ) < 0 ∧ rad z ≤ (r : ℝ≥0∞)} ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ rad z ≤ (r : ℝ≥0∞)} ∩
              R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Proposition 15.26 for rows ending at their pole**, by transport of the original-sequence
lemma `exists_continuous_eventual_originalRadius_sublevel_cover` at
`q = ((Y, 1), (A, T), ε)`. -/
theorem thm1528FullSublevelCoverPole (n Δ : ℕ) :
    Thm1528FullSublevelCoverPoleStatement.{u} E n Δ := by
  intro _ hn hΔ hΔn Y A Tm ε hε
  subst hn
  obtain ⟨r₀, C₀, hcover⟩ := hΔ.exists_continuous_eventual_originalRadius_sublevel_cover
  let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
    ((Y, ⟨1, mem_Ioi.mpr one_pos⟩), (A, Tm), ⟨ε, hε⟩)
  obtain ⟨hr₀, hC₀, hq⟩ := hcover q
  refine ⟨r₀ q, C₀ q, hr₀.1, (zero_lt_one.trans hC₀).le, ?_⟩
  intro Z hTZ hlim φ R C hZ rad hrad x₀ hx₀ hbase r hr
  obtain ⟨hφ, hRt, -, hRb, hsing, -, -, hconv⟩ := id hZ
  obtain ⟨_, hsub⟩ := hsing
  obtain ⟨⟨t₀, ht₀⟩, p₀⟩ := x₀
  change t₀ = 0 at hx₀
  subst hx₀
  have hTinf : IsGreatest R.times 0 := ⟨ht₀, fun t ht => by rw [hRt] at ht; exact ht⟩
  have hI : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hHinf : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hRb (Iic 0) subset_rfl).concentrated
  have hstart : Tendsto (fun i => (Z (φ i)).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hφ.tendsto_atTop
  have hanchor : ∀ᶠ i in atTop, (0 : ℝ) - 1 ∈ (Z (φ i)).poleInterval.carrier :=
    Eventually.of_forall fun i => ⟨(Z (φ i)).thm1528Pole_shiftStart_lt_neg_one.le, by norm_num⟩
  have hN : ∀ᶠ i in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy
      (Z (φ i)).poleSolution.base.metric
      ((Z (φ i)).shiftKernel : KernelFunction (ModelChanged E (Z (φ i)).M)) (0 - 1) 0
      ((Z (φ i)).p : ModelChanged E (Z (φ i)).M) :=
    Eventually.of_forall fun i => (Z (φ i)).pole_entropy
  have key := @hq (fun i => ModelChanged E (Z (φ i)).M) _ _ _ _ _ _
    (fun i => (Z (φ i)).poleInterval) (fun i => (Z (φ i)).poleSolution)
    (fun _ => ordConnected_Icc) (fun i => (Z (φ i)).pole_regular)
    (fun i => (Z (φ i)).pole_isRicciFlowOn)
    (fun i => ((Z (φ i)).shiftKernel : KernelFunction (ModelChanged E (Z (φ i)).M)))
    (fun i => (Z (φ i)).pole_isEvolvingHeatKernelOn) 0 (fun i => (Z (φ i)).isGreatest_pole)
    (fun i => ((Z (φ i)).p : ModelChanged E (Z (φ i)).M)) hanchor hN R.times R.flow hTinf p₀
    hI hHinf (thm1528_poleKernel_support R hTinf hsub p₀)
  -- the source family and the transport
  let Sd : Option ℕ → Set ℝ := fun o => o.elim R.times (fun i => (Z (φ i)).poleInterval.carrier)
  let G : ∀ o, MetricFlow.{u} (Sd o) := fun o => match o with
    | none => R.flow
    | some i => (Z (φ i)).poleFlow
  let e : ∀ o, AEFlowIsometry (G o) ((limitRowFamily Z φ R o).flow) := fun o => match o with
    | none => thm1528PoleAERefl R.flow
    | some i => (Z (φ i)).poleAEFlowIsometry
  have hSI : ∀ o, Sd o = (limitRowFamily Z φ R o).times := by
    intro o
    cases o <;> rfl
  obtain ⟨C', hC'd, hC'p⟩ := thm1528Pole_exists_transport C R.times hRt e hSI
  let νG : ∀ o, (G o).ConjugateHeatFlow := fun o => match o with
    | none => R.flow.conjugateHeatKernelOfGreatest hTinf p₀
    | some i => (Z (φ i)).poleConjugate
  have hνR : R.conjugate = R.flow.conjugateHeatKernelOfGreatest hTinf p₀ :=
    thm1528_conjugate_eq_poleKernel R hTinf hsub p₀
  have hcomp : ∀ o, (e o).iso.mapConjugateHeatFlow ((νG o).restrict _ (e o).subset_left) =
      ((limitRowFamily Z φ R o).conjugate).restrict _ (e o).subset_right := by
    intro o
    cases o with
    | none =>
      change (thm1528PoleAERefl R.flow).iso.mapConjugateHeatFlow
          ((R.flow.conjugateHeatKernelOfGreatest hTinf p₀).restrict _ subset_rfl) =
        R.conjugate.restrict _ subset_rfl
      rw [hνR]
      exact thm1528PoleAERefl_map R.flow _
    | some k => exact (Z (φ k)).poleAEFlowIsometry_map
  have hdist : ∀ a b : ℝ, Icc a b ⊆ R.times →
      (∀ᶠ i in atTop, Icc a b ⊆ (Z (φ i)).poleInterval.carrier) ∧
      Tendsto (fun i => (C'.restrictTime (inter_subset_left : R.times ∩ Icc a b ⊆ R.times)
        ).fDistanceWithin (some i) none (νG (some i)) (νG none) ∅) atTop (𝓝 0) := by
    intro a b hab
    have hab' : Icc a b ⊆ Iic (0 : ℝ) := hRt ▸ hab
    refine ⟨?_, hC'd (fun o => (limitRowFamily Z φ R o).conjugate) νG hcomp a b ?_⟩
    · filter_upwards [hstart.eventually_lt_atBot a] with k hk
      intro t ht
      exact ⟨(hk.trans_le ht.1).le, hab' ht⟩
    · have h := (hconv a b hab').2.2
      simpa only [empty_inter] using h
  have hR : ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ (t : ∀ i, (Z (φ i)).poleInterval.carrier) (x : ∀ i, ModelChanged E (Z (φ i)).M),
        C'.PointConvergesWithin
          (fun o => match o with | none => z.time | some i => t i)
          (fun o => match o with | none => z.point | some i => x i) ∅ →
        Tendsto (fun i => curvatureRadius (Z (φ i)).poleSolution (x i) (t i)) atTop
          (𝓝 (rad z)) := by
    intro z hz t x hpt
    have htt : Tendsto (fun i => ((t i : ℝ))) atTop (𝓝 (z.time : ℝ)) := hpt.1
    have hza : (z.time : ℝ) ∈ Ioo ((z.time : ℝ) - 1) 0 := ⟨by linarith, hz⟩
    obtain ⟨N₁, hN₁⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ ((z.time : ℝ) - 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htt.eventually (isOpen_Ioo.mem_nhds hza))
    set a : ℝ := (z.time : ℝ) - 1 with ha
    set M : ℕ := max N₁ N₂ with hM
    obtain ⟨hlt, hS⟩ := hN₁ M (le_max_left _ _)
    have htW : ∀ i, M ≤ i → (t i : ℝ) ∈ Ioo a 0 :=
      fun i hi => hN₂ i ((le_max_right _ _).trans hi)
    have htE : ∀ i, M ≤ i → (t i : ℝ) ∈ Ioo (Z (φ i)).shiftStart 0 := fun i hi => by
      have h1 := hlt (i - M)
      rw [Nat.sub_add_cancel hi] at h1
      exact ⟨h1.trans (htW i hi).1, (htW i hi).2⟩
    let y : ∀ o, (limitRowFamily Z φ R o).flow.SpaceTime := fun o => match o with
      | none => z
      | some i => if h : (t i : ℝ) ∈ Ioo (Z (φ i)).shiftStart 0 then
          thm1528PoleAEImage (e (some i)) ⟨t i, x i⟩ h
        else Classical.choice (Z (φ i)).slabPair_spaceTime_nonempty
    have hy : ∀ i (hi : M ≤ i),
        y (some i) = thm1528PoleAEImage (e (some i)) ⟨t i, x i⟩ (htE i hi) :=
      fun i hi => dite_eq_left (htE i hi)
    have hC : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ :=
      hC'p _ _ ∅ hpt y ⟨z.time.2, rfl⟩
        (eventually_atTop.mpr ⟨M, fun i hi => ⟨htE i hi, hy i hi⟩⟩)
    have hCM := (Correspondence.pointConvergesWithin_reindex_add_iff C (fun o => (y o).time)
      (fun o => (y o).point) M).mpr hC
    have hmem : ∀ o : Option ℕ, ((y (o.map (fun k => k + M))).time : ℝ) ∈ Ioo a 0 := by
      intro o
      cases o with
      | none => exact hza
      | some k =>
        change ((y (some (k + M))).time : ℝ) ∈ Ioo a 0
        rw [hy _ (Nat.le_add_left M k)]
        exact htW _ (Nat.le_add_left M k)
    have hWin := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
      (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)
      (fun o => (y (o.map (fun k => k + M))).time) hmem
      (fun o => (y (o.map (fun k => k + M))).point) ∅ hCM
    let W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime := fun o =>
      ⟨⟨((y (o.map (fun k => k + M))).time : ℝ),
        ⟨⟨(limitRowTail Z φ R M o).subset (y (o.map (fun k => k + M))).time.2, hmem o⟩,
          (y (o.map (fun k => k + M))).time.2⟩⟩, (y (o.map (fun k => k + M))).point⟩
    have hR1 := hrad a M hlt hS z hza W rfl hWin
    have hf : Tendsto (fun k => curvatureRadius (Z (φ (k + M))).S (x (k + M))
        ((Z (φ (k + M))).T + t (k + M))) atTop (𝓝 (rad z)) := by
      refine hR1.congr fun k => ?_
      change curvatureRadius (Z (φ (k + M))).S
        ((y (some (k + M))).point.val : (Z (φ (k + M))).M)
        ((Z (φ (k + M))).T + ((y (some (k + M))).time : ℝ)) = _
      rw [hy _ (Nat.le_add_left M k)]
      rfl
    apply (tendsto_add_atTop_iff_nat M).mp
    refine thm1528Pole_tendsto_of_min_le hf
      (fun k => (Z (φ (k + M))).pole_curvatureRadius_ge (x (k + M)) (t (k + M))) fun ρ => ?_
    have h1 : ∀ᶠ k in atTop, (z.time : ℝ) - 1 < t (k + M) :=
      (htt.comp (tendsto_add_atTop_nat M)).eventually
        (eventually_gt_nhds (show (z.time : ℝ) - 1 < z.time by linarith))
    have h2 : ∀ᶠ k in atTop, (Z (φ (k + M))).shiftStart < (z.time : ℝ) - 1 - ρ ^ 2 :=
      (hstart.comp (tendsto_add_atTop_nat M)).eventually_lt_atBot _
    filter_upwards [h1, h2] with k hk1 hk2
    exact (Z (φ (k + M))).pole_min_curvatureRadius_le (hTZ _) (by linarith)
  have hpast : (0 : ℝ) - (Tm : ℝ) - ((⟨ε, hε⟩ : Ioi (0 : ℝ)) : ℝ) ^ 2 ∈ R.times := by
    rw [hRt, mem_Iic]
    have := Tm.coe_nonneg
    change (0 : ℝ) - Tm - ε ^ 2 ≤ 0
    nlinarith [sq_nonneg ε]
  have hk : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℤ) = (Module.finrank ℝ E : ℤ) + 2 - Δ := by
    omega
  obtain ⟨c, hcQ, hcard, hcov⟩ := key C' hdist rad hR hpast r hr _ hk hbase
  refine ⟨c, hcQ, ?_, hcov⟩
  have hkR : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) + 2 - Δ := by
    rw [Nat.cast_sub hΔn]
    push_cast
    ring
  rw [show -(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε =
    -((Module.finrank ℝ E + 2 - Δ : ℕ) : ℝ) - ε by rw [hkR]; ring]
  exact hcard

end RicciFlow.Bamler.Structure
