/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashKernelFloor
import RicciFlow.Bamler.Structure.Box210Closed
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # The floor `f_x ≥ -C` on `ℛ*_s` at small scales (`LimitNashStarFloorStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5283–5290 (the first half of `eq_fxpinfty_bounds`), in the setting of Subsection 2.3.

`limitNashStarFloor` proves `LimitNashStarFloorStatement n` (`LimitNashKernelFloor.lean`).

1. `rowNashBase_uniform`: row points `x_k → x` within `𝔉` (Theorem 6.19) have, for large `k`,
   `NashBaseBounds` at every scale `τ ∈ (0, τ₁]` with one `B`. The Nash floor
   `𝒩_{x_k}(τ₁) ≥ -Y` (`box210BoundsRowFloor`) passes to `τ ≤ τ₁` by monotonicity (Bamler I,
   Proposition 5.2), and `kernelPotential_bounds_of_nashFloor` (`Prop_L_infty_HK_bound`,
   `Prop_int_ealphaf`) has constants monotone in `τ`; `box210BoundsRowIdent` reads them
   intrinsically.
2. `neg_le_nashIntegrand_of_rows`: at `y ∈ ℛ*_s`, if `f_x(y) < -B` then `f_x < -B - δ` on a
   compact chart neighbourhood `G ⊆ ℛ_s ∩ ℛ*_s` of `y` (`ℛ*` is open and lies in `ℛ` below
   `sup I^∞`, `domain_below_of_export`; `f_x` is continuous there,
   `continuousAt_nashIntegrand_of_smooth`). The Fatou direction `setLIntegral_le_of_rows` with
   `ψ(z) = max(-B - z, 0)` gives `∫_G ψ(f_x) dν = 0`, while `ν_{x;s}` has full support (the pair's
   conjugate flow does), so `ν(G) > 0`: a contradiction.

No null condition on `𝒮*` is used, nor box #6, the radius or Nash transfer, or `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.HeatKernelBootstrap
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped ENNReal NNReal Manifold

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Uniform row bounds at all small scales.** For row points `x_k → x_∞` within `𝔉` and a limit
time `a < t_∞`, one `B ≥ 0` gives `NashBaseBounds` at `x_k` for large `k`, at every scale
`τ ∈ (0, (t_∞ - a)/2]`. -/
theorem rowNashBase_uniform {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o))
    (hconv : L.C.PointConvergesWithin t' x' ∅) {a : ℝ} (ha : a ∈ L.limit.times)
    (hat : a < (t' none : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ τ : ℝ, 0 < τ → τ ≤ ((t' none : ℝ) - a) / 2 →
      ∀ hk : 0 < τ ∧
          ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
        NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
          ⟨t' (some k), x' (some k)⟩ τ hk B := by
  set τ₁ : ℝ := ((t' none : ℝ) - a) / 2 with hτ₁def
  have hτ₁ : 0 < τ₁ := by rw [hτ₁def]; linarith
  set c : ℝ := τ₁ / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hs₁ : (t' none : ℝ) - τ₁ ∈ L.limit.times :=
    L.ordConnected.out ha (t' none).2 ⟨by rw [hτ₁def]; linarith, by linarith⟩
  obtain ⟨Y, hY⟩ := box210BoundsRowFloor L t' x' hconv τ₁ hτ₁ hs₁
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have haI : a ∈ limitTimes Tinf := by rw [← L.times_eq]; exact ha
  have haa : Icc a a ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact haI
  have hev_a : ∀ᶠ k in atTop, a ∈ limitTimes (L.toSmoothSeq.T k) :=
    (hS.converges a a haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev_t : ∀ᶠ k in atTop, (t' none : ℝ) - τ₁ / 2 < (t' (some k) : ℝ) :=
    hTt.eventually (lt_mem_nhds (by linarith))
  have hNpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  set nn : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) with hnn
  have hnn0 : 0 ≤ nn := Nat.cast_nonneg _
  set B1 : ℝ := Real.log (kernelBound (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      (nn / (2 * c) * τ₁)) + Y + nn / 2 * Real.log (4 * Real.pi) with hB1
  set B2 : ℝ := Real.exp ((nn + τ₁ * (nn / (2 * c))) * (1 / 2)) with hB2
  set B : ℝ := max (max B1 B2) 0 with hB
  have hB1B : B1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2B : B2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B, le_max_right _ _, ?_⟩
  filter_upwards [hY, hev_a, hev_t] with k hYk hak htk
  intro τ hτ hτle hk
  have htkR : ((t' (some k)) : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
    (pairFamily L.toSmoothSeq Tinf L.limit (some k)).subset (t' (some k)).2
  have hwin : Icc a (t' (some k) : ℝ) ⊆ limitTimes (L.toSmoothSeq.T k) := fun r hr =>
    (limitTimes_ordConnected _).out hak htkR hr
  -- monotonicity of the Nash entropy in the scale (Bamler I, Proposition 5.2)
  have hlt₁ : (t' (some k) : ℝ) - τ₁ < t' (some k) := sub_lt_self _ hτ₁
  have hwin₁ : Icc ((t' (some k) : ℝ) - τ₁) (t' (some k)) ⊆ limitTimes (L.toSmoothSeq.T k) :=
    fun r hr => hwin ⟨by linarith [hr.1], hr.2⟩
  let D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closed
    ((t' (some k) : ℝ) - τ₁) (t' (some k)) hlt₁.le
  let Sol : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓡 n)
      (M := L.toSmoothSeq.M k) D := { base := { metric := L.toSmoothSeq.g k } }
  have hSol : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn Sol :=
    ((L.toSmoothSeq.isRicciFlowOn k).mono hwin₁).isSolutionOn_of_ordConnected ordConnected_Icc
      hlt₁ (fun _ h => h)
  have hker : IsEvolvingHeatKernel Sol.family.metric ((t' (some k) : ℝ) - τ₁) (t' (some k))
      (L.toSmoothSeq.K k) :=
    L.toSmoothSeq.isKernel k _ _ hlt₁ hwin₁
  have hg : MetricFamilyLocallySmoothOn Sol.family.metric ((t' (some k) : ℝ) - τ₁)
      (t' (some k)) :=
    (L.toSmoothSeq.isRicciFlowOn k).metric_local_extension.mono hwin₁
  have hmono := pointedNashEntropy_antitoneOn_scale Sol hSol hker hg le_rfl (fun _ h => h)
    (fun _ h => h) hNpos (x' (some k)).val
  have hm := hmono (a := τ) (b := τ₁) ⟨hτ, by linarith⟩ ⟨hτ₁, by linarith⟩ hτle
  change pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k)
      ((t' (some k) : ℝ) - τ₁) (t' (some k)) (x' (some k)).val ≤
    pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k)
      ((t' (some k) : ℝ) - τ) (t' (some k)) (x' (some k)).val at hm
  have hN : -Y ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k)
      ((t' (some k) : ℝ) - τ) (t' (some k)) (x' (some k)).val := hYk.trans hm
  -- the smooth bounds, with constants monotone in the scale
  have hroom : a + c ≤ (t' (some k) : ℝ) - τ := by
    rw [hcdef]
    linarith
  obtain ⟨h1, h2⟩ := kernelPotential_bounds_of_nashFloor (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) hc hroom (sub_lt_self _ hτ) hwin (x' (some k)).val hN
  simp only [sub_sub_cancel] at h1 h2
  have hκ0 : 0 ≤ nn / (2 * c) * τ := by positivity
  have hκ1 : nn / (2 * c) * τ ≤ nn / (2 * c) * τ₁ :=
    mul_le_mul_of_nonneg_left hτle (by positivity)
  have hkb := kernelBound_monotoneOn hNpos (mem_Ici.2 hκ0) (mem_Ici.2 (hκ0.trans hκ1)) hκ1
  have hlog := Real.log_le_log (kernelBound_pos hNpos hκ0) hkb
  have hexp : Real.exp ((nn + τ * (nn / (2 * c))) * (1 / 2)) ≤ B2 := by
    rw [hB2]
    gcongr
  refine box210BoundsRowIdent L k ⟨t' (some k), x' (some k)⟩ τ hk B (fun y => ?_)
    (h2.trans (hexp.trans hB2B))
  refine le_trans ?_ (h1 y)
  rw [hB1] at hB1B
  linarith

/-- **The floor at a point of `ℛ*_s` from uniform row bounds.** -/
theorem neg_le_nashIntegrand_of_rows {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o))
    (hconv : L.C.PointConvergesWithin t' x' ∅)
    (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times) (B : ℝ)
    (hrow : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
        ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
        ⟨t' (some k), x' (some k)⟩ τ hk B)
    (y : L.flow.Slice ⟨_, hbase⟩)
    (hys : (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') :
    -B ≤ nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ y := by
  by_contra hcon
  rw [not_le] at hcon
  set f := nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hf
  set δ : ℝ := (-B - f y) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- `ℛ*` is open and lies in `ℛ` near `y`
  obtain ⟨hyR, U, hUo, hyU, hUR, hUs, -⟩ := domain_below_of_export hS hS.ordConnected_times hIn
    hS.regularPartsCompatible'
    (fun z hz hzl => lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
      hS.regularPartsCompatible' z hz hzl) _ hys
    ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩
  -- a chart of the slice at `y`
  obtain ⟨ns, -, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' strictMono_id
  obtain ⟨K, p, ⟨t, htm⟩, hpt, -⟩ := hat _ hys
    ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩
  have hts : t = (t' none : ℝ) - τ :=
    congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpt
  subst hts
  have hp : K.lim.slice ⟨_, htm⟩ p = y :=
    (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact hS.leftOpen none t ht
  have hacc : IsLeftAccumulationTime L.limit.times ((t' none : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  have hemb := K.lim.isOpenEmbedding_slice_of_leftAccumulation ⟨_, htm⟩ hacc
  have hincl := continuous_sliceInclusion L.flow ⟨_, hbase⟩ hacc
  have hyR' : y ∈ regularSlice L.flow ⟨_, hbase⟩ := hyR
  have hfc := continuousAt_nashIntegrand_of_smooth L hS hIn t' x' τ hτ hbase y hyR' hys
  -- a compact neighbourhood `G` of `y` in `ℛ_s ∩ ℛ*_s` on which `f < -B - δ`
  set V : Set (L.flow.Slice ⟨_, hbase⟩) :=
    (fun z => (⟨⟨_, hbase⟩, z⟩ : L.flow.SpaceTime)) ⁻¹' U ∩ f ⁻¹' Iio (-B - δ) with hV
  have hVy : V ∈ 𝓝 y := inter_mem ((hUo.preimage hincl).mem_nhds hyU)
    (hfc.preimage_mem_nhds (Iio_mem_nhds (by rw [hδ]; linarith)))
  have : LocallyCompactSpace K.lim.Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 K.lim.dim)
  have hVp : K.lim.slice ⟨_, htm⟩ ⁻¹' V ∈ 𝓝 p :=
    hemb.continuous.continuousAt.preimage_mem_nhds (hp ▸ hVy)
  obtain ⟨N, hNp, hNV, hNc⟩ := local_compact_nhds hVp
  set G := K.lim.slice ⟨_, htm⟩ '' N with hG
  have hGc : IsCompact G := hNc.image hemb.continuous
  have hGV : G ⊆ V := image_subset_iff.2 hNV
  have hGR : G ⊆ regularSlice L.flow ⟨_, hbase⟩ := fun z hz => hUR (hGV hz).1
  have hGs : ∀ z ∈ G, (⟨⟨_, hbase⟩, z⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' :=
    fun z hz => hUs (hGV hz).1
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  -- the Fatou direction: `∫_G max(-B - f, 0) dν = 0`
  have hrow' : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
      ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      ∫⁻ z, ENNReal.ofReal ((fun w => max (-B - w) 0) (nashIntegrand
          (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
          n ⟨t' (some k), x' (some k)⟩ τ hk z))
        ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
          ⟨t' (some k), x' (some k)⟩ τ hk ≤ 0 := by
    filter_upwards [hrow] with k hk
    intro hk'
    obtain ⟨h1, -, -⟩ := hk hk'
    refine (lintegral_congr_ae (h1.mono fun z hz => ?_)).trans_le (le_of_eq lintegral_zero)
    rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
  have hup := setLIntegral_le_of_rows (box210ChartVolumeLower_of_chartVolume box210ChartVolume)
    L hS hIn t' x' hconv τ hτ hbase (fun w => max (-B - w) 0)
    ((continuous_const.sub continuous_id).max continuous_const) 0 hrow' G hGc hGR hGs
  -- `ν_{x;s}` has full support, so `ν(G) > 0`
  set ν := nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hν
  have hst : (⟨_, hbase⟩ : L.limit.times) < t' none := by
    change (t' none : ℝ) - τ < t' none
    exact sub_lt_self _ hτ
  have hsupp : (L.flow.kernel ⟨_, hbase⟩ (t' none) hst.le (x' none)).support = univ := by
    rw [← sliceSupport_eq_kernel_support L.flow ⟨_, hbase⟩ (t' none) hst (x' none),
      ← ConjugateHeatFlow.support_eq_sliceSupport L.flow L.limit.conjugate ⟨_, hbase⟩
        (t' none) hst]
    exact L.limit.fullSupport _
  have hO : K.lim.slice ⟨_, htm⟩ '' interior N ∈ 𝓝 y := by
    rw [← hp]
    exact hemb.isOpenMap.image_mem_nhds (interior_mem_nhds.2 hNp)
  have hpos := (Measure.mem_support_iff_forall y).1 (hsupp ▸ mem_univ y) _ hO
  have hνG : 0 < ν G := by
    have h : L.flow.kernel ⟨_, hbase⟩ (t' none) hst.le (x' none)
        (G ∩ regularSlice L.flow ⟨_, hbase⟩) ≤
        (L.flow.kernel ⟨_, hbase⟩ (t' none) hst.le (x' none)).restrict
          (regularSlice L.flow ⟨_, hbase⟩) G := Measure.le_restrict_apply _ _
    exact (hpos.trans_le (measure_mono ((image_mono interior_subset).trans
      (subset_inter subset_rfl hGR)))).trans_le h
  have hlow : ENNReal.ofReal δ * ν G ≤
      ∫⁻ z in G, ENNReal.ofReal ((fun w => max (-B - w) 0) (f z)) ∂ν := by
    refine le_trans (le_of_eq (setLIntegral_const G _).symm) ?_
    refine lintegral_mono_ae ((ae_restrict_iff' hGm).2 (Eventually.of_forall fun z hz => ?_))
    have hz' : f z < -B - δ := (hGV hz).2
    exact ENNReal.ofReal_le_ofReal (le_max_of_le_left (by linarith))
  have h0 := (hlow.trans hup).antisymm bot_le
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hδ0).ne' hνG.ne').ne' h0

/-- **`LimitNashStarFloorStatement n`** (Bamler III, `eq_fxpinfty_bounds`, first half). -/
theorem limitNashStarFloor (n : ℕ) [NeZero n] : LimitNashStarFloorStatement n := by
  intro Y₀ τ₀ Tinf L hS hIn x _
  let d : ∀ k : ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.SpaceTime := fun k =>
    ⟨⟨_, (hIn (some k)).nonempty.some_mem⟩,
      Classical.choice ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).nonempty_slice _)⟩
  obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend x d
  obtain ⟨a, ha, hax⟩ := hS.leftOpen none x.time (L.limit.subset x.time.2)
  have ha' : a ∈ L.limit.times := by rw [L.times_eq]; exact ha
  let t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times := fun o =>
    (extend (P := pairFamily L.toSmoothSeq Tinf L.limit) x xs o).time
  let x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o) :=
    fun o => (extend (P := pairFamily L.toSmoothSeq Tinf L.limit) x xs o).point
  have hconv : L.C.PointConvergesWithin t' x' ∅ := hxs
  have hat : a < (t' none : ℝ) := hax
  obtain ⟨B, -, hrow⟩ := rowNashBase_uniform L hS t' x' hconv ha' hat
  refine ⟨B, ((x.time : ℝ) - a) / 2, by linarith, fun τ hτ hτlt hs y hy => ?_⟩
  have hrowτ : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
      ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
        ⟨t' (some k), x' (some k)⟩ τ hk B :=
    hrow.mono fun k hk => hk τ hτ hτlt.le
  exact neg_le_nashIntegrand_of_rows L hS hIn t' x' hconv τ hτ hs B hrowτ y hy

end RicciFlow.Bamler.Structure
