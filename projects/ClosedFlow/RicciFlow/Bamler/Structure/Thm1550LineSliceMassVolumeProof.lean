/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineTruncSlopeDerivChildren
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren

/-! # Theorem 15.50 (v): kernel mass against slice volume on the transition region

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. This file proves child (3), `Thm1550LineSliceMassVolumeStatement`
(`Thm1550LineTruncSlopeDerivChildren.lean`).

Write `u = t - σ` and `S = {x ∈ ℛ_u : 0 < η_r(x) < 1, δ < (4πσ)^{n/2} K(x_s; x)}`. `S` is open
in the slice `ℛ_u` (`η_r` and `K(x_s; ·)` are continuous there, `u < t`). Through every point of
`S` passes a regular chart `c` with `u ∈ openTimes c`, and on its slice
`c_u^* ν = K(x_s; ·) dg_u` (`comap_kernel_eq_withDensity_regularPartHeatKernel`), so
`ν(c_u(D)) ≤ Kmax |D|_{g_u}`. Countably many chart ranges cover the kernel set (Lindelöf); the
disjointed images `J_n` give measurable chart pieces `D_n ⊆ c_n⁻¹(S)` with disjoint images in
`S`, and `Σ |D_n|_{g_u} ≤ |S|_u` (`tsum_chart_volume_le_sliceVolume_of_isOpen`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (3) of the slice-slope derivative bound: kernel mass against slice volume on the
open transition region** (`Thm1550LineSliceMassVolumeStatement`). -/
theorem thm1550LineSliceMassVolume {k : ℕ} :
    Thm1550LineSliceMassVolumeStatement.{u} E k := by
  classical
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ r hr σ hσ hu hut s hs Kmax hK
  set 𝓢 := thm1560Spacetime R.flow hI' hIn' hcompat' with h𝓢
  set n : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hn
  set uu : ℝ := (t : ℝ) - σ with huu
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hσ0 : 0 < σ := lt_of_lt_of_le (half_pos hτ) hσ.1
  have hsx : uu < ((⟨t, γ s⟩ : R.flow.SpaceTime).time : ℝ) := by
    change (t : ℝ) - σ < t
    linarith
  have hacc : IsLeftAccumulationTime R.times uu := isLeftAccumulationTime_of_leftOpen hI' hIl hu
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set S : Set R.flow.regularPart := {x : R.flow.regularPart |
    ((x : R.flow.SpaceTime).time : ℝ) = uu ∧ 0 < η (r : ℝ) x ∧ η (r : ℝ) x < 1 ∧
    δ < (4 * Real.pi * σ) ^ n * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x} with hSdef
  -- `S` is open in the slice
  have hSo : IsOpen (((↑) : 𝓢.slice uu → R.flow.regularPart) ⁻¹' S) := by
    have hηc : Continuous (η (r : ℝ)) := (hcd.2.2 (r : ℝ) hr').2.2.2.1.continuous
    have hηs : Continuous fun w : 𝓢.slice uu => η (r : ℝ) w.val := hηc.comp continuous_subtype_val
    have hKc : Continuous fun w : 𝓢.slice uu => R.flow.regularPartHeatKernel ⟨t, γ s⟩
        ((w.val : R.flow.regularPart) : R.flow.SpaceTime) := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = uu := w.2
      refine ContinuousAt.comp (g := fun x : R.flow.SpaceTime =>
        R.flow.regularPartHeatKernel ⟨t, γ s⟩ x)
        (thm1560_continuousAt_kernel_regular hI' hIl _ w.val (by rw [hwt]; exact hsx)) ?_
      exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    have heq : ((↑) : 𝓢.slice uu → R.flow.regularPart) ⁻¹' S =
        {w | δ < (4 * Real.pi * σ) ^ n * R.flow.regularPartHeatKernel ⟨t, γ s⟩
          ((w.val : R.flow.regularPart) : R.flow.SpaceTime)} ∩ {w | 0 < η (r : ℝ) w.val} ∩
          {w | η (r : ℝ) w.val < 1} := by
      ext w
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = uu := w.2
      simp only [hSdef, mem_preimage, mem_ofPred_eq, mem_inter_iff, hwt]
      tauto
    rw [heq]
    exact ((isOpen_lt continuous_const (continuous_const.mul hKc)).inter
      (isOpen_lt continuous_const hηs)).inter (isOpen_lt hηs continuous_const)
  set Q : Set (R.flow.Slice ⟨_, hu⟩) := {y | ∃ hy : (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈
      R.flow.regularPart, 0 < η (r : ℝ) ⟨_, hy⟩ ∧ η (r : ℝ) ⟨_, hy⟩ < 1 ∧
      δ < (4 * Real.pi * σ) ^ n * R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩}
    with hQdef
  set ν := R.flow.kernel ⟨_, hu⟩ t hut (γ s) with hν
  change ν Q ≤ ENNReal.ofReal Kmax * 𝓢.sliceVolume uu S
  -- a regular chart through every point of `Q`
  have hch : ∀ y : Q, ∃ (c : R.flow.RegularChart) (h₂ : uu ∈ c.openTimes),
      (y : R.flow.Slice ⟨_, hu⟩) ∈ range (c.slice ⟨uu, h₂.1⟩) := by
    intro y
    obtain ⟨hy, -⟩ := y.2
    obtain ⟨c, hct, ⟨⟨p, q⟩, hpq⟩⟩ := hy
    have hq : (q : ℝ) = uu := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hpq
    have hqm : uu ∈ c.times := hq ▸ q.2
    refine ⟨c, ⟨hqm, hct⟩, p, ?_⟩
    have h := (c.eq_slice_of_toSpaceTime_eq (p := (p, q)) (t := ⟨uu, hqm⟩) (y := y.1) hpq).2
    exact h
  choose c h₂ hrange using hch
  -- `ν = K dg` on each chart slice
  have hbound : ∀ (y : Q) (Dset : Set (c y).Carrier), MeasurableSet[borel (c y).Carrier] Dset →
      ν ((c y).slice ⟨uu, (h₂ y).1⟩ '' Dset) ≤ ENNReal.ofReal Kmax *
        riemannianVolumeMeasure (𝓡 (c y).dim) (c y).Carrier ((c y).metric uu) Dset := by
    intro y Dset hD
    have hemb := (c y).measurableEmbedding_slice_of_leftAccumulation ⟨uu, (h₂ y).1⟩ hacc
    have e1 := comap_kernel_eq_withDensity_regularPartHeatKernel hI' hIl (c y)
      (⟨t, γ s⟩ : R.flow.SpaceTime) (h₂ y) hsx
    rw [hν, ← hemb.comap_apply]
    erw [e1]
    rw [withDensity_apply _ hD]
    calc ∫⁻ p in Dset, ENNReal.ofReal (R.flow.regularPartHeatKernel ⟨t, γ s⟩
          ((c y).toSpaceTime (p, ⟨uu, (h₂ y).1⟩)))
          ∂riemannianVolumeMeasure (𝓡 (c y).dim) (c y).Carrier ((c y).metric uu)
        ≤ ∫⁻ _ in Dset, ENNReal.ofReal Kmax
          ∂riemannianVolumeMeasure (𝓡 (c y).dim) (c y).Carrier ((c y).metric uu) :=
          setLIntegral_mono' hD fun p _ => ENNReal.ofReal_le_ofReal
            (hK ((c y).slice ⟨uu, (h₂ y).1⟩ p)
              ((c y).toSpacetimeChart_mem_regularPart (p, ⟨uu, h₂ y⟩)))
      _ = _ := setLIntegral_const _ _
  -- countably many chart ranges cover `Q`
  let O : Q → Set (R.flow.Slice ⟨_, hu⟩) := fun y => range ((c y).slice ⟨uu, (h₂ y).1⟩)
  have hO : ∀ y, IsOpen (O y) := fun y =>
    ((c y).isOpenEmbedding_slice_of_leftAccumulation ⟨uu, (h₂ y).1⟩ hacc).isOpen_range
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · rw [hQe, measure_empty]
    exact zero_le
  have hcovT : ∀ y ∈ Q, ∃ i ∈ T, (y : R.flow.Slice ⟨_, hu⟩) ∈ O i := by
    intro y hy
    have h : y ∈ ⋃ i ∈ T, O i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hrange ⟨y, hy⟩⟩
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 h
    exact ⟨i, hiT, hi⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hQne
    obtain ⟨i, hiT, -⟩ := hcovT y hy
    exact ⟨i, hiT⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  -- the measurable chart pieces
  let A : ∀ n, Set (c (f n)).Carrier := fun n =>
    {p | (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) ∈ S}
  have hemb := fun n =>
    (c (f n)).measurableEmbedding_slice_of_leftAccumulation ⟨uu, (h₂ (f n)).1⟩ hacc
  have hA : ∀ n, MeasurableSet[borel (c (f n)).Carrier] (A n) := by
    intro n
    let _ : MeasurableSpace (c (f n)).Carrier := borel _
    have _ : BorelSpace (c (f n)).Carrier := ⟨rfl⟩
    have hopenS : IsOpen {p : (c (f n)).Carrier |
        (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) ∈ S} :=
      hSo.preimage (𝓢.isOpenEmbedding_chartSliceMap (φ := (c (f n)).toRegularPartChart)
        (h₂ (f n))).continuous
    exact hopenS.measurableSet
  let Iₙ : ℕ → Set (R.flow.Slice ⟨_, hu⟩) := fun n =>
    (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ '' A n
  have hIm : ∀ n, MeasurableSet (Iₙ n) := fun n => (hemb n).measurableSet_image.2 (hA n)
  have hQsub : Q ⊆ ⋃ n, Iₙ n := by
    intro y hy
    obtain ⟨i, hiT, p, hp⟩ := hcovT y hy
    rw [hf] at hiT
    obtain ⟨n, rfl⟩ := hiT
    obtain ⟨hy', h0, h1, hδy⟩ := hy
    refine mem_iUnion.2 ⟨n, p, ?_, hp⟩
    have hw : (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) = ⟨_, hy'⟩ := by
      apply Subtype.ext
      change (⟨⟨uu, _⟩, (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ p⟩ : R.flow.SpaceTime) = _
      rw [hp]
    change (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) ∈ S
    rw [hw]
    exact ⟨rfl, h0, h1, hδy⟩
  -- disjointed images and their chart pieces
  let J := disjointed Iₙ
  have hJm : ∀ n, MeasurableSet (J n) := MeasurableSet.disjointed hIm
  have hJdisj : Pairwise (Function.onFun Disjoint J) := disjoint_disjointed Iₙ
  let D : ∀ n, Set (c (f n)).Carrier := fun n => (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ ⁻¹' J n
  have hDA : ∀ n, D n ⊆ A n := by
    intro n p hp
    obtain ⟨p', hp', he⟩ := disjointed_subset Iₙ n hp
    rwa [← (c (f n)).injective_slice ⟨uu, (h₂ (f n)).1⟩ he]
  have hDm : ∀ n, MeasurableSet[borel (c (f n)).Carrier] (D n) := fun n => by
    let _ : MeasurableSpace (c (f n)).Carrier := borel _
    exact (hemb n).measurable (hJm n)
  have hJD : ∀ n, J n = (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ '' D n := fun n =>
    (image_preimage_eq_of_subset ((disjointed_subset Iₙ n).trans (image_subset_range _ _))).symm
  have hJν : ∀ n, ν (J n) ≤ ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f n)).dim)
      (c (f n)).Carrier ((c (f n)).metric uu) (D n) := fun n => by
    rw [hJD n]
    exact hbound (f n) (D n) (hDm n)
  -- the pieces have disjoint images in `S`
  have hvol := tsum_chart_volume_le_sliceVolume_of_isOpen 𝓢 hSo
    (fun n => (c (f n)).toRegularPartChart) (fun n => ⟨c (f n), rfl⟩) (fun n => h₂ (f n)) D hDm
    (fun n => by
      rintro x ⟨p, hp, ht', rfl⟩
      exact hDA n hp)
    (fun n m hnm => by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨p, hp, ht', rfl⟩ ⟨p', hp', ht'', hx⟩
      have h3 : (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ p =
          (c (f m)).slice ⟨uu, (h₂ (f m)).1⟩ p' :=
        (thm1560_point_eq_of_mk_eq (i := ⟨uu, hu⟩) (congrArg Subtype.val hx)).symm
      have hp'' : (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ p ∈ J m := by
        rw [h3]
        exact hp'
      exact disjoint_left.1 (hJdisj hnm) hp hp'')
  calc ν Q ≤ ν (⋃ n, Iₙ n) := measure_mono hQsub
    _ = ν (⋃ n, J n) := by rw [iUnion_disjointed]
    _ = ∑' n, ν (J n) := measure_iUnion hJdisj hJm
    _ ≤ ∑' n, ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f n)).dim)
          (c (f n)).Carrier ((c (f n)).metric uu) (D n) := ENNReal.tsum_le_tsum hJν
    _ = ENNReal.ofReal Kmax * ∑' n, riemannianVolumeMeasure (𝓡 (c (f n)).dim)
          (c (f n)).Carrier ((c (f n)).metric uu) (D n) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal Kmax * 𝓢.sliceVolume uu S := by
        gcongr
        exact hvol

end RicciFlow.Bamler.Structure
