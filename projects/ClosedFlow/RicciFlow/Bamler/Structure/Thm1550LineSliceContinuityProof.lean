/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceDerivBoundChildren
import RicciFlow.Bamler.Structure.Thm1550LineSliceKernelWindowProof
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren
import RicciFlow.Bamler.Structure.Box211NashBasedCore

/-! # Theorem 15.50 (v): continuity of the slice integral along the line

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. This file proves child (a), `Thm1550LineSliceContinuityStatement`
(`Thm1550LineSliceDerivBoundChildren.lean`).

With `u = t - σ`, `ν_s = ν_{x_s; u}` and `Ψ(s, x) = H(K(x_s; x)) η_r(x)`,
`H(k) = (-log k - (n/2) log(4πσ)) ψ_δ((4πσ)^{n/2} k)`, the slice integral is
`S_r(s) = ∫ Ψ(s, (u, y)) dν_s(y)`. Write
`S_r(s) - S_r(s₀) = ∫ (Ψ_s - Ψ_{s₀}) dν_s + (∫ Ψ_{s₀} dν_s - ∫ Ψ_{s₀} dν_{s₀})`.

* `Ψ_s ≠ 0` forces `η_r > 0` and `(4πσ)^{n/2} K > δ`, so (kernel window,
  `thm1550LineSliceKernelWindow`) the point lies in `P*(x₀; A, -Tm)`, hence ((b5) of
  `Thm1560IsLimitCutoff`) in one compact set `Kset ⊆ ℛ_u` of space-time. `Ψ` is continuous on
  `[α, β] × Kset` (joint continuity of `K`), so the first term is uniformly small
  (`IsCompact.mem_uniformity_of_prod`).
* `Ψ_{s₀}` is bounded and Borel on the slice, so `z ↦ ∫ Ψ_{s₀} dν_{z; u}` is continuous at the
  positive time gap `σ` (Gaussian regularization, `continuous_heat_of_unitInterval`); compose
  with the continuous `γ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Continuity of a moving integral with compactly supported moving integrand.** If
`Ψ` is continuous on `U × K` with `K` compact, `Ψ s (ι y) = 0` off `ι⁻¹ K`, the integrands are
integrable and `s ↦ ∫ Ψ s₀ ∘ ι dν_s` is continuous within `U` at `s₀`, then so is
`s ↦ ∫ Ψ s ∘ ι dν_s`. -/
theorem thm1550_continuousWithinAt_integral_of_compact {X T : Type*} [MeasurableSpace X]
    [TopologicalSpace T] (ν : ℝ → Measure X) [∀ s, IsProbabilityMeasure (ν s)] (ι : X → T)
    {K : Set T} (hK : IsCompact K) (Ψ : ℝ → T → ℝ) {U : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ U)
    (hΨ : ContinuousOn (Function.uncurry Ψ) (U ×ˢ K))
    (hzero : ∀ s ∈ U, ∀ y, ι y ∉ K → Ψ s (ι y) = 0)
    (hint : ∀ s' ∈ U, ∀ s, Integrable (fun y => Ψ s' (ι y)) (ν s))
    (hcont : ContinuousWithinAt (fun s => ∫ y, Ψ s₀ (ι y) ∂ν s) U s₀) :
    ContinuousWithinAt (fun s => ∫ y, Ψ s (ι y) ∂ν s) U s₀ := by
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod hΨ hs₀
    (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [hv, self_mem_nhdsWithin,
    Metric.continuousWithinAt_iff'.1 hcont _ (half_pos hε)] with s hsv hsU hs2
  have h1 : ‖∫ y, (Ψ s (ι y) - Ψ s₀ (ι y)) ∂ν s‖ ≤ ε / 2 := by
    have h := norm_integral_le_of_norm_le_const (μ := ν s) (C := ε / 2)
      (f := fun y => Ψ s (ι y) - Ψ s₀ (ι y)) (Eventually.of_forall fun y => by
        by_cases hy : ι y ∈ K
        · have h' := hvK s hsv (ι y) hy
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact h'.le
        · rw [hzero s hsU y hy, hzero s₀ hs₀ y hy, sub_self, norm_zero]
          linarith)
    simpa using h
  rw [integral_sub (hint s hsU s) (hint s₀ hs₀ s), Real.norm_eq_abs] at h1
  rw [Real.dist_eq] at hs2 ⊢
  have h3 := abs_sub_le (∫ y, Ψ s (ι y) ∂ν s) (∫ y, Ψ s₀ (ι y) ∂ν s)
    (∫ y, Ψ s₀ (ι y) ∂ν s₀)
  linarith

/-- **Joint continuity of `K`** at `(x₀, y)` with `y ∈ ℛ` before `𝔱(x₀)` (journal
Theorem 9.12(f), both local-dimension cases). -/
theorem thm1550_continuousAt_kernel_pair {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x₀ : F.SpaceTime)
    (y : F.regularPart) (hlt : (((y : F.SpaceTime).time : ℝ)) < x₀.time) :
    ContinuousAt (fun z : F.SpaceTime × F.SpaceTime => F.regularPartHeatKernel z.1 z.2)
      (x₀, (y : F.SpaceTime)) := by
  obtain ⟨φ, hφt, hφr⟩ := y.2
  rcases Nat.eq_zero_or_pos φ.dim with h0 | hpos
  · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨φ, h0, hφt, hφr⟩ hlt
  · exact continuousAt_regularPartHeatKernel hI hIl hpos ⟨φ, rfl, hφt, hφr⟩ hlt

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (a) of the slice-derivative bound: the slice integral is continuous along the line**
(`Thm1550LineSliceContinuityStatement`). -/
theorem thm1550LineSliceContinuity {k : ℕ} :
    Thm1550LineSliceContinuityStatement.{u} E k := by
  classical
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ r hr σ hσ
  obtain ⟨x₀, hx₀t, A, Tm, hbase, Kmax, hwin⟩ := thm1550LineSliceKernelWindow.{u} (E := E) Y Z y
    hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI'
    hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa δ hδ
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hσ0 : 0 < σ := lt_of_lt_of_le (half_pos hτ) hσ.1
  have hIic : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => by
    rw [hI0]
    exact hx
  have hu : (t : ℝ) - σ ∈ R.times := hIic _ (by linarith)
  have hut : (t : ℝ) - σ ≤ t := by linarith
  have hult : (⟨(t : ℝ) - σ, hu⟩ : R.times) < t := Subtype.coe_lt_coe.1 (by
    change (t : ℝ) - σ < t
    linarith)
  have hηc : Continuous (η (r : ℝ)) := (hcd.2.2 (r : ℝ) hr').2.2.2.1.continuous
  have hη01 := (hcd.2.2 (r : ℝ) hr').1
  set c' : ℝ := (4 * Real.pi * σ) ^ ((Module.finrank ℝ E : ℝ) / 2) with hc'def
  have hc' : 0 < c' := Real.rpow_pos_of_pos (by positivity) _
  set H : ℝ → ℝ := fun x => (-Real.log x - (Module.finrank ℝ E : ℝ) / 2 *
    Real.log (4 * Real.pi * σ)) * elc1550LevelCut δ (c' * x) with hHdef
  set w := elc1550CutWeight R.flow (η (r : ℝ)) with hwdef
  set ι : R.flow.Slice ⟨_, hu⟩ → R.flow.SpaceTime := fun y => ⟨⟨_, hu⟩, y⟩ with hιdef
  set Ψ : ℝ → R.flow.SpaceTime → ℝ := fun s x =>
    H (R.flow.regularPartHeatKernel ⟨t, γ s⟩ x) * w x with hΨdef
  set ν : ℝ → Measure (R.flow.Slice ⟨_, hu⟩) := fun s => R.flow.kernel ⟨_, hu⟩ t hut (γ s)
    with hνdef
  have hwreg : ∀ x : R.flow.SpaceTime, x ∉ R.flow.regularPart → w x = 0 := fun x hx => by
    simp only [hwdef, elc1550CutWeight, dite_eq_right hx]
  have hwη : ∀ x (hx : x ∈ R.flow.regularPart), w x = η (r : ℝ) ⟨x, hx⟩ := fun x hx => by
    simp only [hwdef, elc1550CutWeight, dite_eq_left hx]
  -- the slice integral as a full integral
  have hSeq : ∀ s, elc1550TruncSlice R.flow (Module.finrank ℝ E) w δ ⟨t, γ s⟩ σ =
      ∫ y, Ψ s (ι y) ∂ν s := by
    intro s
    rw [elc1550TruncSlice, dite_eq_left ⟨hσ0, hu⟩]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    exact mul_eq_zero_of_right _ (hwreg _ hy)
  -- one compact set carrying every integrand
  have hwin' : ∀ s ∈ Icc α β, ∀ x : R.flow.regularPart,
      ((x : R.flow.SpaceTime).time : ℝ) = (t : ℝ) - σ →
      R.flow.regularPartHeatKernel ⟨t, γ s⟩ x ≤ Kmax ∧
      (δ < c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x →
        (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase) := by
    intro s hs x hx
    have h := hwin s hs x (by rw [hx]; linarith [hσ.2]) (by rw [hx]; linarith [hσ.1])
    rw [hx, sub_sub_cancel] at h
    exact h
  obtain ⟨Kset, hKc, hKreg, hKtime, hKcap⟩ : ∃ Kset : Set R.flow.SpaceTime, IsCompact Kset ∧
      Kset ⊆ R.flow.regularPart ∧ (∀ x ∈ Kset, ((x.time : ℝ)) = (t : ℝ) - σ) ∧
      ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) = (t : ℝ) - σ →
        0 < η (r : ℝ) x →
        (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        (x : R.flow.SpaceTime) ∈ Kset := by
    by_cases hb : (x₀.time : ℝ) - (Tm : ℝ) ≤ (t : ℝ) - σ
    · obtain ⟨Kc, hKc, -, hsub⟩ := (hcd.2.2 (r : ℝ) hr').2.2.2.2.1 x₀ hx₀t A Tm hbase
        ((t : ℝ) - σ) hb (by linarith)
      have hcv : Continuous fun q : (thm1560Spacetime R.flow hI' hIn' hcompat').slice
          ((t : ℝ) - σ) => ((q.val : R.flow.regularPart) : R.flow.SpaceTime) :=
        continuous_subtype_val.comp continuous_subtype_val
      refine ⟨(fun q => ((q.val : R.flow.regularPart) : R.flow.SpaceTime)) '' Kc,
        hKc.image hcv, ?_, ?_, ?_⟩
      · rintro _ ⟨q, -, rfl⟩
        exact q.val.2
      · rintro _ ⟨q, -, rfl⟩
        exact q.2
      · intro x hx hη hP
        exact ⟨⟨x, hx⟩, hsub ⟨hη, hP⟩, rfl⟩
    · refine ⟨∅, isCompact_empty, empty_subset _, fun x hx => hx.elim, fun x hx _ hP => ?_⟩
      have h1 : (x₀.time : ℝ) - (Tm : ℝ) ≤ ((x : R.flow.SpaceTime).time : ℝ) := hP.1
      rw [hx] at h1
      exact absurd h1 hb
  -- the profile `H` is continuous and bounded on `[0, Kmax]`
  have hLc : Continuous fun x : ℝ => elc1550LevelCut δ (c' * x) := by
    unfold elc1550LevelCut
    exact Real.smoothTransition.continuous.comp
      ((((by fun_prop : Continuous fun x : ℝ => c' * x)).sub continuous_const).div_const δ)
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases le_or_gt x 0 with hx | hx
    · have hev : H =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : ℝ => c' * x)
          continuous_const).mem_nhds (show c' * x < δ by nlinarith)] with x' hx'
        have hx'' : c' * x' < δ := hx'
        refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact continuousAt_const.congr hev.symm
    · exact ((Real.continuousAt_log hx.ne').neg.sub continuousAt_const).mul hLc.continuousAt
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Kmax)).exists_bound_of_continuousOn
    hHc.continuousOn
  set B : ℝ := max B₀ 0 + 1 with hBdef
  have hB : 0 < B := by
    have := le_max_right B₀ 0
    linarith
  have hΨb : ∀ s ∈ Icc α β, ∀ y, |Ψ s (ι y)| ≤ B := by
    intro s hs y
    by_cases hy : ι y ∈ R.flow.regularPart
    · have hK0 : 0 ≤ R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y) :=
        regularPartHeatKernel_nonneg hI' hIl hy (by change (t : ℝ) - σ < t; linarith)
      have hK1 := (hwin' s hs ⟨ι y, hy⟩ rfl).1
      have hH : |H (R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y))| ≤ B₀ := by
        simpa [Real.norm_eq_abs] using hB₀ _ ⟨hK0, hK1⟩
      have hw1 : |w (ι y)| ≤ 1 := by
        rw [hwη _ hy, abs_of_nonneg (hη01 _).1]
        exact (hη01 _).2
      calc |Ψ s (ι y)| = |H (R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y))| * |w (ι y)| :=
            abs_mul _ _
        _ ≤ |H (R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y))| :=
            mul_le_of_le_one_right (abs_nonneg _) hw1
        _ ≤ B := by linarith [le_max_left B₀ 0]
    · change |H _ * w (ι y)| ≤ B
      rw [hwreg _ hy, mul_zero, abs_zero]
      exact hB.le
  -- vanishing off the compact set
  have hsupp : ∀ s ∈ Icc α β, ∀ y, ι y ∉ Kset → Ψ s (ι y) = 0 := by
    intro s hs y hyK
    by_contra hne
    have hw : w (ι y) ≠ 0 := right_ne_zero_of_mul hne
    have hyR : ι y ∈ R.flow.regularPart := by
      by_contra h
      exact hw (hwreg _ h)
    have hηpos : 0 < η (r : ℝ) ⟨ι y, hyR⟩ :=
      lt_of_le_of_ne (hη01 _).1 fun h => hw ((hwη _ hyR).trans h.symm)
    have hH : H (R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y)) ≠ 0 := left_ne_zero_of_mul hne
    have hψ : elc1550LevelCut δ (c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y)) ≠ 0 :=
      right_ne_zero_of_mul hH
    have hδK : δ < c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y) := by
      by_contra h
      push Not at h
      exact hψ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    have hP := (hwin' s hs ⟨ι y, hyR⟩ rfl).2 hδK
    exact hyK (hKcap ⟨ι y, hyR⟩ rfl hηpos hP)
  -- measurability, integrability, and the heat-regularized continuity
  have hιc : Continuous ι := continuous_sliceInclusion R.flow ⟨_, hu⟩
    (isLeftAccumulationTime_of_leftOpen hI' hIl hu)
  have hRo : IsOpen (regularSlice R.flow ⟨_, hu⟩) := isOpen_regularSlice hI' hIl ⟨_, hu⟩
  have hwc : ContinuousOn w R.flow.regularPart := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.flow.regularPart.domRestrict w = η (r : ℝ) := funext fun x => hwη x x.2
    rw [he]
    exact hηc
  have hmeas : ∀ s, Measurable fun y => Ψ s (ι y) := by
    intro s
    have hcon : ContinuousOn (fun y => Ψ s (ι y)) (regularSlice R.flow ⟨_, hu⟩) := by
      intro y hy
      have hK : ContinuousAt (fun y => R.flow.regularPartHeatKernel ⟨t, γ s⟩ (ι y)) y :=
        ContinuousAt.comp (f := ι) (thm1560_continuousAt_kernel_regular hI' hIl _ ⟨ι y, hy⟩
          (by change (t : ℝ) - σ < t; linarith)) hιc.continuousAt
      exact ((hHc.continuousAt.comp hK).continuousWithinAt).mul
        ((hwc.comp hιc.continuousOn fun y hy => hy) y hy)
    have heq : (fun y => Ψ s (ι y)) =
        (regularSlice R.flow ⟨_, hu⟩).piecewise (fun y => Ψ s (ι y)) 0 := by
      funext y
      by_cases hy : y ∈ regularSlice R.flow ⟨_, hu⟩
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply]
        exact mul_eq_zero_of_right _ (hwreg _ hy)
    rw [heq]
    exact hcon.measurable_piecewise continuousOn_const hRo.measurableSet
  have hint : ∀ s' ∈ Icc α β, ∀ (μ : Measure (R.flow.Slice ⟨_, hu⟩)) [IsFiniteMeasure μ],
      Integrable (fun y => Ψ s' (ι y)) μ := by
    intro s' hs' μ _
    exact (integrable_const B).mono' (hmeas s').aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hΨb s' hs' y)
  have hheat : ∀ s' ∈ Icc α β, Continuous fun z : R.flow.Slice t =>
      ∫ y, Ψ s' (ι y) ∂(R.flow.kernel ⟨_, hu⟩ t hut z) := by
    intro s' hs'
    have hc := continuous_heat_of_unitInterval R.flow ⟨_, hu⟩ t hult
      (fun y => (Ψ s' (ι y) + B) / (2 * B)) (((hmeas s').add_const B).div_const _)
      (fun y => by
        have h := abs_le.1 (hΨb s' hs' y)
        exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2
          (by linarith)⟩)
    have heq : (fun z : R.flow.Slice t => ∫ y, Ψ s' (ι y) ∂(R.flow.kernel ⟨_, hu⟩ t hut z)) =
        fun z => 2 * B * (∫ y, (Ψ s' (ι y) + B) / (2 * B) ∂(R.flow.kernel ⟨_, hu⟩ t hult.le z))
          - B := by
      funext z
      rw [integral_div, integral_add (hint s' hs' _) (integrable_const B), integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      field_simp
      ring
    rw [heq]
    exact (continuous_const.mul hc).sub continuous_const
  -- joint continuity on `[α, β] × Kset`
  have hγc : ContinuousOn γ (Icc α β) := hLip.continuousOn
  have hjt : Continuous fun z : R.flow.Slice t => (⟨t, z⟩ : R.flow.SpaceTime) :=
    continuous_sliceInclusion R.flow t (isLeftAccumulationTime_of_leftOpen hI' hIl t.2)
  have hΨc : ContinuousOn (Function.uncurry Ψ) (Icc α β ×ˢ Kset) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hKj := thm1550_continuousAt_kernel_pair hI' hIl (⟨t, γ s⟩ : R.flow.SpaceTime)
      ⟨x, hKreg hx⟩ (by
        have := hKtime x hx
        change ((x.time : ℝ)) < t
        linarith)
    have hpair : ContinuousWithinAt (fun q : ℝ × R.flow.SpaceTime =>
        ((⟨t, γ q.1⟩ : R.flow.SpaceTime), q.2)) (Icc α β ×ˢ Kset) (s, x) :=
      (hjt.continuousAt.comp_continuousWithinAt
        ((hγc s hs).comp continuousWithinAt_fst fun q hq => hq.1)).prodMk
        continuousWithinAt_snd
    have hK2 := ContinuousAt.comp_continuousWithinAt (x := (s, x))
      (f := fun q : ℝ × R.flow.SpaceTime => ((⟨t, γ q.1⟩ : R.flow.SpaceTime), q.2)) hKj hpair
    have hw2 : ContinuousWithinAt (fun q : ℝ × R.flow.SpaceTime => w q.2)
        (Icc α β ×ˢ Kset) (s, x) :=
      ContinuousWithinAt.comp (g := w) (f := Prod.snd) ((hwc.mono hKreg) x hx)
        continuousWithinAt_snd fun q (hq : q ∈ Icc α β ×ˢ Kset) => hq.2
    exact (hHc.continuousAt.comp_continuousWithinAt hK2).mul hw2
  refine ContinuousOn.congr (f := fun s => ∫ y, Ψ s (ι y) ∂ν s) ?_ fun s _ => hSeq s
  intro s₀ hs₀
  have hprob : ∀ s, IsProbabilityMeasure (ν s) := fun s => inferInstance
  refine thm1550_continuousWithinAt_integral_of_compact ν ι hKc Ψ hs₀ hΨc hsupp
    (fun s' hs' s => hint s' hs' (ν s)) ?_
  exact (hheat s₀ hs₀).comp_continuousOn hγc s₀ hs₀

end RicciFlow.Bamler.Structure
