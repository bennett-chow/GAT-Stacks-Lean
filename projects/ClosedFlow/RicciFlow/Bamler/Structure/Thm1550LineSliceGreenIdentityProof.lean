/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenIdentityChildren

/-! # Theorem 15.50 (v): the slice Green identity over generic children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. This file proves `Thm1550LineSliceGreenIdentityStatement`
(`Thm1550LineSliceGreenBoundChildren.lean`) over the three generic children of
`Thm1550LineSliceGreenIdentityChildren.lean` (`thm1550LineSliceGreenIdentity_of_children`).

With `u = t - σ`, `x_s = (t, γ s)`, `K = K(x_s; ·)`, `H(k) = h(k) k`, `w = η_r` (extended by `0`)
and `Φ = w H(K)`, at every `y` of the slice, read in the chart chosen by `thm1550LinePairing`:
`H'(K)/K ∂_s K w = h(K) ⟨∇w, ∇y∞_l⟩ - ⟨∇Φ, ∇y∞_l⟩ / K` (`Elc1550KernelLineDeriv`,
`thm1550_lineSliceGreen_pointwise`; both sides `0` off `ℛ`). The last term integrates to `0`
against `ν_{x_s;u}` (child (G), with `Kset` from the kernel window and (b5), `ε = δ / c'`), and
`h(K) ⟨∇w, ∇y∞_l⟩` is integrable: bounded (`|h(K)| ≤ B₀` on `[0, Kmax]`, the pairing bounded on
`Kset` by child (P)) and supported in `Kset` (`∇w = 0` where `w = 0`, a minimum).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The profile `h` is continuous (`h = 0` on `(-∞, δ / c']`). -/
theorem thm1550_continuous_lineSliceProfile {n : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    Continuous fun k => thm1550LineSliceProfile n δ σ k := by
  set c' : ℝ := (4 * Real.pi * σ) ^ ((n : ℝ) / 2) with hc'def
  have hc' : 0 < c' := Real.rpow_pos_of_pos (by positivity) _
  have hLc : Continuous fun x : ℝ => elc1550LevelCut δ (c' * x) := by
    unfold elc1550LevelCut
    exact Real.smoothTransition.continuous.comp
      ((((by fun_prop : Continuous fun x : ℝ => c' * x)).sub continuous_const).div_const δ)
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases le_or_gt x 0 with hx | hx
  · have hev : (fun k => thm1550LineSliceProfile n δ σ k) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : ℝ => c' * x)
        continuous_const).mem_nhds (show c' * x < δ by nlinarith)] with x' hx'
      exact thm1550_lineSliceProfile_eq_zero hδ (le_of_lt hx')
    exact continuousAt_const.congr hev.symm
  · unfold thm1550LineSliceProfile
    exact ((Real.continuousAt_log hx.ne').neg.sub continuousAt_const).mul hLc.continuousAt

/-- The chart-read pairing vanishes off the regular part. -/
theorem thm1550_linePairing_of_not_mem {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    {f g : F.SpaceTime → ℝ} {s : ℝ} {z : F.SpaceTime} (hz : z ∉ F.regularPart) :
    thm1550LinePairing F a f g s z = 0 := by
  unfold thm1550LinePairing
  split_ifs with h
  · obtain ⟨c, hc, p, hsl, heq⟩ := h
    exact absurd (heq ▸ (hsl p).1) hz
  · rfl

/-- **The slice Green identity over the generic children (G), (P), (S)**
(`Thm1550LineSliceGreenIdentityStatement`). -/
theorem thm1550LineSliceGreenIdentity_of_children (k : ℕ)
    (hG : Thm1550SliceGreenZeroStatement.{u})
    (hP : Thm1550SlicePairingContinuousStatement.{u})
    (hSm : Thm1550CutWeightChartSmoothStatement.{u}) :
    Thm1550LineSliceGreenIdentityStatement.{u} E k := by
  classical
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ r hr σ hσ s hs hu hut
  obtain ⟨x₀, hx₀t, A, Tm, hbase, Kmax, hwin⟩ := thm1550LineSliceKernelWindow.{u} (E := E) Y Z y
    hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI'
    hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa δ hδ
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hσ0 : 0 < σ := lt_of_lt_of_le (half_pos hτ) hσ.1
  have hsI : s ∈ Icc α β := Ioo_subset_Icc_self hs
  have hut' : (t : ℝ) - σ < t := by linarith
  have hau : a < (t : ℝ) - σ := by linarith [hσ.2]
  have hu0 : (t : ℝ) - σ < 0 := by linarith
  set c' : ℝ := (4 * Real.pi * σ) ^ ((Module.finrank ℝ E : ℝ) / 2) with hc'def
  have hc' : 0 < c' := Real.rpow_pos_of_pos (by positivity) _
  set w := elc1550CutWeight R.flow (η (r : ℝ)) with hwdef
  set Φ : R.flow.SpaceTime → ℝ := fun z =>
    w z * (thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
      (R.flow.regularPartHeatKernel ⟨t, γ s⟩ z) * R.flow.regularPartHeatKernel ⟨t, γ s⟩ z)
    with hΦdef
  have hη01 := (hcd.2.2 (r : ℝ) hr').1
  have hwreg : ∀ x : R.flow.SpaceTime, x ∉ R.flow.regularPart → w x = 0 := fun x hx => by
    simp only [hwdef, elc1550CutWeight, dite_eq_right hx]
  have hwη : ∀ x (hx : x ∈ R.flow.regularPart), w x = η (r : ℝ) ⟨x, hx⟩ := fun x hx => by
    simp only [hwdef, elc1550CutWeight, dite_eq_left hx]
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    by_cases hx : x ∈ R.flow.regularPart
    · rw [hwη x hx]
      exact (hη01 _).1
    · rw [hwreg x hx]
  -- the kernel window at the lag `σ`
  have hwin' : ∀ x : R.flow.regularPart,
      ((x : R.flow.SpaceTime).time : ℝ) = (t : ℝ) - σ →
      R.flow.regularPartHeatKernel ⟨t, γ s⟩ x ≤ Kmax ∧
      (δ < c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x →
        (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase) := by
    intro x hx
    have h := hwin s hsI x (by rw [hx]; linarith [hσ.2]) (by rw [hx]; linarith [hσ.1])
    rw [hx, sub_sub_cancel] at h
    exact h
  -- one compact set carrying the support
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
  -- membership of a point with `η_r > 0` and `c' K > δ` in `Kset`
  have hinK : ∀ y : R.flow.Slice ⟨_, hu⟩, w ⟨⟨_, hu⟩, y⟩ ≠ 0 →
      δ < c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ →
      (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ Kset := by
    intro y hw hδK
    have hyR : (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
      by_contra h
      exact hw (hwreg _ h)
    have hηpos : 0 < η (r : ℝ) ⟨_, hyR⟩ :=
      lt_of_le_of_ne (hη01 _).1 fun h => hw ((hwη _ hyR).trans h.symm)
    exact hKcap ⟨_, hyR⟩ rfl hηpos ((hwin' ⟨_, hyR⟩ rfl).2 hδK)
  have hprof0 : ∀ y : R.flow.Slice ⟨_, hu⟩,
      thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
        (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) ≠ 0 →
      δ < c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ := by
    intro y hne
    by_contra h
    exact hne (thm1550_lineSliceProfile_eq_zero hδ (not_lt.1 h))
  -- chart slices at time `u` lie in `ℛ_{(a,0)}`
  have hregc : ∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes) (q : c.Carrier),
      c.toSpaceTime (q, ⟨_, hc.1⟩) ∈ thm1550Reg R.flow a := fun c hc q =>
    ⟨c.isRegularPoint (q, ⟨_, hc.1⟩) hc.2, hau, hu0⟩
  -- smoothness on chart slices
  have hwsm : ∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes),
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => w (c.toSpaceTime (q, ⟨_, hc.1⟩))) :=
    fun c hc => hSm R.flow hI' hIn' hcompat' _ _ _ (hcd.2.2 (r : ℝ) hr').2.2.2.1 c _ hc
  have hKsm : ∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes),
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
        (fun q => R.flow.regularPartHeatKernel ⟨t, γ s⟩ (c.toSpaceTime (q, ⟨_, hc.1⟩))) :=
    fun c hc => thm1550_contMDiff_kernel_slice hI' hIl c _ hc hut'
  have hΦsm : ∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes),
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Φ (c.toSpaceTime (q, ⟨_, hc.1⟩))) :=
    fun c hc => (hwsm c hc).mul
      ((thm1550_contDiff_lineSliceProfile_mul hδ hσ0).comp_contMDiff (hKsm c hc))
  have hYsm : ∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes),
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf l (c.toSpaceTime (q, ⟨_, hc.1⟩))) :=
    fun c hc => (hconv.2 c _ hc.1 (hregc c hc)).1 l
  -- child (G) for `Φ` and `y∞_l`
  have hGz := hG R.flow hI' hIl hcompat' a ⟨t, γ s⟩ ⟨_, hu⟩ hut hut' hau hu0 Φ (yinf l) Kset
    (δ / c') hKc hKreg (div_pos hδ hc')
    (fun y hy => by
      by_contra hne
      have hw : w ⟨⟨_, hu⟩, y⟩ ≠ 0 := left_ne_zero_of_mul hne
      have hpr := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
      exact hy (hinK y hw (hprof0 y hpr)))
    (fun y hy => by
      have hlt : c' * R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ ≤ δ := by
        rw [lt_div_iff₀ hc'] at hy
        linarith
      change w _ * (_ * _) = 0
      rw [thm1550_lineSliceProfile_eq_zero hδ hlt, zero_mul, mul_zero])
    (fun c hc => ⟨hΦsm c hc, hYsm c hc, fun p => hhess c _ hc.1 (hregc c hc) l p⟩)
  -- the pointwise identity
  have hpt : ∀ y : R.flow.Slice ⟨_, hu⟩,
      deriv (fun x => thm1550LineSliceProfile (Module.finrank ℝ E) δ σ x * x)
            (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) /
            R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ *
          deriv (fun s' => R.flow.regularPartHeatKernel ⟨t, γ s'⟩ ⟨⟨_, hu⟩, y⟩) s *
          w ⟨⟨_, hu⟩, y⟩ =
        thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
            (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
          thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩ -
        thm1550LinePairing R.flow a Φ (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩ /
          R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ := by
    intro y
    by_cases hx : ∃ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes) (_p : c.Carrier),
        (∀ q, c.toSpaceTime (q, ⟨(t : ℝ) - σ, hc.1⟩) ∈ thm1550Reg R.flow a) ∧
          c.toSpaceTime (_p, ⟨(t : ℝ) - σ, hc.1⟩) = ⟨⟨_, hu⟩, y⟩
    · have key : ∀ (c : R.flow.RegularChart) (hc : (t : ℝ) - σ ∈ c.openTimes) (p : c.Carrier),
          (∀ q, c.toSpaceTime (q, ⟨(t : ℝ) - σ, hc.1⟩) ∈ thm1550Reg R.flow a) →
          c.toSpaceTime (p, ⟨(t : ℝ) - σ, hc.1⟩) = ⟨⟨_, hu⟩, y⟩ →
          deriv (fun x => thm1550LineSliceProfile (Module.finrank ℝ E) δ σ x * x)
                (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) /
                R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ *
              deriv (fun s' => R.flow.regularPartHeatKernel ⟨t, γ s'⟩ ⟨⟨_, hu⟩, y⟩) s *
              w ⟨⟨_, hu⟩, y⟩ =
            thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
                (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
              (c.metric ((t : ℝ) - σ)).inner p
                (gradientFun (c.metric ((t : ℝ) - σ))
                  (fun q => w (c.toSpaceTime (q, ⟨(t : ℝ) - σ, hc.1⟩))) p)
                (gradientFun (c.metric ((t : ℝ) - σ))
                  (fun q => yinf l (c.toSpaceTime (q, ⟨(t : ℝ) - σ, hc.1⟩))) p) -
            (c.metric ((t : ℝ) - σ)).inner p
                (gradientFun (c.metric ((t : ℝ) - σ))
                  (fun q => Φ (c.toSpaceTime (q, ⟨(t : ℝ) - σ, hc.1⟩))) p)
                (gradientFun (c.metric ((t : ℝ) - σ))
                  (fun q => yinf l (c.toSpaceTime (q, ⟨(t : ℝ) - σ, hc.1⟩))) p) /
              R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ := by
        intro c hc p hsl heq
        have hd := hder c ((t : ℝ) - σ) hc.1 hut' hsl p s hs
        rw [← heq, hd.deriv]
        exact thm1550_lineSliceGreen_pointwise hδ hσ0 _ _ _ _ _
          (((hwsm c hc) p).mdifferentiableAt (by simp))
          (((hKsm c hc) p).mdifferentiableAt (by simp))
      simp only [thm1550LinePairing, dite_eq_left hx]
      exact key hx.choose hx.choose_spec.choose hx.choose_spec.choose_spec.choose
        hx.choose_spec.choose_spec.choose_spec.1 hx.choose_spec.choose_spec.choose_spec.2
    · have hnr : (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∉ R.flow.regularPart := by
        rintro ⟨c, hct, ⟨q, τ'⟩, hq⟩
        have hτ' : (τ' : ℝ) = (t : ℝ) - σ :=
          congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq
        have hc : (t : ℝ) - σ ∈ c.openTimes := ⟨by rw [← hτ']; exact τ'.2, hct⟩
        refine hx ⟨c, hc, q, fun q' => hregc c hc q', ?_⟩
        rw [← hq]
        congr 2
        exact Subtype.ext hτ'.symm
      rw [hwreg _ hnr, thm1550_linePairing_of_not_mem hnr, thm1550_linePairing_of_not_mem hnr]
      simp
  -- the right-hand integrand: support, bound, measurability
  have hιc : Continuous fun y : R.flow.Slice ⟨_, hu⟩ => (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) :=
    continuous_sliceInclusion R.flow ⟨_, hu⟩ (isLeftAccumulationTime_of_leftOpen hI' hIl hu)
  have hRo : IsOpen (regularSlice R.flow ⟨_, hu⟩) := isOpen_regularSlice hI' hIl ⟨_, hu⟩
  have hPc := hP R.flow hI' hIl hcompat' a ⟨_, hu⟩ hau hu0 w (yinf l)
    (fun c hc => ⟨hwsm c hc, hYsm c hc⟩)
  have hKS : Kset ⊆ {z | z ∈ R.flow.regularPart ∧ (z.time : ℝ) = (t : ℝ) - σ} :=
    fun z hz => ⟨hKreg hz, hKtime z hz⟩
  obtain ⟨P, hPb⟩ := hKc.exists_bound_of_continuousOn (hPc.mono hKS)
  have hpc := thm1550_continuous_lineSliceProfile (n := Module.finrank ℝ E) hδ hσ0
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Kmax)).exists_bound_of_continuousOn
    hpc.continuousOn
  have hpw : ∀ y : R.flow.Slice ⟨_, hu⟩, w ⟨⟨_, hu⟩, y⟩ = 0 →
      thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩ = 0 := by
    intro y hw
    unfold thm1550LinePairing
    split_ifs with hx
    · have heq := hx.choose_spec.choose_spec.choose_spec.2
      have hmin : IsLocalMin (fun q => w (hx.choose.toSpaceTime
          (q, ⟨(t : ℝ) - σ, hx.choose_spec.choose.1⟩))) hx.choose_spec.choose_spec.choose :=
        Eventually.of_forall fun q => by
          dsimp only
          rw [heq, hw]
          exact hw0 _
      rw [gradientFun_eq_zero_of_isLocalMin _ hmin
        (((hwsm _ hx.choose_spec.choose) _).mdifferentiableAt (by simp))]
      simp
    · rfl
  have hRb : ∀ y : R.flow.Slice ⟨_, hu⟩,
      ‖thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
            (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
          thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩‖ ≤
        max B₀ 0 * max P 0 := by
    intro y
    rcases eq_or_ne (thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
          (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
        thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩) 0 with h0 | hne
    · rw [h0, norm_zero]
      positivity
    · have hpr := left_ne_zero_of_mul hne
      have hwne : w ⟨⟨_, hu⟩, y⟩ ≠ 0 := fun h => right_ne_zero_of_mul hne (hpw y h)
      have hyR : (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
        by_contra h
        exact hwne (hwreg _ h)
      have hzK := hinK y hwne (hprof0 y hpr)
      have hK0 : 0 ≤ R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ :=
        regularPartHeatKernel_nonneg hI' hIl hyR (by change (t : ℝ) - σ < t; linarith)
      have hK1 := (hwin' ⟨_, hyR⟩ rfl).1
      rw [norm_mul]
      exact mul_le_mul ((hB₀ _ ⟨hK0, hK1⟩).trans (le_max_left _ _))
        ((hPb _ hzK).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hRm : Measurable fun y : R.flow.Slice ⟨_, hu⟩ =>
      thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
          (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
        thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩ := by
    have hcon : ContinuousOn (fun y : R.flow.Slice ⟨_, hu⟩ =>
        thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
            (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
          thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩)
        (regularSlice R.flow ⟨_, hu⟩) := by
      intro y hy
      have hK : ContinuousAt (fun y : R.flow.Slice ⟨_, hu⟩ =>
          R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) y :=
        ContinuousAt.comp (f := fun y : R.flow.Slice ⟨_, hu⟩ =>
            (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime))
          (thm1560_continuousAt_kernel_regular hI' hIl _ ⟨_, hy⟩
            (by change (t : ℝ) - σ < t; linarith)) hιc.continuousAt
      have hpcw : ContinuousWithinAt (fun y : R.flow.Slice ⟨_, hu⟩ =>
          thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩)
          (regularSlice R.flow ⟨_, hu⟩) y :=
        (hPc _ ⟨hy, rfl⟩).comp hιc.continuousWithinAt fun y hy => ⟨hy, rfl⟩
      exact ((hpc.continuousAt.comp hK).continuousWithinAt).mul hpcw
    have heq : (fun y : R.flow.Slice ⟨_, hu⟩ =>
        thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
            (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
          thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩) =
        (regularSlice R.flow ⟨_, hu⟩).piecewise (fun y : R.flow.Slice ⟨_, hu⟩ =>
          thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
              (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
            thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩) 0 := by
      funext y
      by_cases hy : y ∈ regularSlice R.flow ⟨_, hu⟩
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply]
        exact mul_eq_zero_of_right _ (thm1550_linePairing_of_not_mem hy)
    rw [heq]
    exact hcon.measurable_piecewise continuousOn_const hRo.measurableSet
  have hRint : Integrable (fun y : R.flow.Slice ⟨_, hu⟩ =>
      thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
          (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
        thm1550LinePairing R.flow a w (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩)
      (R.flow.kernel ⟨_, hu⟩ t hut (γ s)) :=
    (integrable_const (max B₀ 0 * max P 0)).mono' hRm.aestronglyMeasurable (ae_of_all _ hRb)
  have hGint : Integrable (fun y : R.flow.Slice ⟨_, hu⟩ =>
      thm1550LinePairing R.flow a Φ (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩ /
        R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩)
      (R.flow.kernel ⟨_, hu⟩ t hut (γ s)) := hGz.1
  have hG0 : ∫ y, thm1550LinePairing R.flow a Φ (yinf l) ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩ /
        R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩
        ∂(R.flow.kernel ⟨_, hu⟩ t hut (γ s)) = 0 := hGz.2
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  rw [integral_sub hRint hGint, hG0, sub_zero]

end RicciFlow.Bamler.Structure
