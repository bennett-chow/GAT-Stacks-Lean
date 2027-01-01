/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceDiffUnderChildren
import RicciFlow.Bamler.Structure.Thm1550LineSliceContinuityProof

/-! # Theorem 15.50 (v): differentiation under the slice integral

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. This file proves child (b-i), `Thm1550LineSliceDiffUnderStatement`
(`Thm1550LineSliceGreenBoundChildren.lean`), over the two generic children of
`Thm1550LineSliceDiffUnderChildren.lean`.

With `u = t - σ`, `K_s = K(x_s; ·)`, `H(k) = h(k) k` and `μ` the volume of `ℛ_u`
(`RegularSliceVolumeDensityStatement`), `ν_s⌊ℛ_u = K_s μ`, so
`S_r(s) = ∫ H(K_s) η_r dμ`. For `s` in `[α, β]` the integrands vanish off one compact
`Kset ⊆ ℛ_u` (kernel window at level `δ/2` and (b5)), where `μ` is finite. `H` is `C¹` and
vanishes with `H'` where `c' k < δ`; the line derivatives are bounded on `Kset` near `s`
(`Thm1550LineKernelDerivLocalBoundStatement`), so the derivative passes under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). Back against `ν_s`:
`H'(K) ∂_s K η = K · (H'(K)/K) ∂_s K η`, also where `K = 0` since `H'(0) = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- `H(k) = h(k) k` vanishes near every `k` with `(4πσ)^{n/2} k < δ`. -/
theorem thm1550_lineSliceProfileMul_eventuallyEq_zero {n : ℕ} {δ σ x : ℝ} (hδ : 0 < δ)
    (hx : (4 * Real.pi * σ) ^ ((n : ℝ) / 2) * x < δ) :
    (fun k => thm1550LineSliceProfile n δ σ k * k) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun k : ℝ =>
    (4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k) continuous_const).mem_nhds hx] with k hk
  have hk' : (4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k < δ := hk
  have h0 : Real.smoothTransition (((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k - δ) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  rw [thm1550LineSliceProfile, elc1550LevelCut, h0]
  ring

/-- `H(k) = h(k) k` is `C¹` (it is `0` near `k ≤ 0`). -/
theorem thm1550_contDiff_lineSliceProfileMul {n : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    ContDiff ℝ 1 fun k => thm1550LineSliceProfile n δ σ k * k := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc' : 0 < (4 * Real.pi * σ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rcases lt_or_ge ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * x) δ with hx | hx
  · exact contDiffAt_const.congr_of_eventuallyEq
      (thm1550_lineSliceProfileMul_eventuallyEq_zero hδ hx)
  · have hx0 : 0 < x := lt_of_not_ge fun h => by nlinarith
    have hlog : ContDiffAt ℝ 1 Real.log x := Real.contDiffAt_log.2 hx0.ne'
    have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
    unfold thm1550LineSliceProfile elc1550LevelCut
    exact ((hlog.neg.sub contDiffAt_const).mul (hst.contDiffAt.comp x (by fun_prop))).mul
      contDiffAt_id

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (b-i) of the slice Green bound over two generic children**
(`Thm1550LineSliceDiffUnderStatement`). -/
theorem thm1550LineSliceDiffUnder_of_children {k : ℕ}
    (hvol : RegularSliceVolumeDensityStatement.{u})
    (hbd : Thm1550LineKernelDerivLocalBoundStatement.{u}) :
    Thm1550LineSliceDiffUnderStatement.{u} E k := by
  classical
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ r hr σ hσ s hs hu hut
  obtain ⟨x₀, hx₀t, A, Tm, hbase, Kmax, hwin⟩ := thm1550LineSliceKernelWindow.{u} (E := E) Y Z y
    hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI'
    hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa (δ / 2)
    (half_pos hδ)
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hσ0 : 0 < σ := lt_of_lt_of_le (half_pos hτ) hσ.1
  have hult : (t : ℝ) - σ < t := by linarith
  have hau : a < (t : ℝ) - σ := by linarith [hσ.2]
  have hηc : Continuous (η (r : ℝ)) := (hcd.2.2 (r : ℝ) hr').2.2.2.1.continuous
  have hη01 := (hcd.2.2 (r : ℝ) hr').1
  set c' : ℝ := (4 * Real.pi * σ) ^ ((Module.finrank ℝ E : ℝ) / 2) with hc'def
  have hc' : 0 < c' := Real.rpow_pos_of_pos (by positivity) _
  set w := elc1550CutWeight R.flow (η (r : ℝ)) with hwdef
  set ι : R.flow.Slice ⟨_, hu⟩ → R.flow.SpaceTime := fun y => ⟨⟨_, hu⟩, y⟩ with hιdef
  have hwreg : ∀ x : R.flow.SpaceTime, x ∉ R.flow.regularPart → w x = 0 := fun x hx => by
    simp only [hwdef, elc1550CutWeight, dite_eq_right hx]
  have hwη : ∀ x (hx : x ∈ R.flow.regularPart), w x = η (r : ℝ) ⟨x, hx⟩ := fun x hx => by
    simp only [hwdef, elc1550CutWeight, dite_eq_left hx]
  have hw1 : ∀ x, |w x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ R.flow.regularPart
    · rw [hwη _ hx, abs_of_nonneg (hη01 _).1]
      exact (hη01 _).2
    · rw [hwreg _ hx, abs_zero]
      exact zero_le_one
  -- the kernel window at level `δ / 2`
  have hwin' : ∀ s' ∈ Icc α β, ∀ x : R.flow.regularPart,
      ((x : R.flow.SpaceTime).time : ℝ) = (t : ℝ) - σ →
      R.flow.regularPartHeatKernel ⟨t, γ s'⟩ x ≤ Kmax ∧
      (δ / 2 < c' * R.flow.regularPartHeatKernel ⟨t, γ s'⟩ x →
        (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase) := by
    intro s' hs' x hx
    have h := hwin s' hs' x (by rw [hx]; linarith [hσ.2]) (by rw [hx]; linarith [hσ.1])
    rw [hx, sub_sub_cancel] at h
    exact h
  -- one compact set carrying every integrand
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
  -- the reference measure
  obtain ⟨μ, hμfin, hμK⟩ := hvol R.flow hI' hIl hcompat' ⟨_, hu⟩
  have hdens : ∀ z : R.flow.Slice t,
      (R.flow.kernel ⟨_, hu⟩ t hut z).restrict (regularSlice R.flow ⟨_, hu⟩) =
        μ.withDensity fun y => ENNReal.ofReal (R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y)) :=
    fun z => hμK t hult z
  have hKfin : μ (ι ⁻¹' Kset) < ⊤ :=
    hμfin Kset hKc hKreg fun x hx => Subtype.ext (hKtime x hx)
  -- measurability
  have hιc : Continuous ι := continuous_sliceInclusion R.flow ⟨_, hu⟩
    (isLeftAccumulationTime_of_leftOpen hI' hIl hu)
  have hRo : IsOpen (regularSlice R.flow ⟨_, hu⟩) := isOpen_regularSlice hI' hIl ⟨_, hu⟩
  have hK0 : ∀ (z : R.flow.Slice t) y, 0 ≤ R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y) := by
    intro z y
    by_cases hy : ι y ∈ R.flow.regularPart
    · exact regularPartHeatKernel_nonneg hI' hIl hy (by change (t : ℝ) - σ < t; linarith)
    · rw [regularPartHeatKernel_of_not_mem fun h => hy h.1]
  have hKmeas : ∀ z : R.flow.Slice t,
      Measurable fun y => R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y) := by
    intro z
    have hcon : ContinuousOn (fun y => R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y))
        (regularSlice R.flow ⟨_, hu⟩) := by
      intro y hy
      exact (ContinuousAt.comp (f := ι) (thm1560_continuousAt_kernel_regular hI' hIl _
        ⟨ι y, hy⟩ (by change (t : ℝ) - σ < t; linarith)) hιc.continuousAt).continuousWithinAt
    have heq : (fun y => R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y)) =
        (regularSlice R.flow ⟨_, hu⟩).piecewise
          (fun y => R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y)) 0 := by
      funext y
      by_cases hy : y ∈ regularSlice R.flow ⟨_, hu⟩
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply]
        exact regularPartHeatKernel_of_not_mem fun h => hy h.1
    rw [heq]
    exact hcon.measurable_piecewise continuousOn_const hRo.measurableSet
  have hwc : ContinuousOn w R.flow.regularPart := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : R.flow.regularPart.domRestrict w = η (r : ℝ) := funext fun x => hwη x x.2
    rw [he]
    exact hηc
  have hwmeas : Measurable fun y => w (ι y) := by
    have heq : (fun y => w (ι y)) =
        (regularSlice R.flow ⟨_, hu⟩).piecewise (fun y => w (ι y)) 0 := by
      funext y
      by_cases hy : y ∈ regularSlice R.flow ⟨_, hu⟩
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply]
        exact hwreg _ hy
    rw [heq]
    exact (hwc.comp hιc.continuousOn fun y hy => hy).measurable_piecewise continuousOn_const
      hRo.measurableSet
  -- integrals against `ν_z` restricted to `ℛ_u` as integrals against `μ`
  have hconvμ : ∀ (z : R.flow.Slice t) (g : R.flow.Slice ⟨_, hu⟩ → ℝ),
      ∫ y in regularSlice R.flow ⟨_, hu⟩, g y ∂(R.flow.kernel ⟨_, hu⟩ t hut z) =
        ∫ y, R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y) * g y ∂μ := by
    intro z g
    rw [hdens z]
    refine (integral_withDensity_eq_integral_smul (μ := μ) ((hKmeas z).real_toNNReal) g).trans
      (integral_congr_ae (ae_of_all _ fun y => ?_))
    change (R.flow.regularPartHeatKernel ⟨t, z⟩ (ι y)).toNNReal • g y = _
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hK0 z y), smul_eq_mul]
  -- the profile `H`
  have hHc1 := thm1550_contDiff_lineSliceProfileMul (n := Module.finrank ℝ E) hδ hσ0
  set Hh : ℝ → ℝ := fun x => thm1550LineSliceProfile (Module.finrank ℝ E) δ σ x * x
    with hHhdef
  have hHz : ∀ x, c' * x < δ → Hh x = 0 ∧ deriv Hh x = 0 := by
    intro x hx
    have h := thm1550_lineSliceProfileMul_eventuallyEq_zero (n := Module.finrank ℝ E) hδ hx
    exact ⟨h.eq_of_nhds, h.deriv_eq.trans (deriv_const x 0)⟩
  have hHd : Differentiable ℝ Hh := hHc1.differentiable one_ne_zero
  have hHc : Continuous Hh := hHc1.continuous
  have hH'c : Continuous (deriv Hh) := hHc1.continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Kmax)).exists_bound_of_continuousOn
    hHc.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Kmax)).exists_bound_of_continuousOn
    hH'c.continuousOn
  -- the integrands against `μ`
  set Kf : ℝ → R.flow.Slice ⟨_, hu⟩ → ℝ := fun s' y =>
    R.flow.regularPartHeatKernel ⟨t, γ s'⟩ (ι y) with hKfdef
  set F : ℝ → R.flow.Slice ⟨_, hu⟩ → ℝ := fun s' y => Hh (Kf s' y) * w (ι y) with hFdef
  set F' : ℝ → R.flow.Slice ⟨_, hu⟩ → ℝ := fun s' y =>
    deriv Hh (Kf s' y) * deriv (fun s'' => Kf s'' y) s' * w (ι y) with hF'def
  -- vanishing off `Kset`
  have hoff : ∀ s' ∈ Icc α β, ∀ y, ι y ∉ Kset →
      Hh (Kf s' y) * w (ι y) = 0 ∧ deriv Hh (Kf s' y) * w (ι y) = 0 := by
    intro s' hs' y hyK
    by_cases hyR : ι y ∈ R.flow.regularPart
    · by_cases hη : 0 < η (r : ℝ) ⟨ι y, hyR⟩
      · have hlow : c' * Kf s' y ≤ δ / 2 := by
          by_contra h
          exact hyK (hKcap ⟨ι y, hyR⟩ rfl hη ((hwin' s' hs' ⟨ι y, hyR⟩ rfl).2
            (lt_of_not_ge h)))
        have h := hHz (Kf s' y) (by linarith)
        rw [h.1, h.2, zero_mul]
        exact ⟨rfl, rfl⟩
      · have h0 : w (ι y) = 0 := by
          rw [hwη _ hyR]
          exact le_antisymm (not_lt.1 hη) (hη01 _).1
        rw [h0, mul_zero, mul_zero]
        exact ⟨rfl, rfl⟩
    · rw [hwreg _ hyR, mul_zero, mul_zero]
      exact ⟨rfl, rfl⟩
  -- bounds on `[α, β]`
  have hHb : ∀ s' ∈ Icc α β, ∀ y, |Hh (Kf s' y) * w (ι y)| ≤ max B₁ 0 ∧
      |deriv Hh (Kf s' y) * w (ι y)| ≤ max B₂ 0 := by
    intro s' hs' y
    by_cases hyR : ι y ∈ R.flow.regularPart
    · have hmem : Kf s' y ∈ Icc 0 Kmax := ⟨hK0 _ y, (hwin' s' hs' ⟨ι y, hyR⟩ rfl).1⟩
      have h1 : |Hh (Kf s' y)| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ _ hmem
      have h2 : |deriv Hh (Kf s' y)| ≤ B₂ := by simpa [Real.norm_eq_abs] using hB₂ _ hmem
      simp only [abs_mul]
      exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (hw1 _)).trans (h1.trans (le_max_left _ _)),
        (mul_le_of_le_one_right (abs_nonneg _) (hw1 _)).trans (h2.trans (le_max_left _ _))⟩
    · rw [hwreg _ hyR, mul_zero, mul_zero, abs_zero]
      exact ⟨le_max_right _ _, le_max_right _ _⟩
  -- differentiability of the kernel along the line
  have hdiff : ∀ s' ∈ Ioo α β, ∀ y, DifferentiableAt ℝ (fun s'' => Kf s'' y) s' := by
    intro s' hs' y
    by_cases hyR : ι y ∈ R.flow.regularPart
    · obtain ⟨c, hct, ⟨⟨p, ⟨τv, hτv⟩⟩, hp⟩⟩ := hyR
      have hτeq : τv = (t : ℝ) - σ := congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) hp
      subst hτeq
      have h := hder c ((t : ℝ) - σ) hτv hult
        (fun q => ⟨c.isRegularPoint (q, ⟨_, hτv⟩) hct, hau,
          (show (t : ℝ) - σ < 0 by linarith)⟩) p s' hs'
      rw [hp] at h
      exact h.differentiableAt
    · have he : (fun s'' => Kf s'' y) = fun _ => 0 := funext fun s'' =>
        regularPartHeatKernel_of_not_mem fun h => hyR h.1
      rw [he]
      exact differentiableAt_const _
  -- measurability of the line derivative
  have hseq : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun i => (one_div_pos.2 (by positivity)).ne'⟩
  have hDmeas : ∀ s' ∈ Ioo α β, Measurable fun y => deriv (fun s'' => Kf s'' y) s' := by
    intro s' hs'
    refine measurable_of_tendsto_metrizable (f := fun (i : ℕ) y =>
      (1 / ((i : ℝ) + 1))⁻¹ * (Kf (s' + 1 / ((i : ℝ) + 1)) y - Kf s' y))
      (fun i => ((hKmeas _).sub (hKmeas _)).const_mul _)
      (tendsto_pi_nhds.2 fun y => ?_)
    exact ((hdiff s' hs' y).hasDerivAt.tendsto_slope_zero).comp hseq
  have hFmeas : ∀ s', Measurable (F s') := fun s' =>
    (hHc.measurable.comp (hKmeas (γ s'))).mul hwmeas
  have hF'meas : Measurable (F' s) :=
    ((hH'c.measurable.comp (hKmeas (γ s))).mul (hDmeas s hs)).mul hwmeas
  -- the local derivative bound
  obtain ⟨Cd, hCd⟩ := hbd R.flow hI' hIl a yinf hgram t l α β γ
    ⟨0, by rw [hI0]; exact Set.mem_Iic.2 le_rfl, ht0⟩ ht0 hreg hLip.continuousOn hder
    ((t : ℝ) - σ) hu hau hult Kset hKc hKreg hKtime s hs
  have hSnhds : {s' | s' ∈ Ioo α β ∧ ∀ y : R.flow.Slice ⟨_, hu⟩, ι y ∈ Kset →
      |deriv (fun s'' => Kf s'' y) s'| ≤ Cd} ∈ 𝓝 s :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hs) hCd
  -- the reference set of finite measure
  set T := toMeasurable μ (ι ⁻¹' Kset) with hTdef
  have hTfin : μ T < ⊤ := by rw [hTdef, measure_toMeasurable]; exact hKfin
  have hfinite : IsFiniteMeasure (μ.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hTfin⟩
  have hoffT : ∀ y, y ∉ T → ι y ∉ Kset := fun y hy hyK => hy (subset_toMeasurable μ _ hyK)
  have hF'bd : ∀ s' ∈ {s' | s' ∈ Ioo α β ∧ ∀ y : R.flow.Slice ⟨_, hu⟩, ι y ∈ Kset →
      |deriv (fun s'' => Kf s'' y) s'| ≤ Cd}, ∀ y, ‖F' s' y‖ ≤ max B₂ 0 * max Cd 0 := by
    intro s' hs' y
    have hs'I : s' ∈ Icc α β := Ioo_subset_Icc_self hs'.1
    have hre : F' s' y = deriv Hh (Kf s' y) * w (ι y) * deriv (fun s'' => Kf s'' y) s' := by
      simp only [hF'def]
      ring
    rw [Real.norm_eq_abs, hre, abs_mul]
    by_cases hyK : ι y ∈ Kset
    · exact mul_le_mul (hHb s' hs'I y).2 ((hs'.2 y hyK).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · rw [(hoff s' hs'I y hyK).2, abs_zero, zero_mul]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hsI : s ∈ Icc α β := Ioo_subset_Icc_self hs
  have hFint : Integrable (F s) (μ.restrict T) :=
    (integrable_const (max B₁ 0)).mono' (hFmeas s).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact (hHb s hsI y).1)
  have hFd : ∀ y, ∀ s' ∈ Ioo α β, HasDerivAt (fun x => F x y) (F' s' y) s' := by
    intro y s' hs'
    have h1 : HasDerivAt Hh (deriv Hh (Kf s' y)) (Kf s' y) := (hHd (Kf s' y)).hasDerivAt
    exact (h1.comp s' (hdiff s' hs' y).hasDerivAt).mul_const (w (ι y))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict T)
    (F := F) (F' := F') (bound := fun _ => max B₂ 0 * max Cd 0) hSnhds
    (Eventually.of_forall fun s' => (hFmeas s').aestronglyMeasurable) hFint
    hF'meas.aestronglyMeasurable (ae_of_all _ fun y s' hs' => hF'bd s' hs' y)
    (integrable_const _) (ae_of_all _ fun y s' hs' => hFd y s' hs'.1)).2
  -- the slice integral as an integral against `μ`
  have hL : ∀ s' ∈ Icc α β, elc1550TruncSlice R.flow (Module.finrank ℝ E) w δ ⟨t, γ s'⟩ σ =
      ∫ y in T, F s' y ∂μ := by
    intro s' hs'
    rw [elc1550TruncSlice, dite_eq_left ⟨hσ0, hu⟩]
    refine (hconvμ (γ s') fun y =>
      thm1550LineSliceProfile (Module.finrank ℝ E) δ σ (Kf s' y) * w (ι y)).trans ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := F s') fun y hy =>
      (hoff s' hs' y (hoffT y hy)).1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hFdef, hHhdef, hKfdef]
    ring
  have hR : (∫ y, deriv (fun x => thm1550LineSliceProfile (Module.finrank ℝ E) δ σ x * x)
        (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) /
        R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ *
      deriv (fun s' => R.flow.regularPartHeatKernel ⟨t, γ s'⟩ ⟨⟨_, hu⟩, y⟩) s *
      elc1550CutWeight R.flow (η (r : ℝ)) ⟨⟨_, hu⟩, y⟩
      ∂(R.flow.kernel ⟨_, hu⟩ t hut (γ s))) = ∫ y in T, F' s y ∂μ := by
    have hG0 : ∀ y, y ∉ regularSlice R.flow ⟨_, hu⟩ →
        deriv Hh (Kf s y) / Kf s y * deriv (fun s'' => Kf s'' y) s * w (ι y) = 0 :=
      fun y hy => mul_eq_zero_of_right _ (hwreg _ hy)
    refine ((setIntegral_eq_integral_of_forall_compl_eq_zero hG0).symm.trans
      (hconvμ (γ s) _)).trans ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := F' s) fun y hy => by
      have h := (hoff s hsI y (hoffT y hy)).2
      simp only [hF'def]
      rw [mul_right_comm, h, zero_mul]]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change Kf s y * (deriv Hh (Kf s y) / Kf s y * deriv (fun s'' => Kf s'' y) s * w (ι y)) =
      deriv Hh (Kf s y) * deriv (fun s'' => Kf s'' y) s * w (ι y)
    by_cases hK : Kf s y = 0
    · rw [hK, (hHz 0 (by rw [mul_zero]; exact hδ)).2]
      ring
    · field_simp
  have hfin := hmain.congr_deriv hR.symm
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
  exact hL s' (Ioo_subset_Icc_self hs')

end RicciFlow.Bamler.Structure
