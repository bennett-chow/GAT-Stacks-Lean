/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.LocalC2
import DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart.Matrix
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! # Chart independence of the scalar Hessian for `C²` functions

`hessFun g f x` is computed in the chart centred at `x`. For smooth `f` the pinned library
identifies its values on a chart frame at `α` with the chart Hessian components at `α`
(`chartAlphaMatrixIdentity_holds`). We extend that identity to functions that are only `C²`
near `x`, by the 2-jet argument: a smooth function `F` agreeing with `f` to second order at `x`
in the chart at `α` also agrees with it to second order in the chart at `x`, and both chart
Hessians only see the 2-jet.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.HessianLocal

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flatness to second order passes to compositions with a `C²` map. -/
theorem fderiv_comp_eq_zero_of_flat {d : E → ℝ} {τ : E → E} {z : E}
    (hd : ContDiffAt ℝ 2 d (τ z)) (hτ : ContDiffAt ℝ 2 τ z)
    (h1 : fderiv ℝ d (τ z) = 0) (h2 : fderiv ℝ (fderiv ℝ d) (τ z) = 0) :
    fderiv ℝ (d ∘ τ) z = 0 ∧ fderiv ℝ (fderiv ℝ (d ∘ τ)) z = 0 := by
  have hdτ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ d (τ w) :=
    hτ.continuousAt.tendsto.eventually
      ((hd.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num))
  have hτd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ τ w :=
    (hτ.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have heq : fderiv ℝ (d ∘ τ) =ᶠ[𝓝 z] fun w => (fderiv ℝ d (τ w)).comp (fderiv ℝ τ w) := by
    filter_upwards [hdτ, hτd] with w h₁ h₂
    exact fderiv_comp w h₁ h₂
  refine ⟨by rw [heq.eq_of_nhds, h1, ContinuousLinearMap.zero_comp], ?_⟩
  rw [heq.fderiv_eq]
  have hA : HasFDerivAt (fun w => fderiv ℝ d (τ w))
      ((fderiv ℝ (fderiv ℝ d) (τ z)).comp (fderiv ℝ τ z)) z :=
    ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hτ.differentiableAt (by norm_num)).hasFDerivAt
  have hB : HasFDerivAt (fun w => fderiv ℝ τ w) (fderiv ℝ (fderiv ℝ τ) z) z :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hA.clm_comp hB).fderiv, h1, h2]
  simp

/-- Second-order Taylor polynomial: a smooth function with the same 2-jet as a `C²` function. -/
theorem exists_contDiff_flat_sub {s : E → ℝ} {y : E} (hs : ContDiffAt ℝ 2 s y) :
    ∃ T : E → ℝ, ContDiff ℝ ∞ T ∧ fderiv ℝ (fun z => s z - T z) y = 0 ∧
      fderiv ℝ (fderiv ℝ (fun z => s z - T z)) y = 0 := by
  set L := fderiv ℝ s y
  set B := fderiv ℝ (fderiv ℝ s) y
  have hsymm : ∀ v w, B v w = B w v := hs.isSymmSndFDerivAt (by simp)
  let T : E → ℝ := fun z => L (z - y) + (1 / 2 : ℝ) * B (z - y) (z - y)
  have hu (z : E) : HasFDerivAt (fun z : E => z - y) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const y
  let D : E → E →L[ℝ] ℝ := fun z => L + (1 / 2 : ℝ) • (B (z - y) + B.flip (z - y))
  have hT1 (z : E) : HasFDerivAt T (D z) z := by
    have hc : HasFDerivAt (fun z => B (z - y)) (B.comp (ContinuousLinearMap.id ℝ E)) z :=
      B.hasFDerivAt.comp z (hu z)
    have hq := hc.clm_apply (hu z)
    have hl : HasFDerivAt (fun z => L (z - y)) (L.comp (ContinuousLinearMap.id ℝ E)) z :=
      L.hasFDerivAt.comp z (hu z)
    have h := hl.add (hq.const_mul (1 / 2 : ℝ))
    convert h using 1
    ext v
    simp [D]
  have hT2 : HasFDerivAt D ((1 / 2 : ℝ) • (B + B.flip)) y := by
    have hc : HasFDerivAt (fun z => B (z - y)) (B.comp (ContinuousLinearMap.id ℝ E)) y :=
      B.hasFDerivAt.comp y (hu y)
    have hc' : HasFDerivAt (fun z => B.flip (z - y))
        (B.flip.comp (ContinuousLinearMap.id ℝ E)) y :=
      B.flip.hasFDerivAt.comp y (hu y)
    have h := ((hc.add hc').const_smul (1 / 2 : ℝ)).const_add L
    convert h using 1
    ext v w
    simp
  have hfT : fderiv ℝ T = D := funext fun z => (hT1 z).fderiv
  have hTs : ContDiff ℝ ∞ T := by
    have h1 : ContDiff ℝ ∞ (fun z : E => z - y) := contDiff_id.sub contDiff_const
    exact (L.contDiff.comp h1).add (contDiff_const.mul ((B.contDiff.comp h1).clm_apply h1))
  refine ⟨T, hTs, ?_, ?_⟩
  · rw [fderiv_fun_sub (hs.differentiableAt (by norm_num)) (hT1 y).differentiableAt,
      (hT1 y).fderiv]
    ext v
    simp [D, L]
  · have hev : fderiv ℝ (fun z => s z - T z) =ᶠ[𝓝 y] fun z => fderiv ℝ s z - D z := by
      filter_upwards [hs.eventually (by simp)] with z hz
      rw [fderiv_fun_sub (hz.differentiableAt (by norm_num)) (hT1 z).differentiableAt, hfT]
    rw [hev.fderiv_eq, fderiv_fun_sub
      ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      hT2.differentiableAt, hT2.fderiv]
    ext v w
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.flip_apply,
      zero_apply, smul_eq_mul]
    rw [hsymm w v]
    ring

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Chart Hessian components vanish at a point where the chart representative is flat to
second order. -/
theorem chartHessianTensor_eq_zero_of_flat (g : SmoothRiemannianMetric I M) {α x : M}
    {h : M → ℝ} (hC : ContDiffAt ℝ 2 (scalarOnE (I := I) α h) (extChartAt I α x))
    (h1 : fderiv ℝ (scalarOnE (I := I) α h) (extChartAt I α x) = 0)
    (h2 : fderiv ℝ (fderiv ℝ (scalarOnE (I := I) α h)) (extChartAt I α x) = 0)
    (i j : Fin (Module.finrank ℝ E)) :
    chartHessianTensor g α h i j x = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (scalarOnE (I := I) α h)) (extChartAt I α x) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsecond : chartIteratedPartialDeriv (I := I) α h i j (extChartAt I α x) = 0 := by
    simp only [chartIteratedPartialDeriv_def]
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _), h2]
    simp
  simp only [chartHessianTensor_def, hsecond, partialDeriv, h1]
  simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Near the centre of the chart at `x`, the chart representative at `x` is the chart
representative at `α` composed with the transition map. -/
theorem scalarOnE_eventuallyEq_transition (h : M → ℝ) {α x : M}
    (hx : x ∈ (extChartAt I α).source) :
    scalarOnE (I := I) x h =ᶠ[𝓝 (extChartAt I x x)]
      scalarOnE (I := I) α h ∘ (extChartAt I α ∘ (extChartAt I x).symm) := by
  have hcont : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rwa [extChartAt_to_inv] at this
  filter_upwards [hcont.eventually (extChartAt_source_mem_nhds' hx)] with z hz
  simp only [scalarOnE_def, Function.comp_apply]
  rw [(extChartAt I α).left_inv hz]

omit [FiniteDimensional ℝ E] in
/-- The transition map is smooth at the centre of the chart at `x`. -/
theorem contDiffAt_transition [I.Boundaryless] {α x : M}
    (hx : x ∈ (extChartAt I α).source) :
    ContDiffAt ℝ ∞ (extChartAt I α ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have hy : extChartAt I x x ∈ ((extChartAt I x).symm ≫ extChartAt I α).source := by
    rw [PartialEquiv.trans_source]
    exact ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv]; exact hx⟩
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ∞) α x hy
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

/-- **Chart independence of the Hessian for `C²` functions.** On the chart frame at `α`, the
Hessian at `x` is the chart Hessian at `α`, for `f` that is `C²` on an open set containing `x`. -/
theorem hessFun_chartBasisVecFiber_of_contMDiffOn [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) {α x : M} (hxU : x ∈ U)
    (hx : x ∈ (chartAt H α).source) (i j : Fin (Module.finrank ℝ E)) :
    hessFun g f x (chartBasisVecFiber α i x) (chartBasisVecFiber α j x) =
      chartHessianTensor g α f i j x := by
  have hxe : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  set y := extChartAt I α x
  have hyt : y ∈ (extChartAt I α).target := (extChartAt I α).map_source hxe
  have hsf : ContDiffAt ℝ 2 (scalarOnE (I := I) α f) y :=
    scalarOnE_contDiffAt_of_contMDiffOn α hf hU hyt (by rwa [(extChartAt I α).left_inv hxe])
  obtain ⟨T, hT, hT1, hT2⟩ := exists_contDiff_flat_sub hsf
  have hG : ContMDiffOn I 𝓘(ℝ) ∞ (fun p => T (extChartAt I α p)) (chartAt H α).source := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source := by
      exact contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)
    exact hT.contMDiff.comp_contMDiffOn hφ
  obtain ⟨F, hF, hFG⟩ := exists_smooth_germ (chartAt H α).open_source hx hG
  -- the chart representative of `F` at `α` is `T` near `y`
  have hFT : scalarOnE (I := I) α F =ᶠ[𝓝 y] T := by
    have hcont : Tendsto (extChartAt I α).symm (𝓝 y) (𝓝 x) := by
      have := (continuousAt_extChartAt_symm' (I := I) hxe).tendsto
      rwa [(extChartAt I α).left_inv hxe] at this
    filter_upwards [hcont.eventually hFG, extChartAt_target_mem_nhds' hyt] with z hz hzt
    simp only [scalarOnE_def]
    rw [hz, (extChartAt I α).right_inv hzt]
  set h : M → ℝ := fun p => f p - F p
  have hFf : (fun p => F p + h p) = f := funext fun p => by simp [h]
  have hF2 : ContMDiffOn I 𝓘(ℝ) 2 F univ := (hF.of_le (by simp)).contMDiffOn
  have hsF : ContDiffAt ℝ 2 (scalarOnE (I := I) α F) y :=
    scalarOnE_contDiffAt_of_contMDiffOn α hF2 isOpen_univ hyt (mem_univ _)
  have hh2 : ContMDiffOn I 𝓘(ℝ) 2 h U := hf.sub (hF2.mono (subset_univ _))
  have hsh : ContDiffAt ℝ 2 (scalarOnE (I := I) α h) y :=
    scalarOnE_contDiffAt_of_contMDiffOn α hh2 hU hyt (by rwa [(extChartAt I α).left_inv hxe])
  -- `h` is flat at `y` in the chart at `α`
  have hhT : scalarOnE (I := I) α h =ᶠ[𝓝 y] fun z => scalarOnE (I := I) α f z - T z := by
    filter_upwards [hFT] with z hz
    simp only [h, scalarOnE_def] at hz ⊢
    rw [hz]
  have hα1 : fderiv ℝ (scalarOnE (I := I) α h) y = 0 := by rw [hhT.fderiv_eq, hT1]
  have hα2 : fderiv ℝ (fderiv ℝ (scalarOnE (I := I) α h)) y = 0 := by
    rw [hhT.fderiv.fderiv_eq, hT2]
  -- `h` is flat at the centre of the chart at `x`
  have htr := scalarOnE_eventuallyEq_transition (I := I) h hxe
  have hτ := contDiffAt_transition (I := I) hxe
  have hτy : (extChartAt I α ∘ (extChartAt I x).symm) (extChartAt I x x) = y := by
    simp only [Function.comp_apply, extChartAt_to_inv, y]
  have hflat := fderiv_comp_eq_zero_of_flat (hτy ▸ hsh) (hτ.of_le (by simp))
    (hτy ▸ hα1) (hτy ▸ hα2)
  have hshx : ContDiffAt ℝ 2 (scalarOnE (I := I) x h) (extChartAt I x x) :=
    ((hτy ▸ hsh).comp _ (hτ.of_le (by simp))).congr_of_eventuallyEq htr
  have hx1 : fderiv ℝ (scalarOnE (I := I) x h) (extChartAt I x x) = 0 := by
    rw [htr.fderiv_eq]; exact hflat.1
  have hx2 : fderiv ℝ (fderiv ℝ (scalarOnE (I := I) x h)) (extChartAt I x x) = 0 := by
    rw [htr.fderiv.fderiv_eq]; exact hflat.2
  have hsFx : ContDiffAt ℝ 2 (scalarOnE (I := I) x F) (extChartAt I x x) :=
    contDiffAt_scalarOnE_self isOpen_univ hF2 (mem_univ x)
  -- assemble
  have hhess0 : hessFun g h x = 0 := by
    ext v w
    rw [hessFun_apply]
    simp only [chartHessianTensor_eq_zero_of_flat g hshx hx1 hx2, mul_zero,
      Finset.sum_const_zero, LinearMap.zero_apply]
  have hchart0 : chartHessianTensor g α h i j x = 0 :=
    chartHessianTensor_eq_zero_of_flat g hsh hα1 hα2 i j
  rw [← hFf, hessFun_add_of_contDiffAt g hsFx hshx, hhess0, add_zero,
    chartHessianTensor_add_of_contDiffAt g hsF hsh, hchart0, add_zero,
    hessFun_eq_abstract g hF x]
  exact chartAlphaMatrixIdentity_holds g α hF hx i j

end RicciFlow.Geometry.HessianLocal
