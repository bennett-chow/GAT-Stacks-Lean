/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadialChartDensity
import RicciFlow.Bamler.Structure.ConeLimitGenRadialCharts
import RicciFlow.Bamler.Structure.ConeLimitRadialChartIntegrand

/-! # The radial integrands in a chart, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` mirror of
`ConeLimitRadialChartIntegrand`: `radialChartIntegrandGen` proves
`RadialChartIntegrandStatementGen`.

In a chart the three radial integrands are continuous functions of the coordinate data
`(G, ∂G, q, ∂q, ∂²q, ∂y)` (`radialChartHessianFormula`, `chartGradInner`, which already
hold for any chart dimension `d = dim M`); the row data converge uniformly to the limit data
on `[σ₀, σ₁] × K'`, and the formulas are continuous at an invertible metric matrix. The
jet-convergence helpers of `ConeLimitRowSliceChartChildren` and `ConeLimitRadialChartIntegrand`
that are stated on `ℝ⁴` (`sliceS`, `sliceT`, `uconv_slice_derivs`, `uconv_coeff_derivs`,
`tendsto_coordJet_of_uniform`, …) are restated on `ℝⁿ` with a `Gen` suffix, with the same
proofs; the dimension-free ones are reused.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure.RadialChartDensity RicciFlow.Bamler.Structure.RowSliceChart
open RicciFlow.Bamler.Structure.RadialChartIntegrand
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
namespace RadialChartIntegrandGen

/-! ## Uniform convergence of chart jets on `ℝⁿ` -/

section Jets

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

/-- The slice `z ↦ (0, z)`. -/
abbrev sliceSGen : En →L[ℝ] ℝ × En := ContinuousLinearMap.inr ℝ ℝ En

/-- The slice `z ↦ (0, z, 0, 0)`. -/
abbrev sliceTGen : En →L[ℝ] ℝ × En × En × En :=
  (ContinuousLinearMap.inr ℝ ℝ (En × En × En)).comp (ContinuousLinearMap.inl ℝ En (En × En))

theorem norm_sliceS_leGen : ‖(sliceSGen : En →L[ℝ] ℝ × En)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]

theorem norm_sliceT_leGen : ‖(sliceTGen : En →L[ℝ] ℝ × En × En × En)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Prod.norm_def]

theorem sliceS_addGen (σ : ℝ) (z : En) : sliceSGen z + (σ, 0) = (σ, z) := by
  simp

theorem sliceT_addGen (σ : ℝ) (z u v : En) : sliceTGen z + (σ, 0, u, v) = (σ, z, u, v) := by
  simp

/-- **Uniform `C²` convergence of spatial slices.** If `fR i → fL` in `C²` on `B ⊆ O`, with
all functions `C²` on the open set `O` (the rows eventually), then the spatial first and second
derivatives of the slices `z ↦ f(σ, z)` converge uniformly on `B`. -/
theorem uconv_slice_derivsGen {fR : ℕ → ℝ × En → ℝ} {fL : ℝ × En → ℝ} {O B : Set (ℝ × En)}
    (hO : IsOpen O) (hBO : B ⊆ O) (hR : ∀ᶠ i in atTop, ContDiffOn ℝ 2 (fR i) O)
    (hL : ContDiffOn ℝ 2 fL O) (hconv : MapCPConvergenceOn B 2 fR fL) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖fderiv ℝ (fun v => fR i (p.1, v)) p.2 - fderiv ℝ (fun v => fL (p.1, v)) p.2‖ ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖iteratedFDeriv ℝ 2 (fun v => fR i (p.1, v)) p.2 -
        iteratedFDeriv ℝ 2 (fun v => fL (p.1, v)) p.2‖ ≤ ε) := by
  have hslice (f : ℝ × En → ℝ) (σ : ℝ) :
      (fun v => f (σ, v)) = fun v => f (sliceSGen v + (σ, 0)) := by
    funext v
    rw [sliceS_addGen]
  have hsm {f : ℝ × En → ℝ} (hf : ContDiffOn ℝ 2 f O) {p : ℝ × En} (hp : p ∈ O) :
      ContDiffAt ℝ 2 (fun v => f (p.1, v)) p.2 := by
    rw [hslice f p.1]
    have hp' : sliceSGen p.2 + (p.1, 0) ∈ O := by rw [sliceS_addGen]; exact hp
    exact (hf.contDiffAt (hO.mem_nhds hp')).comp p.2
      ((sliceSGen.contDiff.add contDiff_const).contDiffAt)
  have hbound {r : ℕ} (hr : r ≤ 2) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖iteratedFDeriv ℝ r (fun v => fR i (p.1, v) - fL (p.1, v)) p.2‖ ≤ ε := by
    obtain ⟨k0, hk0⟩ := hconv ε hε
    filter_upwards [hR, eventually_ge_atTop k0] with i hi hik p hp
    have hD : ContDiffOn ℝ r (fun q => fR i q - fL q) O :=
      (hi.sub hL).of_le (by exact_mod_cast hr)
    have hp' : sliceSGen p.2 + (p.1, 0) ∈ O := by rw [sliceS_addGen]; exact hBO hp
    have h1 := RowSliceChart.norm_iteratedFDeriv_slice_le hO hD sliceSGen norm_sliceS_leGen
      (p.1, 0) hp'
    rw [sliceS_addGen] at h1
    have h2 : (fun v => fR i (p.1, v) - fL (p.1, v)) =
        fun v => fR i (sliceSGen v + (p.1, 0)) - fL (sliceSGen v + (p.1, 0)) := by
      funext v
      rw [sliceS_addGen]
    rw [h2]
    exact h1.trans (hk0 i hik r hr p hp)
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hbound (r := 1) (by norm_num) ε hε, hR] with i hi hiR p hp
    have h := hi p hp
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub
      ((hsm hiR (hBO hp)).differentiableAt (by norm_num))
      ((hsm hL (hBO hp)).differentiableAt (by norm_num))] at h
    exact h
  · filter_upwards [hbound (r := 2) le_rfl ε hε, hR] with i hi hiR p hp
    have h := hi p hp
    have e : (fun v => fR i (p.1, v) - fL (p.1, v)) =
        (fun v => fR i (p.1, v)) - fun v => fL (p.1, v) := rfl
    rw [e, iteratedFDeriv_sub_apply (hsm hiR (hBO hp)) (hsm hL (hBO hp))] at h
    exact h

/-- **Uniform `C¹` convergence of bilinear coefficient fields.** If `F i → F∞` in `C¹` on `S`,
where `F i (σ, z, u, v) = B i σ z u v` and `F∞ (σ, z, u, v) = B∞ z u v`, all `C¹` on the open
`O`, and `S ∩ O` contains `(σ, z, u, v)` for `(σ, z) ∈ D` and `u, v` in the unit balls, then
the coefficients converge in operator norm and their spatial derivatives converge on unit
vectors, uniformly on `D`. -/
theorem uconv_coeff_derivsGen {Bi : ℕ → ℝ → En → En →L[ℝ] En →L[ℝ] ℝ}
    {Binf : En → En →L[ℝ] En →L[ℝ] ℝ} {F : ℕ → ℝ × En × En × En → ℝ}
    {Finf : ℝ × En × En × En → ℝ} (hF : ∀ i q, F i q = Bi i q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hFinf : ∀ q, Finf q = Binf q.2.1 q.2.2.1 q.2.2.2) {S O : Set (ℝ × En × En × En)}
    (hO : IsOpen O) (hR : ∀ᶠ i in atTop, ContDiffOn ℝ 1 (F i) O)
    (hL : ContDiffOn ℝ 1 Finf O) (hconv : MapCPConvergenceOn S 1 F Finf) {D : Set (ℝ × En)}
    (hD : ∀ p ∈ D, ∀ u v : En, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → (p.1, p.2, u, v) ∈ S ∩ O)
    (hBi : ∀ᶠ i in atTop, ∀ p ∈ D, DifferentiableAt ℝ (Bi i p.1) p.2)
    (hBinf : ∀ p ∈ D, DifferentiableAt ℝ Binf p.2) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ D, ‖Bi i p.1 p.2 - Binf p.2‖ ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ D, ∀ l u v : En, ‖l‖ ≤ 1 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |fderiv ℝ (Bi i p.1) p.2 l u v - fderiv ℝ Binf p.2 l u v| ≤ ε) := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨k0, hk0⟩ := hconv ε hε
    filter_upwards [eventually_ge_atTop k0] with i hi p hp
    refine norm_bilin_le_of_unit _ hε.le fun u v hu hv => ?_
    have h := hk0 i hi 0 (by norm_num) _ (hD p hp u v hu hv).1
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs, hF, hFinf] at h
    simpa using h
  · obtain ⟨k0, hk0⟩ := hconv ε hε
    filter_upwards [eventually_ge_atTop k0, hR, hBi] with i hi hiR hiB p hp l u v hl hu hv
    have hq := hD p hp u v hu hv
    have hp' : sliceTGen p.2 + (p.1, 0, u, v) ∈ O := by rw [sliceT_addGen]; exact hq.2
    have h1 := RowSliceChart.norm_iteratedFDeriv_slice_le hO (hiR.sub hL) sliceTGen
      norm_sliceT_leGen
      (p.1, 0, u, v) hp'
    rw [sliceT_addGen] at h1
    have h2 := h1.trans (hk0 i hi 1 le_rfl _ hq.1)
    have hfun : (fun w => F i (sliceTGen w + (p.1, 0, u, v)) -
        Finf (sliceTGen w + (p.1, 0, u, v))) =
        fun w => Bi i p.1 w u v - Binf w u v := by
      funext w
      rw [sliceT_addGen, hF, hFinf]
    rw [hfun, norm_iteratedFDeriv_one] at h2
    have hd1 : DifferentiableAt ℝ (fun w => Bi i p.1 w u v) p.2 :=
      ((hiB p hp).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
    have hd2 : DifferentiableAt ℝ (fun w => Binf w u v) p.2 :=
      ((hBinf p hp).clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
    rw [fderiv_fun_sub hd1 hd2] at h2
    rw [ChartFormula.fderiv_apply₂ (hiB p hp), ChartFormula.fderiv_apply₂ (hBinf p hp),
      ← sub_apply, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hl).trans h2)


/-- The `a`-th standard basis vector of `ℝⁿ` has norm one. -/
theorem norm_basisVec_leGen (a : Fin n) : ‖(basisVec a : En)‖ ≤ 1 := by
  simp [basisVec]

/-- The chart derivative of a slice. -/
theorem fderiv_slice_eqGen {f : ℝ × En → ℝ} {p : ℝ × En} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun v => f (p.1, v)) p.2 = (fderiv ℝ f p).comp sliceSGen := by
  have h : HasFDerivAt (fun v : En => (p.1, v)) sliceSGen p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h' : HasFDerivAt (fun v => f (p.1, v)) ((fderiv ℝ f p).comp sliceSGen) p.2 :=
    hf.hasFDerivAt.comp p.2 h
  exact h'.fderiv

/-- The chart second derivative of a slice. -/
theorem iteratedFDeriv_two_slice_eqGen {f : ℝ × En → ℝ} {O : Set (ℝ × En)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) {p : ℝ × En} (hp : p ∈ O) (u v : En) :
    iteratedFDeriv ℝ 2 (fun w => f (p.1, w)) p.2 ![u, v] =
      iteratedFDeriv ℝ 2 f p ![sliceSGen u, sliceSGen v] := by
  have hp' : sliceSGen p.2 + (p.1, 0) ∈ O := by rw [sliceS_addGen]; exact hp
  have h := RowSliceChart.iteratedFDeriv_slice hO hf sliceSGen (p.1, 0) hp'
  have hfun : (fun w => f (p.1, w)) = fun w => f (sliceSGen w + (p.1, 0)) := by
    funext w
    rw [sliceS_addGen]
  rw [hfun, h, sliceS_addGen]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext m
  fin_cases m <;> rfl

/-- A bilinear difference bounded in norm is bounded on unit vectors. -/
theorem abs_bilin_sub_leGen (β β' : En →L[ℝ] En →L[ℝ] ℝ) {u v : En} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) : |β u v - β' u v| ≤ ‖β - β'‖ := by
  have h := (β - β').le_opNorm₂ u v
  rw [← Real.norm_eq_abs]
  calc ‖β u v - β' u v‖ = ‖(β - β') u v‖ := by simp
    _ ≤ ‖β - β'‖ * ‖u‖ * ‖v‖ := h
    _ ≤ ‖β - β'‖ * 1 * 1 := by gcongr
    _ = _ := by ring

/-- A positive bilinear form is injective. -/
theorem injective_of_posGen {β : En →L[ℝ] En →L[ℝ] ℝ} (hpos : ∀ v : En, v ≠ 0 → 0 < β v v) :
    Function.Injective β := by
  intro u₁ u₂ h12
  by_contra hne
  have h := hpos _ (sub_ne_zero.mpr hne)
  have h0 : β (u₁ - u₂) = 0 := by rw [map_sub, h12, sub_self]
  rw [h0] at h
  simp at h

/-- The basis derivatives of uniformly converging slices converge along `atTop ×ˢ 𝓝[B] q₀`. -/
theorem tendsto_fderiv_basisGen {FR : ℕ → ℝ × En → ℝ} {FL : ℝ × En → ℝ} {B : Set (ℝ × En)}
    {q₀ : ℝ × En} (hq₀ : q₀ ∈ B)
    (hD1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖fderiv ℝ (fun v => FR i (p.1, v)) p.2 - fderiv ℝ (fun v => FL (p.1, v)) p.2‖ ≤ ε)
    (hC2 : ContinuousOn (fun p : ℝ × En => fderiv ℝ (fun v => FL (p.1, v)) p.2) B) :
    Tendsto (fun p : ℕ × (ℝ × En) => fun l : Fin n =>
        fderiv ℝ (fun v => FR p.1 (p.2.1, v)) p.2.2 (basisVec l)) (atTop ×ˢ 𝓝[B] q₀)
      (𝓝 fun l => fderiv ℝ (fun v => FL (q₀.1, v)) q₀.2 (basisVec l)) := by
  refine tendsto_pi_nhds.2 fun l => ?_
  exact tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × En) => fderiv ℝ (fun v => FR i (p.1, v)) p.2 (basisVec l))
    (f := fun p => fderiv ℝ (fun v => FL (p.1, v)) p.2 (basisVec l))
    (fun ε hε => (hD1 ε hε).mono fun i hi p hp => by
        rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_basisVec_leGen l)).trans (hi p hp)))
    ((hC2.clm_apply continuousOn_const) q₀ hq₀)

/-- **Convergence of the chart `2`-jets** along `atTop ×ˢ 𝓝[B] q₀`, from the uniform
convergence of the metric coefficients, their derivatives, and the first and second
derivatives of the slices, with continuous limits. -/
theorem tendsto_coordJet_of_uniformGen {Bi : ℕ → ℝ → En → En →L[ℝ] En →L[ℝ] ℝ}
    {Binf : En → En →L[ℝ] En →L[ℝ] ℝ} {FR : ℕ → ℝ × En → ℝ} {FL : ℝ × En → ℝ}
    {B : Set (ℝ × En)} {q₀ : ℝ × En} (hq₀ : q₀ ∈ B)
    (hG0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B, ‖Bi i p.1 p.2 - Binf p.2‖ ≤ ε)
    (hG1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B, ∀ l u v : En, ‖l‖ ≤ 1 → ‖u‖ ≤ 1 →
      ‖v‖ ≤ 1 → |fderiv ℝ (Bi i p.1) p.2 l u v - fderiv ℝ Binf p.2 l u v| ≤ ε)
    (hD1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖fderiv ℝ (fun v => FR i (p.1, v)) p.2 - fderiv ℝ (fun v => FL (p.1, v)) p.2‖ ≤ ε)
    (hD2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
      ‖iteratedFDeriv ℝ 2 (fun v => FR i (p.1, v)) p.2 -
        iteratedFDeriv ℝ 2 (fun v => FL (p.1, v)) p.2‖ ≤ ε)
    (hC0 : ContinuousOn (fun p : ℝ × En => Binf p.2) B)
    (hC1 : ContinuousOn (fun p : ℝ × En => fderiv ℝ Binf p.2) B)
    (hC2 : ContinuousOn (fun p : ℝ × En => fderiv ℝ (fun v => FL (p.1, v)) p.2) B)
    (hC4 : ∀ a b : Fin n, ContinuousOn (fun p : ℝ × En =>
      iteratedFDeriv ℝ 2 (fun v => FL (p.1, v)) p.2 ![basisVec a, basisVec b]) B) :
    Tendsto (fun p : ℕ × (ℝ × En) =>
        coordJet (Bi p.1 p.2.1) (fun v => FR p.1 (p.2.1, v)) p.2.2) (atTop ×ˢ 𝓝[B] q₀)
        (𝓝 (coordJet Binf (fun v => FL (q₀.1, v)) q₀.2)) ∧
      ContinuousWithinAt (fun p : ℝ × En => coordJet Binf (fun v => FL (p.1, v)) p.2) B q₀ := by
  have T1 (a' b' : Fin n) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × En) => Bi i p.1 p.2 (basisVec a') (basisVec b'))
    (f := fun p => Binf p.2 (basisVec a') (basisVec b')) (fun ε hε => (hG0 ε hε).mono
      fun i hi p hp => by
        rw [Real.dist_eq]
        exact (abs_bilin_sub_leGen _ _ (norm_basisVec_leGen a') (norm_basisVec_leGen b')).trans
          (hi p hp))
    ((((hC0.clm_apply continuousOn_const).clm_apply continuousOn_const)) q₀ hq₀)
  have T2 (l a' b' : Fin n) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × En) => fderiv ℝ (Bi i p.1) p.2 (basisVec l) (basisVec a')
      (basisVec b'))
    (f := fun p => fderiv ℝ Binf p.2 (basisVec l) (basisVec a') (basisVec b'))
    (fun ε hε => (hG1 ε hε).mono fun i hi p hp => by
        rw [Real.dist_eq]
        exact hi p hp _ _ _ (norm_basisVec_leGen l) (norm_basisVec_leGen a')
          (norm_basisVec_leGen b'))
    ((((hC1.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const) q₀ hq₀)
  have T4 (a' b' : Fin n) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × En) =>
      iteratedFDeriv ℝ 2 (fun v => FR i (p.1, v)) p.2 ![basisVec a', basisVec b'])
    (f := fun p => iteratedFDeriv ℝ 2 (fun v => FL (p.1, v)) p.2
      ![basisVec a', basisVec b'])
    (fun ε hε => (hD2 ε hε).mono fun i hi p hp => by
        rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hi p hp)
        rw [Fin.prod_univ_two]
        exact (mul_le_mul (norm_basisVec_leGen a') (norm_basisVec_leGen b') (norm_nonneg _)
          zero_le_one).trans (by norm_num))
    ((hC4 a' b') q₀ hq₀)
  refine ⟨?_, ?_⟩
  · unfold coordJet
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T1 p q
    · exact tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2
        fun q => T2 l p q
    · exact tendsto_fderiv_basisGen hq₀ hD1 hC2
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T4 p q
  · unfold coordJet
    refine ContinuousWithinAt.prodMk ?_
      (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
    · exact continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q =>
        (((hC0.clm_apply continuousOn_const).clm_apply continuousOn_const)) q₀ hq₀
    · exact continuousWithinAt_pi.2 fun l => continuousWithinAt_pi.2 fun p =>
        continuousWithinAt_pi.2 fun q => ((((hC1.clm_apply continuousOn_const).clm_apply
          continuousOn_const).clm_apply continuousOn_const) q₀ hq₀)
    · exact continuousWithinAt_pi.2 fun p => (hC2.clm_apply continuousOn_const) q₀ hq₀
    · exact continuousWithinAt_pi.2 fun p => continuousWithinAt_pi.2 fun q =>
        (hC4 p q) q₀ hq₀


end Jets

/-! ## The integrand child -/

section Integrand

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

/-- A sequence constant in `i` converges in every `C^p` sense. -/
theorem mapCP_const_seqGen {K : Set (ℝ × En)} {p : ℕ} (Φ : ℝ × En → ℝ) :
    MapCPConvergenceOn K p (fun _ => Φ) Φ := by
  intro ε hε
  exact ⟨0, fun _ _ _ _ _ _ => by simpa [mapDerivNorm, sub_self] using hε.le⟩

theorem mapCP_congrGen {K : Set (ℝ × En)} {p : ℕ} {F F' : ℕ → ℝ × En → ℝ} {G G' : ℝ × En → ℝ}
    (hF : F = F') (hG : G = G') (h : MapCPConvergenceOn K p F G) :
    MapCPConvergenceOn K p F' G' :=
  hF ▸ hG ▸ h

/-- **The integrand child, dimension `n`** (`RadialChartIntegrandStatementGen`). -/
theorem radialChartIntegrandGen {k : ℕ} : RadialChartIntegrandStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows _ t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c η hη
  have _ : NeZero n := ⟨by omega⟩
  have hw := R.width_le
  have hwp := R.width_pos
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  obtain ⟨Lc, hLc, hK'L, hLU⟩ := exists_compact_between hK'c R.nbhd_open hK'
  set W := interior Lc with hWdef
  have hWo : IsOpen W := isOpen_interior
  have hLt : Lc ⊆ c.target := hLU.trans R.nbhd_subset
  have hWL : W ⊆ Lc := interior_subset
  have hWt : W ⊆ c.target := hWL.trans hLt
  have hWU : W ⊆ R.nbhd := hWL.trans hLU
  set B : Set (ℝ × En) := Icc σ₀ σ₁ ×ˢ K' with hBdef
  have hBc : IsCompact B := isCompact_Icc.prod hK'c
  set O : Set (ℝ × En) := Ioo (-R.width) R.width ×ˢ W with hOdef
  have hOo : IsOpen O := isOpen_Ioo.prod hWo
  have hBO : B ⊆ O := prod_mono (Icc_subset_Ioo h0 h1) hK'L
  have hOU : O ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd := prod_mono subset_rfl hWU
  have hBU : B ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd := hBO.trans hOU
  have hBt : ∀ p ∈ B, p.2 ∈ c.target := fun p hp => hWt (hK'L hp.2)
  have hca {F : ℝ × En → ℝ} (hF : ContDiffOn ℝ ∞ F O) (p : ℝ × En) (hp : p ∈ B) :
      ContDiffAt ℝ (2 : ℕ) F p :=
    (hF.contDiffAt (hOo.mem_nhds (hBO hp))).of_le (by simp)
  -- the late-row charts
  have hchart := R.strictMono.tendsto_atTop.eventually
    (L.eventually_chart_comp_symm (E := E) hc hLc hLt)
  have hΨ : ∀ᶠ i in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞
      (L.chart (R.subsequence i) ∘ c.symm) W ∧ ∀ z ∈ W, Function.Injective
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart (R.subsequence i) ∘ c.symm) z) := by
    filter_upwards [hchart] with i hi
    exact ⟨hi.2.2.2 W hWL hWo, fun z hz => hi.2.2.1 z (hWL hz)⟩
  -- times
  have hks (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      (X n).kernelStart ≤ t n + σ ∧ t n + σ < (X n).time := by
    obtain ⟨h1', -, -, h4, h5⟩ := hrows.time_bounds hage n
    constructor <;> linarith [hσ.1, hσ.2]
  have hφ (i : ℕ) (hi : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (R.subsequence i) ∘ c.symm) W) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × En => (t (L.subsequence (R.subsequence i)) + p.1,
          (L.chart (R.subsequence i) ∘ c.symm) p.2)) O :=
    (contMDiff_const.add contMDiff_fst).contMDiffOn.prodMk
      (hi.comp contMDiff_snd.contMDiffOn fun p hp => hp.2)
  -- the row data in the chart
  set fR : Fin k → ℕ → ℝ × En → ℝ := fun a i p =>
    y (L.subsequence (R.subsequence i)) a (t (L.subsequence (R.subsequence i)) + p.1)
      (L.chart (R.subsequence i) (c.symm p.2)) with hfR
  set fL : Fin k → ℝ × En → ℝ := fun a p => R.coordinate a p.1 (c.symm p.2) with hfL
  set kR : ℕ → ℝ × En → ℝ := fun i p =>
    kernelPotential (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (X (L.subsequence (R.subsequence i))).kernel (t (L.subsequence (R.subsequence i)) + p.1)
      (X (L.subsequence (R.subsequence i))).time
      (X (L.subsequence (R.subsequence i))).data.basepoint
      (L.chart (R.subsequence i) (c.symm p.2)) with hkR
  set kL : ℝ × En → ℝ := fun p => R.potential p.1 (c.symm p.2) with hkL
  set qR : ℕ → ℝ × En → ℝ := fun i p =>
    almostRadialPotential (X (L.subsequence (R.subsequence i))).data.S.base.metric
      (X (L.subsequence (R.subsequence i))).kernel (X (L.subsequence (R.subsequence i))).time 1
      (X (L.subsequence (R.subsequence i))).data.basepoint (y (L.subsequence (R.subsequence i)))
      (t (L.subsequence (R.subsequence i)) + p.1) (L.chart (R.subsequence i) (c.symm p.2))
    with hqR
  set qL : ℝ × En → ℝ := fun p => R.radialPotential p.1 (c.symm p.2) with hqL
  have hfRs (a : Fin k) : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fR a i) O := by
    filter_upwards [hΨ] with i hi
    have hy := (hrows.coordinate_heat_window hage (L.subsequence (R.subsequence i)) a
      (η := 1 / 2) le_rfl).1
    have h := hy.comp (hφ i hi.1) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hkRs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (kR i) O := by
    filter_upwards [hΨ] with i hi
    have hk := kernelPotential_contMDiffOn_earlier
      (X (L.subsequence (R.subsequence i))).isKernel le_rfl
      (X (L.subsequence (R.subsequence i))).data.basepoint
    have h := hk.comp (hφ i hi.1) fun p hp =>
      ⟨⟨(hks _ p.1 hp.1).1, (hks _ p.1 hp.1).2⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hqRs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (qR i) O := by
    filter_upwards [hΨ] with i hi
    have hq := almostRadialPotential_contMDiffOn
      (X (L.subsequence (R.subsequence i))).isKernel le_rfl
      (U := Ioo (t (L.subsequence (R.subsequence i)) - R.width)
        (t (L.subsequence (R.subsequence i)) + R.width))
      (fun s hs => by
        have h := hks (L.subsequence (R.subsequence i)) (s - t (L.subsequence (R.subsequence i)))
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun a => (hrows.coordinate_heat_window hage (L.subsequence (R.subsequence i)) a
        (η := R.width) hw).1) 1 (X (L.subsequence (R.subsequence i))).data.basepoint
    have h := hq.comp (hφ i hi.1) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hfLs (a : Fin k) : ContDiffOn ℝ ∞ (fL a) O := (R.coordinate_smooth a).mono hOU
  have hkLs : ContDiffOn ℝ ∞ kL O := R.potential_smooth.mono hOU
  have hqLU : ContDiffOn ℝ ∞ qL (Ioo (-R.width) R.width ×ˢ R.nbhd) :=
    ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst)).mul
      (R.potential_smooth.sub contDiffOn_const)).sub
      (ContDiffOn.sum fun a _ => (R.coordinate_smooth a).pow 2)
  have hqLs : ContDiffOn ℝ ∞ qL O := hqLU.mono hOU
  -- `C²` convergence of the chart potentials
  have hn := R.strictMono.tendsto_atTop
  have hage4 : Tendsto (fun i => 4 * ((X (L.subsequence (R.subsequence i))).time -
      t (L.subsequence (R.subsequence i)))) atTop (𝓝 (4 * L.age)) :=
    (L.age_converges.comp hn).const_mul 4
  have hent : Tendsto (fun i => (X (L.subsequence (R.subsequence i))).entropy) atTop
      (𝓝 L.entropy) := L.entropy_converges.comp hn
  have hτ : MapCPConvergenceOn B 2 (fun i (p : ℝ × En) =>
      4 * ((X (L.subsequence (R.subsequence i))).time -
        (t (L.subsequence (R.subsequence i)) + p.1)))
      (fun p => 4 * (L.age - p.1)) := by
    have h := mapCP_sub (mapCP_const_tendsto (K := B) (p := 2) hage4)
      (mapCP_const_seqGen (K := B) (p := 2) (fun p : ℝ × En => 4 * p.1))
      (Eventually.of_forall fun _ _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (Eventually.of_forall fun _ _ _ => contDiffAt_const.mul contDiffAt_fst)
      (fun _ _ => contDiffAt_const.mul contDiffAt_fst)
    exact mapCP_congrGen (by funext i p; ring) (by funext p; ring) h
  have hfm : MapCPConvergenceOn B 2 (fun i p => kR i p - (X (L.subsequence (R.subsequence
      i))).entropy)
      (fun p => kL p - L.entropy) :=
    mapCP_sub (R.potential_converges B hBc hBU 2) (mapCP_const_tendsto hent)
      (hkRs.mono fun i hi => hca hi) (hca hkLs)
      (Eventually.of_forall fun _ _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
  have hprod := MapCPConvergenceOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) hBc hτ hfm
    (fun _ _ => contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))
    (hca (hkLs.sub contDiffOn_const))
    (Eventually.of_forall fun _ _ _ =>
      contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.add contDiffAt_fst)))
    (hkRs.mono fun i hi => hca (hi.sub contDiffOn_const))
  simp only [ContinuousLinearMap.mul_apply'] at hprod
  have hsq (a : Fin k) := MapCPConvergenceOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) hBc
    ((R.coordinate_converges a) B hBc hBU 2) ((R.coordinate_converges a) B hBc hBU 2)
    (hca (hfLs a)) (hca (hfLs a)) ((hfRs a).mono fun i hi => hca hi)
    ((hfRs a).mono fun i hi => hca hi)
  simp only [ContinuousLinearMap.mul_apply'] at hsq
  have hsum := mapCP_sum Finset.univ (fun a _ => hsq a)
    ((eventually_all.mpr hfRs).mono fun i hi a _ x hx =>
      (hca (hi a) x hx).mul (hca (hi a) x hx))
    (fun a _ x hx => (hca (hfLs a) x hx).mul (hca (hfLs a) x hx))
  have hq2 : MapCPConvergenceOn B 2 qR qL := by
    have h := mapCP_sub hprod hsum
      (hkRs.mono fun i hi x hx => (contDiffAt_const.mul (contDiffAt_const.sub
        (contDiffAt_const.add contDiffAt_fst))).mul (hca (hi.sub contDiffOn_const) x hx))
      (fun x hx => (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).mul
        (hca (hkLs.sub contDiffOn_const) x hx))
      ((eventually_all.mpr hfRs).mono fun i hi x hx => ContDiffAt.sum fun a _ =>
        (hca (hi a) x hx).mul (hca (hi a) x hx))
      (fun x hx => ContDiffAt.sum fun a _ => (hca (hfLs a) x hx).mul (hca (hfLs a) x hx))
    refine mapCP_congrGen ?_ ?_ h
    · funext i p
      simp only [hqR, hkR, almostRadialPotential, ClosedUnitRicciSource.entropy, sq, mul_one]
    · funext p
      simp only [hqL, hkL, RadialWindowGen.radialPotential, sq]
  have hq0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B, |qR i p - qL p| ≤ ε := by
    intro ε hε
    obtain ⟨k0, hk0⟩ := hq2 ε hε
    filter_upwards [eventually_ge_atTop k0] with i hi p hp
    have h := hk0 i hi 0 (by norm_num) p hp
    rwa [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hQ := uconv_slice_derivsGen hOo hBO (hqRs.mono fun i hi => hi.of_le (by simp))
    (hqLs.of_le (by simp)) hq2
  have hD12 (a : Fin k) := uconv_slice_derivsGen hOo hBO
    ((hfRs a).mono fun i hi => hi.of_le (by simp)) ((hfLs a).of_le (by simp))
    ((R.coordinate_converges a) B hBc hBU 2)
  -- the metric coefficients
  set Bi : ℕ → ℝ → En → En →L[ℝ] En →L[ℝ] ℝ := fun i σ =>
    pullbackMetricCoefficients ((X (L.subsequence (R.subsequence i))).data.S.base.metric
      (t (L.subsequence (R.subsequence i)) + σ)) (L.chart (R.subsequence i) ∘ c.symm)
    with hBi
  set Binf : En → En →L[ℝ] En →L[ℝ] ℝ := pullbackMetricCoefficients L.metric c.symm
    with hBinf
  have hBinfs : ContDiffOn ℝ ∞ Binf c.target :=
    contDiffOn_pullback_metric_coefficients L.metric c.open_target hcs
  have hBis : ∀ᶠ i in atTop, ∀ σ, ContDiffOn ℝ ∞ (Bi i σ) W := by
    filter_upwards [hΨ] with i hi σ
    exact contDiffOn_pullback_metric_coefficients _ hWo hi.1
  set O4 : Set (ℝ × En × En × En) := Ioo (-1) 1 ×ˢ (W ×ˢ univ) with hO4
  have hO4o : IsOpen O4 := isOpen_Ioo.prod (hWo.prod isOpen_univ)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ 1
      (rowMetricCoord (X (L.subsequence (R.subsequence i))).data.S.base.metric
        (t (L.subsequence (R.subsequence i))) (L.chart (R.subsequence i)) c) O4 := by
    filter_upwards [hΨ] with i hi
    let n := L.subsequence (R.subsequence i)
    have hJ := ChartScalar.contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hWo hi.1
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × En × En × En => (t n + q.1, q.2.1)) O4 :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × En × En × En => (t n + q.1, q.2.1)) O4
        (Ioo (t n - 1) (t n + 1) ×ˢ W) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    exact (h2.congr fun q _ => rfl).of_le (by simp)
  have hF₀ : ContDiffOn ℝ 1 (limitMetricCoord L.metric c) O4 := by
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × En × En × En => q.2.1) O4 :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hBinfs.comp hmap fun q hq => hWt hq.2.1).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O4))
    exact (h2.congr fun q _ => rfl).of_le (by simp)
  obtain ⟨hG0, hG1⟩ := uconv_coeff_derivsGen (Bi := Bi) (Binf := Binf) (fun _ _ => rfl)
    (fun _ => rfl) hO4o hFs hF₀ (R.metric_converges K' hK' hK'c 1) (D := B)
    (fun p hp u v hu hv => ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2,
      mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hv⟩,
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hK'L hp.2, mem_univ _⟩)
    (by filter_upwards [hBis] with i hi p hp
        exact ((hi p.1).contDiffAt (hWo.mem_nhds (hK'L hp.2))).differentiableAt (by simp))
    (fun p hp => (hBinfs.contDiffAt (c.open_target.mem_nhds (hBt p hp))).differentiableAt
      (by simp))
  -- continuity of the limit data on `B`
  have hC0 : ContinuousOn (fun p : ℝ × En => Binf p.2) B :=
    hBinfs.continuousOn.comp continuous_snd.continuousOn fun p hp => hBt p hp
  have hC1 : ContinuousOn (fun p : ℝ × En => fderiv ℝ Binf p.2) B :=
    (hBinfs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).comp
      continuous_snd.continuousOn fun p hp => hBt p hp
  have hCs {F : ℝ × En → ℝ} (hF : ContDiffOn ℝ ∞ F O) :
      ContinuousOn (fun p : ℝ × En => fderiv ℝ (fun v => F (p.1, v)) p.2) B ∧
        ∀ a b : Fin n, ContinuousOn (fun p : ℝ × En =>
          iteratedFDeriv ℝ 2 (fun v => F (p.1, v)) p.2 ![basisVec a, basisVec b]) B := by
    have hd (p : ℝ × En) (hp : p ∈ O) : DifferentiableAt ℝ F p :=
      (hF.contDiffAt (hOo.mem_nhds hp)).differentiableAt (by simp)
    refine ⟨?_, fun a b => ?_⟩
    · refine ContinuousOn.congr (f := fun p => (fderiv ℝ F p).comp sliceSGen) ?_
        fun p hp => fderiv_slice_eqGen (hd p (hBO hp))
      exact ((hF.continuousOn_fderiv_of_isOpen hOo (by simp)).mono hBO).clm_comp
        continuousOn_const
    · have hC3 : ContinuousOn (iteratedFDeriv ℝ 2 F) O :=
        (hF.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hOo.uniqueDiffOn).congr
          fun p hp => (iteratedFDerivWithin_of_isOpen 2 hOo hp).symm
      refine ContinuousOn.congr (f := fun p => iteratedFDeriv ℝ 2 F p
        ![sliceSGen (basisVec a), sliceSGen (basisVec b)]) ?_ fun p hp =>
          iteratedFDeriv_two_slice_eqGen hOo (hF.of_le (by simp)) (hBO hp) _ _
      exact (continuous_eval_const _).comp_continuousOn (hC3.mono hBO)
  have hqLc : ContinuousOn qL B := hqLs.continuousOn.mono hBO
  -- smoothness at the window times
  have hband (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      t n + σ ∈ Icc (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) := by
    obtain ⟨-, h2, h3, h4, h5⟩ := hrows.time_bounds hage n
    constructor <;> linarith [hσ.1, hσ.2]
  have hrowsm (n : ℕ) (a : Fin k) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y n a (t n + σ)) :=
    splitting_component_contMDiff ((hrows.split n).smooth a) (hband n σ hσ)
  have hqsm (n : ℕ) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (almostRadialPotential (X n).data.S.base.metric
        (X n).kernel (X n).time 1 (X n).data.basepoint (y n) (t n + σ)) := by
    have hk := kernelPotential_contMDiff (X n).isKernel (hks n σ hσ).1 (hks n σ hσ).2 le_rfl
      (X n).data.basepoint
    exact (contMDiff_const.mul (hk.sub contMDiff_const)).sub
      (contMDiff_finsetSum fun a _ => (hrowsm n a σ hσ).pow 2)
  -- the limit data are smooth near `c⁻¹(K')`
  have hUo : IsOpen (c.symm '' R.nbhd) :=
    c.symm.isOpen_image_of_subset_source R.nbhd_open
      (by rw [c.symm_source]; exact R.nbhd_subset)
  have hmem (p : ℝ × En) (hp : p ∈ B) : c.symm p.2 ∈ c.symm '' R.nbhd := ⟨p.2, hK' hp.2, rfl⟩
  have hlimsm (a : Fin k) (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (R.coordinate a σ) (c.symm '' R.nbhd) := by
    have h := contMDiffOn_uncurry_of_chartGen hc R.nbhd_subset (R.coordinate_smooth a)
    exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x hx => ⟨hσ, hx⟩
  have hqlimsm (σ : ℝ) (hσ : σ ∈ Ioo (-R.width) R.width) :
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (R.radialPotential σ) (c.symm '' R.nbhd) := by
    have h := contMDiffOn_uncurry_of_chartGen (u := R.radialPotential) hc R.nbhd_subset hqLU
    exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun x hx => ⟨hσ, hx⟩
  have hlimd (a : Fin k) (p : ℝ × En) (hp : p ∈ B) :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (R.coordinate a p.1) (c.symm p.2) :=
    ((hlimsm a p.1 (Icc_subset_Ioo h0 h1 hp.1)).contMDiffAt
      (hUo.mem_nhds (hmem p hp))).mdifferentiableAt (by simp)
  have hqlimd (p : ℝ × En) (hp : p ∈ B) :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (R.radialPotential p.1) (c.symm p.2) :=
    ((hqlimsm p.1 (Icc_subset_Ioo h0 h1 hp.1)).contMDiffAt
      (hUo.mem_nhds (hmem p hp))).mdifferentiableAt (by simp)
  have _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; omega⟩
  have _ : NeZero (Module.finrank ℝ En) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hposL (p : ℝ × En) (hp : p ∈ B) (v : En) (hv : v ≠ 0) : 0 < Binf p.2 v v :=
    pullbackMetricCoefficients_pos L.metric (hmd.symm.mfderiv_injective (hBt p hp)) hv
  have hdetL (p : ℝ × En) (hp : p ∈ B) (Y : En → ℝ) : (coordJet Binf Y p.2).1.det ≠ 0 :=
    coordJet_det_ne_zero (hposL p hp)
  have hcz (p : ℝ × En) (hp : p ∈ B) : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm p.2 :=
    hmd.mdifferentiableAt_symm (hBt p hp)
  -- the row integrands through the charts
  have hHrow : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (L.subsequence (R.subsequence i))).radialHessianIntegrand (y (L.subsequence (R.subsequence
          i))) (t (L.subsequence (R.subsequence i)) + p.1) (L.chart (R.subsequence i) (c.symm p.2))
          =
        radJetNormSq (coordJet (Bi i p.1) (fun v => qR i (p.1, v)) p.2)
          (fun a l => fderiv ℝ (fun v => fR a i (p.1, v)) p.2 (basisVec l)) := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    exact radialChartHessianFormula _ (Ψ := L.chart (R.subsequence i) ∘ c.symm) (w := p.2)
      (Y := fun a => y (L.subsequence (R.subsequence i)) a (t (L.subsequence (R.subsequence i)) +
          p.1)) hdim.symm
      (hi.1.contMDiffAt (hWo.mem_nhds hz)) (hqsm _ p.1 hσ)
      (fun a => (hrowsm _ a p.1 hσ).mdifferentiableAt (by simp))
      (coordJet_det_ne_zero fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  have hErow : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (L.subsequence (R.subsequence i))).radialEnergyIntegrand (y (L.subsequence (R.subsequence
          i))) (t (L.subsequence (R.subsequence i)) + p.1) (L.chart (R.subsequence i) (c.symm p.2))
          =
        |gramOfForm (Bi i p.1 p.2) (fderiv ℝ (fun v => qR i (p.1, v)) p.2)
          (fderiv ℝ (fun v => qR i (p.1, v)) p.2) - 4 * qR i p| := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    have hqd := (hqsm _ p.1 hσ).mdifferentiableAt (by simp)
      (x := L.chart (R.subsequence i) (c.symm p.2))
    exact congrArg (fun r => |r - 4 * qR i p|) (chartGradInner _ hdim.symm
      (Ψ := L.chart (R.subsequence i) ∘ c.symm) (w := p.2)
      ((hi.1.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp)) hqd hqd
      fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  have hProw (a : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      (X (L.subsequence (R.subsequence i))).radialPairingIntegrand (y (L.subsequence (R.subsequence
          i))) a (t (L.subsequence (R.subsequence i)) + p.1)
          (L.chart (R.subsequence i) (c.symm p.2)) =
        |gramOfForm (Bi i p.1 p.2) (fderiv ℝ (fun v => qR i (p.1, v)) p.2)
          (fderiv ℝ (fun v => fR a i (p.1, v)) p.2)| := by
    filter_upwards [hΨ] with i hi p hp
    have hz := hK'L hp.2
    have hσ := Icc_subset_Ioo h0 h1 hp.1
    have hqd := (hqsm _ p.1 hσ).mdifferentiableAt (by simp)
      (x := L.chart (R.subsequence i) (c.symm p.2))
    have hyd := (hrowsm _ a p.1 hσ).mdifferentiableAt (by simp)
      (x := L.chart (R.subsequence i) (c.symm p.2))
    exact congrArg abs (chartGradInner _ hdim.symm
      (Ψ := L.chart (R.subsequence i) ∘ c.symm) (w := p.2)
      ((hi.1.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp)) hqd hyd
      fun v hv => pullbackMetricCoefficients_pos _ (hi.2 _ hz) hv)
  -- the limit defects through `c.symm`
  have hHlim (p : ℝ × En) (hp : p ∈ B) :
      R.hessianDefect p.1 (c.symm p.2) =
        radJetNormSq (coordJet Binf (fun v => qL (p.1, v)) p.2)
          (fun a l => fderiv ℝ (fun v => fL a (p.1, v)) p.2 (basisVec l)) := by
    obtain ⟨F, hF, hFe⟩ := exists_smooth_germ hUo (hmem p hp)
      (hqlimsm p.1 (Icc_subset_Ioo h0 h1 hp.1))
    have hFe' : (fun v => F (c.symm v)) =ᶠ[𝓝 p.2] fun v => qL (p.1, v) :=
      (c.continuousAt_symm (hBt p hp)).eventually hFe
    have h := radialChartHessianFormula (E := En) L.metric (Ψ := c.symm) (q := F)
      (Y := fun a => R.coordinate a p.1) (w := p.2) finrank_euclideanSpace_fin.symm
      (hcs.contMDiffAt (c.open_target.mem_nhds (hBt p hp))) hF (fun a => hlimd a p hp)
      (hdetL p hp _)
    unfold RadialWindowGen.hessianDefect
    rw [← hessTensorAt_congr_of_eventuallyEq L.metric hFe, h, coordJet_congr _ hFe']
  have hElim (p : ℝ × En) (hp : p ∈ B) :
      R.energyDefect p.1 (c.symm p.2) =
        |gramOfForm (Binf p.2) (fderiv ℝ (fun v => qL (p.1, v)) p.2)
          (fderiv ℝ (fun v => qL (p.1, v)) p.2) - 4 * qL p| :=
    congrArg (fun r => |r - 4 * qL p|) (chartGradInner (E := En) L.metric (Ψ := c.symm)
      (w := p.2) finrank_euclideanSpace_fin.symm (hcz p hp) (hqlimd p hp) (hqlimd p hp)
      (hposL p hp))
  have hPlim (a : Fin k) (p : ℝ × En) (hp : p ∈ B) :
      R.pairingDefect a p.1 (c.symm p.2) =
        |gramOfForm (Binf p.2) (fderiv ℝ (fun v => qL (p.1, v)) p.2)
          (fderiv ℝ (fun v => fL a (p.1, v)) p.2)| :=
    congrArg abs (chartGradInner (E := En) L.metric (Ψ := c.symm)
      (w := p.2) finrank_euclideanSpace_fin.symm (hcz p hp) (hqlimd p hp) (hlimd a p hp)
      (hposL p hp))
  -- uniform convergence
  have hGT (q₀ : ℝ × En) (hq₀ : q₀ ∈ B) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × En) => Bi i p.1 p.2) (f := fun p => Binf p.2)
    (fun ε hε => (hG0 ε hε).mono fun i hi p hp => by rw [dist_eq_norm]; exact hi p hp)
    (hC0 q₀ hq₀)
  have hlT {FR : ℕ → ℝ × En → ℝ} {FL : ℝ × En → ℝ}
      (hD1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ p ∈ B,
        ‖fderiv ℝ (fun v => FR i (p.1, v)) p.2 - fderiv ℝ (fun v => FL (p.1, v)) p.2‖ ≤ ε)
      (hC : ContinuousOn (fun p : ℝ × En => fderiv ℝ (fun v => FL (p.1, v)) p.2) B)
      (q₀ : ℝ × En) (hq₀ : q₀ ∈ B) := tendsto_prod_nhdsWithin_of_uniform
    (F := fun i (p : ℝ × En) => fderiv ℝ (fun v => FR i (p.1, v)) p.2)
    (f := fun p => fderiv ℝ (fun v => FL (p.1, v)) p.2)
    (fun ε hε => (hD1 ε hε).mono fun i hi p hp => by rw [dist_eq_norm]; exact hi p hp)
    (hC q₀ hq₀)
  have hcG (q₀ : ℝ × En) (hq₀ : q₀ ∈ B) (l l' : En →L[ℝ] ℝ) :
      ContinuousAt (fun r : (En →L[ℝ] En →L[ℝ] ℝ) × (En →L[ℝ] ℝ) × (En →L[ℝ] ℝ) =>
        gramOfForm r.1 r.2.1 r.2.2) (Binf q₀.2, l, l') := by
    obtain ⟨eL, heL⟩ := exists_equiv_of_injective (Binf q₀.2)
      (injective_of_posGen (hposL q₀ hq₀))
    have hc' := continuousAt_gramOfForm eL l l'
    rw [heL] at hc'
    exact hc'
  have hHall : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (L.subsequence (R.subsequence i))).radialHessianIntegrand (y (L.subsequence
          (R.subsequence i))) (t (L.subsequence (R.subsequence i)) + p.1)
        (L.chart (R.subsequence i) (c.symm p.2)) - R.hessianDefect p.1 (c.symm p.2)| ≤ η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    obtain ⟨hT, hCw⟩ := tendsto_coordJet_of_uniformGen hq₀ hG0 hG1 hQ.1 hQ.2 hC0 hC1
      (hCs hqLs).1 (hCs hqLs).2
    have hYT := tendsto_pi_nhds.2 fun a => tendsto_fderiv_basisGen hq₀ (hD12 a).1 (hCs (hfLs a)).1
    have hYC : ContinuousWithinAt (fun p : ℝ × En => fun a (l : Fin n) =>
        fderiv ℝ (fun v => fL a (p.1, v)) p.2 (basisVec l)) B q₀ :=
      continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun l =>
        ((hCs (hfLs a)).1.clm_apply continuousOn_const) q₀ hq₀
    have h1 := tendsto_radJetNormSq hT hYT (hdetL q₀ hq₀ _)
    have h2 := (tendsto_radJetNormSq hCw.tendsto hYC.tendsto (hdetL q₀ hq₀ _)).comp
      (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      hHrow.prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hHlim p.2 hp2.2]
    exact hp1
  have hEall : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (L.subsequence (R.subsequence i))).radialEnergyIntegrand (y (L.subsequence (R.subsequence
          i))) (t (L.subsequence (R.subsequence i)) + p.1)
        (L.chart (R.subsequence i) (c.symm p.2)) - R.energyDefect p.1 (c.symm p.2)| ≤ η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    have hc' := hcG q₀ hq₀ (fderiv ℝ (fun v => qL (q₀.1, v)) q₀.2)
      (fderiv ℝ (fun v => qL (q₀.1, v)) q₀.2)
    have hqT := tendsto_prod_nhdsWithin_of_uniform (F := qR) (f := qL)
      (fun ε hε => (hq0 ε hε).mono fun i hi p hp => by rw [Real.dist_eq]; exact hi p hp)
      (hqLc q₀ hq₀)
    have hl := hlT hQ.1 (hCs hqLs).1 q₀ hq₀
    have h1 := ((hc'.tendsto.comp ((hGT q₀ hq₀).prodMk_nhds (hl.prodMk_nhds hl))).sub
      (hqT.const_mul 4)).abs
    have h2 := (((hc'.tendsto.comp ((hC0 q₀ hq₀).tendsto.prodMk_nhds
      (((hCs hqLs).1 q₀ hq₀).tendsto.prodMk_nhds ((hCs hqLs).1 q₀ hq₀).tendsto))).sub
      ((hqLc q₀ hq₀).tendsto.const_mul 4)).abs).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      hErow.prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hElim p.2 hp2.2]
    exact hp1
  have hPall (a : Fin k) : ∀ᶠ i in atTop, ∀ p ∈ B,
      |(X (L.subsequence (R.subsequence i))).radialPairingIntegrand (y (L.subsequence
          (R.subsequence i))) a (t (L.subsequence (R.subsequence i)) + p.1)
        (L.chart (R.subsequence i) (c.symm p.2)) - R.pairingDefect a p.1 (c.symm p.2)| ≤
        η := by
    refine eventually_forall_of_local_within hBc fun q₀ hq₀ => ?_
    have hc' := hcG q₀ hq₀ (fderiv ℝ (fun v => qL (q₀.1, v)) q₀.2)
      (fderiv ℝ (fun v => fL a (q₀.1, v)) q₀.2)
    have hl := hlT hQ.1 (hCs hqLs).1 q₀ hq₀
    have hla := hlT (hD12 a).1 (hCs (hfLs a)).1 q₀ hq₀
    have h1 := (hc'.tendsto.comp ((hGT q₀ hq₀).prodMk_nhds (hl.prodMk_nhds hla))).abs
    have h2 := ((hc'.tendsto.comp ((hC0 q₀ hq₀).tendsto.prodMk_nhds
      (((hCs hqLs).1 q₀ hq₀).tendsto.prodMk_nhds
        ((hCs (hfLs a)).1 q₀ hq₀).tendsto))).abs).comp (tendsto_snd (f := (atTop : Filter ℕ)))
    refine exists_nhdsWithin_of_eventually_prod ?_
    filter_upwards [eventually_abs_sub_le_of_tendsto h1 h2 hη,
      (hProw a).prod_mk (eventually_mem_nhdsWithin (s := B) (a := q₀))] with p hp1 hp2
    rw [hp2.1 p.2 hp2.2, hPlim a p.2 hp2.2]
    exact hp1
  filter_upwards [hHall, hEall, eventually_all.mpr hPall] with i hH hE hP σ hσ x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨hH (σ, z) ⟨hσ, hz⟩, hE (σ, z) ⟨hσ, hz⟩, fun a => hP a (σ, z) ⟨hσ, hz⟩⟩

end Integrand

end RadialChartIntegrandGen
end RicciFlow.Bamler.Structure
