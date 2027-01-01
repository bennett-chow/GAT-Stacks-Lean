/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Integral.DivergenceForm
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import DifferentialGeometry.Analysis.Integration.Lp.Lipschitz

/-!
# A weighted gradient pairing against a locally Lipschitz function

Euclidean integration by parts used by the chart step of the pairing monotonicity for Lipschitz
viscosity heat subsolutions (`RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitzChart`).

## Results

* `integrable_of_continuousOn_of_eq_zero_off`: a function continuous on an open set and vanishing
  off a compact subset of it is integrable.
* `sum_integral_weighted_lineDeriv_mul_fderiv_eq`: for symmetric coefficients `A` and a weight
  `ρ` with `Σ_i ∂_{v_i}(A_{ij} ρ) = -b_j ρ`, a locally Lipschitz `w` and a compactly supported
  `C²` function `f`,
  `Σ_{ij} ∫ A_{ij} ρ ∂_{v_j} w ∂_{v_i} f`
  `= -∫ w ρ (Σ_{ij} A_{ij} ∂_{v_i}∂_{v_j} f - Σ_k b_k ∂_{v_k} f)`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `integral_mul_fderiv_eq_neg_lineDeriv_mul'` from
private `integral_mul_fderiv_eq_neg_lineDeriv_mul` in
`Analysis/Integration/Integral/DivergenceForm.lean`. Changes: copied under a primed name.
-/

open Set Filter MeasureTheory
open DifferentialGeometry
open scoped Topology ContDiff

noncomputable section

namespace RicciFlow.Analysis.LipschitzWeightedPairing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A function continuous on an open set `Ω` and vanishing off a compact subset of `Ω` is
integrable for every measure finite on compact sets. -/
theorem integrable_of_continuousOn_of_eq_zero_off {μ : Measure F} [IsFiniteMeasureOnCompacts μ]
    {Ω K : Set F} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {φ : F → ℝ}
    (hφ : ContinuousOn φ Ω) (hz : ∀ x ∉ K, φ x = 0) : Integrable φ μ := by
  have hs : tsupport φ ⊆ K :=
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hK.isClosed
  exact (hφ.continuous_of_tsupport_subset hΩ (hs.trans hKΩ)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK hz)

/-- Integration by parts against a locally Lipschitz function, whole-space form. -/
private theorem integral_mul_fderiv_eq_neg_lineDeriv_mul' {μ : Measure F} [μ.IsAddHaarMeasure]
    {u ψ : F → ℝ} {Ω : Set F} (hu : LocallyLipschitzOn Ω u)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (v : F) :
    (∫ x, u x * fderiv ℝ ψ x v ∂μ) = -∫ x, lineDeriv ℝ u x v * ψ x ∂μ := by
  have h := Analysis.integral_mul_fderiv_eq_neg_lineDeriv_mul_of_locallyLipschitzOn (μ := μ) hu
    hψ hψc hψs v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · exact h
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => hx (hψs h)), mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hψs h)), zero_apply,
      mul_zero]

/-- **The weighted gradient pairing in trace form.** Let `A i j ρ` be `C¹` on an open set `Ω`
with `A` symmetric and with divergence `Σ_i ∂_{v_i}(A i j ρ) = -b j ρ` on `Ω`. For `w` locally
Lipschitz on `Ω` and `f` a `C²` function compactly supported in `Ω`,
`Σ_{ij} ∫ A_{ij} ρ ∂_{v_j} w ∂_{v_i} f`
`= -∫ w ρ (Σ_{ij} A_{ij} ∂_{v_i}∂_{v_j} f - Σ_k b_k ∂_{v_k} f)`. -/
theorem sum_integral_weighted_lineDeriv_mul_fderiv_eq {ι : Type*} [Fintype ι]
    {μ : Measure F} [μ.IsAddHaarMeasure] {Ω : Set F} (hΩ : IsOpen Ω)
    {w : F → ℝ} (hw : LocallyLipschitzOn Ω w) {A : ι → ι → F → ℝ} {ρ : F → ℝ} {b : ι → F → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x => A i j x * ρ x) Ω) (hsymm : ∀ i j x, A i j x = A j i x)
    (v : ι → F)
    (hdiv : ∀ x ∈ Ω, ∀ j, (∑ i, fderiv ℝ (fun y => A i j y * ρ y) x (v i)) + b j x * ρ x = 0)
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ω) :
    (∑ i, ∑ j, ∫ x, (A i j x * ρ x) * lineDeriv ℝ w x (v j) * fderiv ℝ f x (v i) ∂μ) =
      -∫ x, w x * ρ x * ((∑ i, ∑ j, A i j x * fderiv ℝ (fderiv ℝ f) x (v i) (v j)) -
        ∑ k, b k x * fderiv ℝ f x (v k)) ∂μ := by
  classical
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfi (i : ι) : ContDiff ℝ 1 (fun y => fderiv ℝ f y (v i)) := hf1.clm_apply contDiff_const
  let G : ι → F → ℝ := fun j y => ∑ i, A i j y * ρ y * fderiv ℝ f y (v i)
  have hGsupp (j : ι) : tsupport (G j) ⊆ tsupport f := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport f)
    by_contra hyf
    apply hy
    simp only [G, fderiv_of_notMem_tsupport ℝ hyf, zero_apply, mul_zero,
      Finset.sum_const_zero]
  have hGc (j : ι) : HasCompactSupport (G j) :=
    hfc.of_isClosed_subset (isClosed_tsupport _) (hGsupp j)
  have hG (j : ι) : ContDiff ℝ 1 (G j) :=
    (ContDiffOn.sum fun i _ => (hA i j).mul (hfi i).contDiffOn).contDiff_of_tsupport_subset hΩ
      ((hGsupp j).trans hfs)
  -- the pointwise divergence of `G`
  have hAρsymm (i j : ι) : (fun y => A i j y * ρ y) = fun y => A j i y * ρ y := by
    funext y
    rw [hsymm i j y]
  have hGd (j : ι) (x : F) (hx : x ∈ Ω) : fderiv ℝ (G j) x (v j) =
      ∑ i, (A i j x * ρ x * fderiv ℝ (fderiv ℝ f) x (v j) (v i) +
        fderiv ℝ f x (v i) * fderiv ℝ (fun y => A j i y * ρ y) x (v j)) := by
    have hd : HasFDerivAt (G j) (∑ i, ((A i j x * ρ x) •
        (fderiv ℝ (fderiv ℝ f) x).flip (v i) +
          fderiv ℝ f x (v i) • fderiv ℝ (fun y => A i j y * ρ y) x)) x := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h1 : HasFDerivAt (fun y => A i j y * ρ y) (fderiv ℝ (fun y => A i j y * ρ y) x) x :=
        (((hA i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun y => fderiv ℝ f y (v i))
          ((fderiv ℝ (fderiv ℝ f) x).flip (v i)) x := by
        have h := ((hf1.differentiable (by norm_num)) x).hasFDerivAt.clm_apply
          (hasFDerivAt_const (v i) x)
        simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
      exact h1.mul h2
    rw [hd.fderiv]
    simp only [sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAρsymm i j]
  have hpt (x : F) (hx : x ∈ Ω) : ∑ j, fderiv ℝ (G j) x (v j) =
      ρ x * ((∑ i, ∑ j, A i j x * fderiv ℝ (fderiv ℝ f) x (v i) (v j)) -
        ∑ k, b k x * fderiv ℝ f x (v k)) := by
    rw [Finset.sum_congr rfl fun j _ => hGd j x hx]
    simp only [Finset.sum_add_distrib]
    have hP : ∑ j, ∑ i, A i j x * ρ x * fderiv ℝ (fderiv ℝ f) x (v j) (v i) =
        ρ x * ∑ i, ∑ j, A i j x * fderiv ℝ (fderiv ℝ f) x (v i) (v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsymm i j x]
      ring
    have hQ : ∑ j, ∑ i, fderiv ℝ f x (v i) * fderiv ℝ (fun y => A j i y * ρ y) x (v j) =
        -(ρ x * ∑ k, b k x * fderiv ℝ f x (v k)) := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      linear_combination (fderiv ℝ f x (v i)) * hdiv x hx i
    rw [hP, hQ]
    ring
  -- integrability
  have hts (i j : ι) : tsupport (fun x => A i j x * ρ x * fderiv ℝ f x (v i)) ⊆ Ω :=
    (tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (v i))).trans hfs
  have hcs (i j : ι) : HasCompactSupport (fun x => A i j x * ρ x * fderiv ℝ f x (v i)) :=
    (hfc.fderiv_apply ℝ (v i)).mul_left
  have hcont (i j : ι) : Continuous fun x => A i j x * ρ x * fderiv ℝ f x (v i) :=
    ((hA i j).continuousOn.mul (hfi i).continuous.continuousOn).continuous_of_tsupport_subset hΩ
      (hts i j)
  have hint (i j : ι) :
      Integrable (fun x => (A i j x * ρ x) * lineDeriv ℝ w x (v j) * fderiv ℝ f x (v i)) μ := by
    have h : Integrable (fun x => lineDeriv ℝ w x (v j) * (A i j x * ρ x * fderiv ℝ f x (v i)))
        μ := hw.integrable_lineDeriv_mul_of_hasCompactSupport (hcont i j) (hcs i j) (hts i j) (v j)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hint' (j : ι) : Integrable (fun x => w x * fderiv ℝ (G j) x (v j)) μ :=
    ((hw.continuousOn.mul (((hG j).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).continuousOn).continuous_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (v j)).trans
          ((hGsupp j).trans hfs)))).integrable_of_hasCompactSupport
      ((hGc j).fderiv_apply ℝ (v j)).mul_left
  -- assembly
  have hstep1 : (∑ i, ∑ j, ∫ x, (A i j x * ρ x) * lineDeriv ℝ w x (v j) * fderiv ℝ f x (v i) ∂μ) =
      ∑ j, ∫ x, lineDeriv ℝ w x (v j) * G j x ∂μ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_finsetSum _ fun i _ => hint i j]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hstep2 : ∑ j, ∫ x, lineDeriv ℝ w x (v j) * G j x ∂μ =
      -∑ j, ∫ x, w x * fderiv ℝ (G j) x (v j) ∂μ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_fderiv_eq_neg_lineDeriv_mul' (μ := μ) hw (hG j) (hGc j)
      ((hGsupp j).trans hfs) (v j), neg_neg]
  have hstep3 : ∑ j, ∫ x, w x * fderiv ℝ (G j) x (v j) ∂μ =
      ∫ x, w x * ρ x * ((∑ i, ∑ j, A i j x * fderiv ℝ (fderiv ℝ f) x (v i) (v j)) -
        ∑ k, b k x * fderiv ℝ f x (v k)) ∂μ := by
    rw [← integral_finsetSum _ fun j _ => hint' j]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω
    · simp only [← Finset.mul_sum, hpt x hx]
      ring
    · have hxf : x ∉ tsupport f := fun h => hx (hfs h)
      have h1 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hxf
      have h2 : fderiv ℝ (fderiv ℝ f) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hxf (tsupport_fderiv_subset ℝ h))
      have h3 (j : ι) : fderiv ℝ (G j) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hxf (hGsupp j h))
      simp only [h1, h2, h3, zero_apply, mul_zero, Finset.sum_const_zero,
        sub_zero]
  rw [hstep1, hstep2, hstep3]

end RicciFlow.Analysis.LipschitzWeightedPairing
