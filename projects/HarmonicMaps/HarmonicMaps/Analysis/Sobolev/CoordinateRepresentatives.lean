/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CoordinateSlices
import HarmonicMaps.Analysis.Sobolev.SummableApproximation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import DifferentialGeometry.Analysis.Integration.Lp.Curry
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Agmon
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# One coordinate representative and its original normal sections

One smooth approximation retains the original graph and identifies its literal
limit on every affine coordinate hyperplane. Actual bulk graph convergence
identifies the specified continuous normal section at every interval depth.
No every-depth tangential Sobolev assertion is made.

Source: Chapter3 V145, l:minimizing:normal_limits_good_slices; V144,
p:minimizing:common_coordinate_representative.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))

/-- Summable actual smooth H1 graph increments give summable L2 increments
of the literal slices at EVERY depth of a positive closed axial interval.
Both endpoints are included, and no fiber convergence is an input. -/
theorem summable_eLpNorm_smooth_slices
    {v : ℕ → E' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hvalue : (∑' n, eLpNorm (v (n + 1) - v n) 2
      (volume : Measure E')) ≠ ∞)
    (hnormal : (∑' n, eLpNorm (fun x =>
      fderiv ℝ (v (n + 1)) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (v n) x (EuclideanSpace.single 0 1)) 2
      (volume : Measure E')) ≠ ∞)
    {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∀ n, MemLp (fun y : E =>
      v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume) ∧
    (∑' n, eLpNorm (fun y : E =>
      v (n + 1) ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
        v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume) ≠ ∞ := by
  let Δ : ℕ → E' → ℝ := fun n => v (n + 1) - v n
  let N : ℕ → E' → ℝ := fun n x =>
    fderiv ℝ (v (n + 1)) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (v n) x (EuclideanSpace.single 0 1)
  have hΔ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Δ n) := (hv (n + 1)).sub (hv n)
  have hΔc (n : ℕ) : HasCompactSupport (Δ n) := (hc (n + 1)).sub (hc n)
  let hw (n : ℕ) : MemW1pWitness 2 (Δ n) univ :=
    MemW1pWitness.ofContDiffHasCompactSupport (hΔ n) (hΔc n)
  have hnormal_eq (n : ℕ) : (fun x => (hw n).weakGrad x 0) = N n := by
    funext x
    change fderiv ℝ (v (n + 1) - v n) x (EuclideanSpace.single 0 1) = _
    rw [fderiv_sub ((hv (n + 1)).differentiable (by simp) x)
      ((hv n).differentiable (by simp) x)]
    rfl
  let A : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun y : E =>
    Δ n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume
  have hAmem (n : ℕ) : MemLp (fun y : E =>
      Δ n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume :=
    ((hw n).memLp_slice_and_norm_le_of_continuous (hΔ n).continuous hT ht).1
  have hAbound (n : ℕ) : (A n).toReal ≤
      (1 + T⁻¹) * (eLpNorm (Δ n) 2 (volume : Measure E')).toReal +
        (eLpNorm (N n) 2 (volume : Measure E')).toReal := by
    have h := ((hw n).memLp_slice_and_norm_le_of_continuous
      (hΔ n).continuous hT ht).2
    rwa [hnormal_eq n] at h
  have hAsum : Summable (fun n => (A n).toReal) :=
    Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) hAbound
      (((ENNReal.summable_toReal hvalue).mul_left (1 + T⁻¹)).add
        (ENNReal.summable_toReal hnormal))
  have hAfinite (n : ℕ) : A n ≠ ∞ := (hAmem n).eLpNorm_ne_top
  constructor
  · intro n
    let hn : MemW1pWitness 2 (v n) univ :=
      MemW1pWitness.ofContDiffHasCompactSupport (hv n) (hc n)
    exact (hn.memLp_slice_and_norm_le_of_continuous (hv n).continuous hT ht).1
  · have hs := hAsum.tsum_ofReal_ne_top
    have heq (n : ℕ) : ENNReal.ofReal (A n).toReal = A n :=
      ENNReal.ofReal_toReal (hAfinite n)
    have hs' : (∑' n, A n) ≠ ∞ := by
      simpa only [heq] using hs
    simpa only [A, Δ, Pi.sub_apply] using hs'

/-- An actual compact bulk H1 map admits ONE smooth sequence whose canonical
pointwise representative has the literal L2 slice limit at every nonnegative
depth. The endpoint interval is arbitrary; no sequence is chosen per depth. -/
theorem MemW1pWitness.exists_smooth_all_nonneg_depth_representative
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u) :
    ∃ v : ℕ → E' → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ HasCompactSupport (v n)) ∧
      StronglyMeasurable (fun x => limUnder atTop (fun n => v n x)) ∧
      ((fun x => limUnder atTop (fun n => v n x)) =ᵐ[volume] u) ∧
      ∀ T : ℝ, 0 < T → ∀ t ∈ Icc (0 : ℝ) T,
        MemLp (fun y : E => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) 2 volume ∧
        Tendsto (fun n => eLpNorm (fun y : E =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
            limUnder atTop (fun j =>
              v j ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) 2 volume)
          atTop (𝓝 0) ∧
        ∀ᵐ y : E ∂volume, Tendsto (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) atTop
          (𝓝 (limUnder atTop (fun n =>
            v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))))) := by
  obtain ⟨v, hv, _, hsum, _, hgrad, hm, heq⟩ :=
    hu.exists_summable_smooth_sequence hucpt
  refine ⟨v, hv, hm, heq, ?_⟩
  intro T hT t ht
  obtain ⟨hvm, hsumSlice⟩ := summable_eLpNorm_smooth_slices
    (fun n => (hv n).1) (fun n => (hv n).2) hsum (hgrad 0).1 hT ht
  exact memLp_limUnder_of_summable_eLpNorm_sub (by norm_num) hvm hsumSlice

end DeGiorgi
end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))

/-- The SAME smooth sequence with summable bulk value and all coordinate
 derivative increments has summable literal L2 slice increments in every
 translated coordinate frame. This fixed-sequence interface lets callers retain
 the original graph convergence and original weak derivatives without choosing
 a second sequence. No convergence on lower-dimensional intersections is asserted. -/
theorem summable_eLpNorm_smooth_slices_in_coordinate_frame
    {v : ℕ → E' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hvalue : (∑' n, eLpNorm (v (n + 1) - v n) 2
      (volume : Measure E')) ≠ ∞)
    (hgrad : ∀ i : Fin (d + 1), (∑' n, eLpNorm (fun x =>
      fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
        fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
      (volume : Measure E')) ≠ ∞)
    (b : E') (σ : Equiv.Perm (Fin (d + 1)))
    {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    (∀ n, MemLp (fun y : E =>
      v n (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) 2 volume) ∧
    (∑' n, eLpNorm (fun y : E =>
      v (n + 1) (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) -
        v n (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) 2 volume) ≠ ∞ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  let A : E' ≃ₜ E' := e.toHomeomorph.trans (Homeomorph.addLeft b)
  let z : ℕ → E' → ℝ := fun n x => v n (A x)
  have hA : MeasurePreserving A (volume : Measure E') volume :=
    (measurePreserving_add_left volume b).comp e.measurePreserving
  have hz (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (z n) :=
    (hv n).comp (contDiff_const.add e.contDiff)
  have hzc (n : ℕ) : HasCompactSupport (z n) := (hc n).comp_homeomorph A
  have he0 : e (EuclideanSpace.single 0 1) = EuclideanSpace.single (σ 0) 1 :=
    EuclideanSpace.piLpCongrLeft_single σ 0 1
  have hzderiv (n : ℕ) (x : E') :
      fderiv ℝ (z n) x (EuclideanSpace.single 0 1) =
        fderiv ℝ (v n) (A x) (EuclideanSpace.single (σ 0) 1) := by
    have hAd : HasFDerivAt (fun y : E' => b + e y)
        e.toContinuousLinearEquiv.toContinuousLinearMap x := by
      simpa only [Pi.add_apply, zero_add] using!
        (hasFDerivAt_const (𝕜 := ℝ) b x).add e.hasFDerivAt
    have hchain := (((hv n).differentiable (by simp) (A x)).hasFDerivAt.comp x hAd)
    have hdf : fderiv ℝ (z n) x =
        (fderiv ℝ (v n) (A x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap :=
      hchain.fderiv
    rw [hdf]
    change fderiv ℝ (v n) (A x) (e (EuclideanSpace.single 0 1)) = _
    rw [he0]
  have hzvalue : (∑' n, eLpNorm (z (n + 1) - z n) 2
      (volume : Measure E')) ≠ ∞ := by
    have heq (n : ℕ) : eLpNorm (z (n + 1) - z n) 2 (volume : Measure E') =
        eLpNorm (v (n + 1) - v n) 2 (volume : Measure E') :=
      eLpNorm_comp_measurePreserving
        ((hv (n + 1)).continuous.sub (hv n).continuous).aestronglyMeasurable hA
    simpa only [heq] using hvalue
  have hznormal : (∑' n, eLpNorm (fun x =>
      fderiv ℝ (z (n + 1)) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (z n) x (EuclideanSpace.single 0 1)) 2
      (volume : Measure E')) ≠ ∞ := by
    have heq (n : ℕ) : eLpNorm (fun x =>
        fderiv ℝ (z (n + 1)) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (z n) x (EuclideanSpace.single 0 1)) 2 (volume : Measure E') =
        eLpNorm (fun x =>
          fderiv ℝ (v (n + 1)) x (EuclideanSpace.single (σ 0) 1) -
            fderiv ℝ (v n) x (EuclideanSpace.single (σ 0) 1)) 2
          (volume : Measure E') := by
      simp_rw [hzderiv]
      have hcont : Continuous (fun x : E' =>
          fderiv ℝ (v (n + 1)) x (EuclideanSpace.single (σ 0) 1) -
            fderiv ℝ (v n) x (EuclideanSpace.single (σ 0) 1)) :=
        (((hv (n + 1)).continuous_fderiv (by simp)).clm_apply continuous_const).sub
          (((hv n).continuous_fderiv (by simp)).clm_apply continuous_const)
      simpa only [Function.comp_apply] using!
        (eLpNorm_comp_measurePreserving (p := 2) hcont.aestronglyMeasurable hA)
    simpa only [heq] using hgrad (σ 0)
  exact summable_eLpNorm_smooth_slices hz hzc hzvalue hznormal hT ht

/-- A compact bulk H1 witness has one smooth approximation sequence and one
literal measurable representative valid in every translated coordinate frame.
In particular the first and second coordinate slicings use the SAME sequence
and the SAME representative. No common edge trace is assumed or concluded. -/
theorem MemW1pWitness.exists_smooth_coordinate_representative
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u) :
    ∃ v : ℕ → E' → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ HasCompactSupport (v n)) ∧
      StronglyMeasurable (fun x => limUnder atTop (fun n => v n x)) ∧
      ((fun x => limUnder atTop (fun n => v n x)) =ᵐ[volume] u) ∧
      ∀ (b : E') (σ : Equiv.Perm (Fin (d + 1))) (T : ℝ), 0 < T →
        ∀ t ∈ Icc (0 : ℝ) T,
        let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
        MemLp (fun y : E => limUnder atTop (fun n =>
          v n (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y))))) 2 volume ∧
        Tendsto (fun n => eLpNorm (fun y : E =>
          v n (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) -
            limUnder atTop (fun j =>
              v j (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y))))) 2 volume)
          atTop (𝓝 0) ∧
        ∀ᵐ y : E ∂volume, Tendsto (fun n =>
          v n (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) atTop
          (𝓝 (limUnder atTop (fun n =>
            v n (b + e ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))))) := by
  obtain ⟨v, hv, _, hsum, _, hgrad, hm, heq⟩ :=
    hu.exists_summable_smooth_sequence hucpt
  refine ⟨v, hv, hm, heq, ?_⟩
  intro b σ T hT t ht
  obtain ⟨hvm, hsumSlice⟩ := summable_eLpNorm_smooth_slices_in_coordinate_frame
    (fun n => (hv n).1) (fun n => (hv n).2) hsum (fun i => (hgrad i).1) b σ hT ht
  exact memLp_limUnder_of_summable_eLpNorm_sub (by norm_num) hvm hsumSlice

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "H" => Lp ℝ 2 (volume : Measure E)

/-- A fixed smooth sequence converging in the original bulk value and normal
weak-gradient norms converges uniformly in the canonical axial sections.
When its graph increments are summable, its SAME literal limUnder agrees
with the specified original H1 section at EVERY depth. The supplied section
identities are actual a.e. value/gradient identities, not a trace-limit input. -/
theorem MemW1pWitness.exists_uniform_axial_sections_eq_limUnder
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ)
    {v : ℕ → E' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hvalue : Tendsto (fun n => eLpNorm (v n - u) 2
      (volume : Measure E')) atTop (𝓝 0))
    (hnormal : Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (v n) x (EuclideanSpace.single 0 1) - hu.weakGrad x 0) 2
      (volume : Measure E')) atTop (𝓝 0))
    (hsumValue : (∑' n, eLpNorm (v (n + 1) - v n) 2
      (volume : Measure E')) ≠ ∞)
    (hsumNormal : (∑' n, eLpNorm (fun x =>
      fderiv ℝ (v (n + 1)) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (v n) x (EuclideanSpace.single 0 1)) 2
      (volume : Measure E')) ≠ ∞)
    {T : ℝ} (hT : 0 < T) (w : timeH1 H T)
    (hw : ∀ᵐ t ∂timeMeasure T, (w.toFun t : E → ℝ) =ᵐ[volume]
      fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))
    (hd : ∀ᵐ t ∂timeMeasure T, (w.deriv t : E → ℝ) =ᵐ[volume]
      fun y => hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) 0) :
    ∃ W : ℕ → timeH1 H T,
      (∀ n, ∀ t ∈ Icc (0 : ℝ) T, ((W n).toFun t : E → ℝ) =ᵐ[volume]
        fun y => v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) ∧
      (∀ n, ∀ᵐ t ∂timeMeasure T, ((W n).deriv t : E → ℝ) =ᵐ[volume]
        fun y => fderiv ℝ (v n) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
          (EuclideanSpace.single 0 1)) ∧
      TendstoUniformlyOn (fun n => (W n).toFun) w.toFun atTop (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, (w.toFun t : E → ℝ) =ᵐ[volume]
        fun y => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) := by
  classical
  let N : ℕ → E' → ℝ := fun n x =>
    fderiv ℝ (v n) x (EuclideanSpace.single 0 1)
  have hvm (n : ℕ) : MemLp (v n) 2 (volume : Measure E') :=
    (hv n).continuous.memLp_of_hasCompactSupport (hc n)
  have hNm (n : ℕ) : MemLp (N n) 2 (volume : Measure E') :=
    (((hv n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hc n).fderiv_apply (𝕜 := ℝ) _)
  have hum : MemLp u 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hgm : MemLp (fun x : E' => hu.weakGrad x 0) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp 0
  have hsections (n : ℕ) : ∃ wn : timeH1 H T,
      (∀ t ∈ Icc (0 : ℝ) T, (wn.toFun t : E → ℝ) =ᵐ[volume]
        fun y => v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) ∧
      (∀ᵐ t ∂timeMeasure T, (wn.deriv t : E → ℝ) =ᵐ[volume]
        fun y => N n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) := by
    let hvn : MemW1pWitness 2 (v n) univ :=
      MemW1pWitness.ofContDiffHasCompactSupport (hv n) (hc n)
    obtain ⟨wn, hval, hgrad, _, _⟩ :=
      hvn.exists_axial_timeH1_of_continuous (hv n).continuous hT
    exact ⟨wn, hval, hgrad⟩
  choose W hWval hWderiv using hsections
  have hWvalue (n : ℕ) : ∀ᵐ t ∂timeMeasure T, ((W n).toFunL2 t : E → ℝ) =ᵐ[volume]
      fun y => v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) := by
    filter_upwards [coeFn_ofContinuousOn (W n).continuousOn_toFun,
      ae_restrict_mem measurableSet_Icc] with t ht htm
    change (W n).toFunL2 t = (W n).toFun t at ht
    rw [ht]
    exact hWval n t htm
  have hwvalue : ∀ᵐ t ∂timeMeasure T, (w.toFunL2 t : E → ℝ) =ᵐ[volume]
      fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) := by
    filter_upwards [coeFn_ofContinuousOn w.continuousOn_toFun, hw] with t ht hut
    change w.toFunL2 t = w.toFun t at ht
    rw [ht]
    exact hut
  have hvalues : Tendsto (fun n => (W n).toFunL2) atTop (𝓝 w.toFunL2) :=
    tendsto_timeL2_of_tendsto_eLpNorm_of_ae_slices hvm hum hWvalue hwvalue hvalue
  have hderivs : Tendsto (fun n => (W n).deriv) atTop (𝓝 w.deriv) :=
    tendsto_timeL2_of_tendsto_eLpNorm_of_ae_slices hNm hgm hWderiv hd hnormal
  have huniform :=
    timeH1.tendstoUniformlyOn_toFun_of_tendsto_L2_deriv hT hvalues hderivs
  refine ⟨W, hWval, hWderiv, huniform, ?_⟩
  intro t ht
  obtain ⟨hmem, hsum⟩ := summable_eLpNorm_smooth_slices hv hc hsumValue hsumNormal hT ht
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun n => (W n).toFun t) (w.toFun t)).mp (huniform.tendsto_at ht)
  have hactual : Tendsto (fun n => eLpNorm (fun y : E =>
      v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) - w.toFun t y)
      2 volume) atTop (𝓝 0) := by
    apply hlim.congr'
    exact Eventually.of_forall fun n =>
      eLpNorm_congr_ae ((hWval n t ht).sub EventuallyEq.rfl)
  exact (limUnder_ae_eq_of_summable_eLpNorm_sub
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hmem (Lp.memLp (w.toFun t)) hsum hactual).symm

end DeGiorgi
end
