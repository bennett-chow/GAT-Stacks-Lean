/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialGraph
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDerivativeProduct
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import HarmonicMaps.MeasureTheory.LpRepresentatives
import HarmonicMaps.Analysis.TimeSobolev.Sections

/-!
# Actual bulk Sobolev slices and continuous normal representatives

Almost every slice has the original tangential weak gradient. The normal
section retains the original normal derivative, its fundamental theorem and
sharp local displacement bound. Continuous actual values identify every slice.

Source: Chow--Jiang--Naber, Chapter3, V144 working revision,
`l:minimizing:bulk_h1_slices` and `e:minimizing:bulk_normal_displacement`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))

private theorem slicing_split_symm_measurePreserving :
    MeasurePreserving (EuclideanSpace.finSuccEquivProd d).symm
      ((volume : Measure ℝ).prod (volume : Measure E)) volume := by
  have h : MeasurePreserving
      (EuclideanSpace.finSuccEquivProd d).toHomeomorph.toMeasurableEquiv
      volume ((volume : Measure ℝ).prod (volume : Measure E)) :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  exact h.symm

private theorem ae_slice_weakPartial_of_L2_limit (i : Fin d)
    {F G : ℕ → ℝ × E → ℝ} {f g : ℝ × E → ℝ}
    (hF : ∀ n, MemLp (F n) 2 ((volume : Measure ℝ).prod (volume : Measure E)))
    (hG : ∀ n, MemLp (G n) 2 ((volume : Measure ℝ).prod (volume : Measure E)))
    (hf : MemLp f 2 ((volume : Measure ℝ).prod (volume : Measure E)))
    (hg : MemLp g 2 ((volume : Measure ℝ).prod (volume : Measure E)))
    (hFlim : Tendsto (fun n => eLpNorm (fun z => F n z - f z) 2
      ((volume : Measure ℝ).prod (volume : Measure E))) atTop (𝓝 0))
    (hGlim : Tendsto (fun n => eLpNorm (fun z => G n z - g z) 2
      ((volume : Measure ℝ).prod (volume : Measure E))) atTop (𝓝 0))
    (hweak : ∀ n, ∀ᵐ t ∂(volume : Measure ℝ),
      HasWeakPartialDeriv i (fun y => G n (t, y)) (fun y => F n (t, y)) univ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      HasWeakPartialDeriv i (fun y => g (t, y)) (fun y => f (t, y)) univ := by
  let μ : Measure (ℝ × E) := (volume : Measure ℝ).prod
    ((volume : Measure E).restrict univ)
  have hF' (n : ℕ) : MemLp (F n) 2 μ := by
    simpa only [μ, Measure.restrict_univ] using hF n
  have hG' (n : ℕ) : MemLp (G n) 2 μ := by
    simpa only [μ, Measure.restrict_univ] using hG n
  have hf' : MemLp f 2 μ := by simpa only [μ, Measure.restrict_univ] using hf
  have hg' : MemLp g 2 μ := by simpa only [μ, Measure.restrict_univ] using hg
  have hFlim' : Tendsto (fun n => (hF' n).toLp (F n)) atTop (𝓝 (hf'.toLp f)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF' f hf').mpr
    change Tendsto (fun n => eLpNorm (fun z => F n z - f z) 2 μ) atTop (𝓝 0)
    simpa only [μ, Measure.restrict_univ] using hFlim
  have hGlim' : Tendsto (fun n => (hG' n).toLp (G n)) atTop (𝓝 (hg'.toLp g)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG' g hg').mpr
    change Tendsto (fun n => eLpNorm (fun z => G n z - g z) 2 μ) atTop (𝓝 0)
    simpa only [μ, Measure.restrict_univ] using hGlim
  have hweak' (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ),
      HasWeakPartialDeriv i (fun y => (hG' n).toLp (G n) (t, y))
        (fun y => (hF' n).toLp (F n) (t, y)) univ := by
    have hFn := Measure.ae_ae_of_ae_prod (hF' n).coeFn_toLp
    have hGn := Measure.ae_ae_of_ae_prod (hG' n).coeFn_toLp
    filter_upwards [hweak n, hFn, hGn] with t ht hft hgt
    exact ht.congr_ae (Filter.EventuallyEq.symm hft) (Filter.EventuallyEq.symm hgt)
  have hclosed := ae_hasWeakPartialDeriv_of_tendsto_Lp (by norm_num :
    (2 : ℝ≥0∞) ≠ ⊤) i hFlim' hGlim' hweak'
  have hft := Measure.ae_ae_of_ae_prod hf'.coeFn_toLp
  have hgt := Measure.ae_ae_of_ae_prod hg'.coeFn_toLp
  filter_upwards [hclosed, hft, hgt] with t ht htf htg
  exact ht.congr_ae htf htg

private theorem smooth_slice_weakPartial {f : E' → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (i : Fin d) :
    HasWeakPartialDeriv i
      (fun y => fderiv ℝ f ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
        (EuclideanSpace.single i.succ 1))
      (fun y => f ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) univ := by
  let e := EuclideanSpace.finSuccEquivProd d
  have hs : ContDiff ℝ 1 (fun y : E => f (e.symm (t, y))) :=
    hf.comp (e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hdir : e.symm (0, EuclideanSpace.single i 1) =
      EuclideanSpace.single i.succ 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (EuclideanSpace.finSuccEquivProd_single_succ d i).symm
  have hd (y : E) :
      fderiv ℝ (fun z : E => f (e.symm (t, z))) y (EuclideanSpace.single i 1) =
        fderiv ℝ f (e.symm (t, y)) (EuclideanSpace.single i.succ 1) := by
    have hp : HasFDerivAt (fun z : E => (t, z))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) y :=
      (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    have hin := e.symm.hasFDerivAt.comp y hp
    have hout := (hf.differentiable one_ne_zero (e.symm (t, y))).hasFDerivAt
    have h := hout.comp y hin
    have hv := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h.fderiv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] at hv
    change fderiv ℝ (fun z : E => f (e.symm (t, z))) y (EuclideanSpace.single i 1) =
      fderiv ℝ f (e.symm (t, y)) (e.symm (0, EuclideanSpace.single i 1)) at hv
    rw [hdir] at hv
    exact hv
  have h := HasWeakPartialDeriv.of_contDiff (i := i) isOpen_univ hs
  simpa only [hd] using h

/-- Almost every axial slice of an actual compactly supported bulk H1 witness
has an actual H1 witness with exactly the original tangential gradient. -/
theorem MemW1pWitness.ae_exists_slice_of_hasCompactSupport
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ hs : MemW1pWitness 2
          (fun y : E => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) univ,
        hs.weakGrad = fun y => WithLp.toLp 2 (fun i : Fin d =>
          hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) i.succ) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let μ : Measure (ℝ × E) := (volume : Measure ℝ).prod (volume : Measure E)
  have he : MeasurePreserving e.symm μ volume := slicing_split_symm_measurePreserving
  have hum : MemLp u 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hug (i : Fin d) : MemLp (fun x => hu.weakGrad x i.succ) 2
      (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i.succ
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v : ℕ → E' → ℝ := fun n => mollifyEps (hε n) u
  have hv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) :=
    mollifyEps_contDiff (hε n) (hum.locallyIntegrable (by norm_num))
  have hvc (n : ℕ) : HasCompactSupport (v n) :=
    mollifyEps_hasCompactSupport (hε n) hucpt
  have hvm (n : ℕ) : MemLp (v n) 2 (volume : Measure E') :=
    (hv n).continuous.memLp_of_hasCompactSupport (hvc n)
  let g : ℕ → Fin d → E' → ℝ := fun n i x =>
    fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1)
  have hgm (n : ℕ) (i : Fin d) : MemLp (g n i) 2 (volume : Measure E') := by
    have hc : Continuous (g n i) :=
      ((hv n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport ((hvc n).fderiv_apply (𝕜 := ℝ) _)
  have hvalue := (hum.comp_measurePreserving he).prodMk_left
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hgrad := ae_all_iff.mpr fun i : Fin d =>
    ((hug i).comp_measurePreserving he).prodMk_left (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hweak : ∀ i : Fin d, ∀ᵐ t ∂(volume : Measure ℝ),
      HasWeakPartialDeriv i (fun y => hu.weakGrad (e.symm (t, y)) i.succ)
        (fun y => u (e.symm (t, y))) univ := by
    intro i
    apply ae_slice_weakPartial_of_L2_limit i
      (fun n => (hvm n).comp_measurePreserving he)
      (fun n => (hgm n i).comp_measurePreserving he)
      (hum.comp_measurePreserving he) ((hug i).comp_measurePreserving he)
    · have hlim := tendsto_eLpNorm_mollifyEps_sub_of_memLp hum hε hεlim
      have heq (n : ℕ) :
          eLpNorm (fun z : ℝ × E => v n (e.symm z) - u (e.symm z)) 2 μ =
            eLpNorm (fun x : E' => v n x - u x) 2 volume :=
        eLpNorm_comp_measurePreserving ((hvm n).sub hum).aestronglyMeasurable he
      change Tendsto (fun n => eLpNorm
        (fun z : ℝ × E => v n (e.symm z) - u (e.symm z)) 2 μ) atTop (𝓝 0)
      simp_rw [heq]
      exact hlim
    · have hlim := tendsto_eLpNorm_partial_mollifyEps_sub_weakGrad hu hε hεlim i.succ
      have heq (n : ℕ) :
          eLpNorm (fun z : ℝ × E => g n i (e.symm z) -
            hu.weakGrad (e.symm z) i.succ) 2 μ =
            eLpNorm (fun x : E' => g n i x - hu.weakGrad x i.succ) 2 volume :=
        eLpNorm_comp_measurePreserving ((hgm n i).sub (hug i)).aestronglyMeasurable he
      change Tendsto (fun n => eLpNorm (fun z : ℝ × E =>
        g n i (e.symm z) - hu.weakGrad (e.symm z) i.succ) 2 μ) atTop (𝓝 0)
      simp_rw [heq]
      exact hlim
    · intro n
      exact Eventually.of_forall fun t =>
        smooth_slice_weakPartial ((hv n).of_le (by norm_cast)) t i
  filter_upwards [hvalue, hgrad, ae_all_iff.mpr hweak] with t ht hgt hwt
  refine ⟨{
    memLp := by simpa only [Function.comp_def, e, Measure.restrict_univ] using ht
    weakGrad := fun y => WithLp.toLp 2 (fun i : Fin d =>
      hu.weakGrad (e.symm (t, y)) i.succ)
    weakGrad_component_memLp := ?_
    isWeakGrad := ?_
  }, rfl⟩
  · intro i
    simpa only [PiLp.toLp_apply, Function.comp_def, Measure.restrict_univ] using hgt i
  · intro i
    simpa only [PiLp.toLp_apply] using hwt i

/-- The actual slice values satisfy the exact Fubini square-integral identity.
This identity needs no compact support or new choice of representative. -/
theorem MemW1pWitness.integral_sq_eq_integral_slice_sq
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) :
    (∫ x : E', u x ^ 2) = ∫ t : ℝ, ∫ y : E,
      u ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) ^ 2 := by
  let e := EuclideanSpace.finSuccEquivProd d
  have he := slicing_split_symm_measurePreserving (d := d)
  have hum : MemLp u 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hi := (hum.comp_measurePreserving he).integrable_sq
  exact (he.integral_comp e.symm.toHomeomorph.measurableEmbedding
    (fun x : E' => u x ^ 2)).symm.trans (integral_prod _ hi)

/-- The exact original bulk energy splits into its axial energy and the
integrated energy of the literal tangential slice gradients. -/
theorem MemW1pWitness.integral_weakGrad_sq_eq_axial_add_slice
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) :
    (∫ x : E', ‖hu.weakGrad x‖ ^ 2) =
      (∫ x : E', (hu.weakGrad x 0) ^ 2) +
      ∫ t : ℝ, ∫ y : E,
        ‖WithLp.toLp 2 (fun i : Fin d =>
          hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) i.succ)‖ ^ 2 := by
  let e := EuclideanSpace.finSuccEquivProd d
  let G : E' → E := fun x => WithLp.toLp 2 (fun i : Fin d => hu.weakGrad x i.succ)
  have hgm : MemLp G 2 (volume : Measure E') := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [G, PiLp.toLp_apply, Measure.restrict_univ] using
      hu.weakGrad_component_memLp i.succ
  have ham : MemLp (fun x : E' => hu.weakGrad x 0) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp 0
  have hpoint (x : E') : ‖hu.weakGrad x‖ ^ 2 =
      (hu.weakGrad x 0) ^ 2 + ‖G x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, G]
  have he := slicing_split_symm_measurePreserving (d := d)
  have hi := (hgm.comp_measurePreserving he).norm.integrable_sq
  have hFubini : (∫ x : E', ‖G x‖ ^ 2) =
      ∫ t : ℝ, ∫ y : E, ‖G (e.symm (t, y))‖ ^ 2 :=
    (he.integral_comp e.symm.toHomeomorph.measurableEmbedding
      (fun x : E' => ‖G x‖ ^ 2)).symm.trans (integral_prod _ hi)
  simp_rw [hpoint]
  rw [integral_add ham.integrable_sq hgm.norm.integrable_sq, hFubini]

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "prodVol" => Measure.prod (volume : Measure ℝ) (volume : Measure E)

private theorem integral_axial_spacetime_test
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z : ℝ × E, u ((EuclideanSpace.finSuccEquivProd d).symm z) *
      fderiv ℝ φ z (1, 0) ∂prodVol) =
      -∫ z : ℝ × E, hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm z) 0 *
        φ z ∂prodVol := by
  let e := EuclideanSpace.finSuccEquivProd d
  have hd (x : E') : fderiv ℝ (φ ∘ e) x (EuclideanSpace.single 0 1) =
      fderiv ℝ φ (e x) (1, 0) := by
    rw [fderiv_comp x (hφ.differentiable (by simp) (e x)) e.differentiableAt, e.fderiv]
    change fderiv ℝ φ (e x) (e (EuclideanSpace.single 0 1)) = _
    rw [EuclideanSpace.finSuccEquivProd_single_zero]
  have hw := hu.isWeakGrad 0 (φ ∘ e) (hφ.comp e.contDiff)
    (hφc.comp_homeomorph e.toHomeomorph) (subset_univ _)
  simp only [Measure.restrict_univ, hd, Function.comp_apply] at hw
  have he : MeasurePreserving e volume prodVol :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  have hl := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : ℝ × E => u (e.symm z) * fderiv ℝ φ z (1, 0))
  have hr := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : ℝ × E => hu.weakGrad (e.symm z) 0 * φ z)
  simp only [e.symm_apply_apply] at hl hr
  exact hl.symm.trans (hw.trans (congrArg Neg.neg hr))

private theorem exists_axial_section_agreement
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) {T : ℝ} (hT : 0 < T) :
    ∃ w : timeH1 H T,
      (∀ᵐ t ∂timeMeasure T, (w.toFun t : E → ℝ) =ᵐ[volume]
        fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) ∧
      (∀ᵐ t ∂timeMeasure T, (w.deriv t : E → ℝ) =ᵐ[volume]
        fun y => hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) 0) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let μ : Measure (ℝ × E) := (volume.restrict (Icc (0 : ℝ) T)).prod volume
  let f : ℝ × E → ℝ := fun z => u (e.symm z)
  let g : ℝ × E → ℝ := fun z => hu.weakGrad (e.symm z) 0
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume prodVol :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  have hes : MeasurePreserving e.symm prodVol volume := he.symm
  have hum : MemLp u 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hgm : MemLp (fun x : E' => hu.weakGrad x 0) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp 0
  have hμ : μ ≤ prodVol := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hf : MemLp f 2 μ := (hum.comp_measurePreserving hes).mono_measure hμ
  have hg : MemLp g 2 μ := (hgm.comp_measurePreserving hes).mono_measure hμ
  let U : Lp ℝ 2 μ := hf.toLp f
  let R : Lp ℝ 2 μ := hg.toLp g
  have hweak (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo (0 : ℝ) T ×ˢ univ) :
      (∫ z, U z * fderiv ℝ φ z (1, 0) ∂μ) = -∫ z, R z * φ z ∂μ := by
    let S : Set (ℝ × E) := Icc (0 : ℝ) T ×ˢ univ
    have hμS : μ = (prodVol).restrict S := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ))
          (ν := (volume : Measure E)) (Icc (0 : ℝ) T) univ)
    have hn (z : ℝ × E) (hz : z ∉ S) : z ∉ tsupport φ := by
      intro hzs
      have hh := hφs hzs
      exact hz ⟨⟨hh.1.1.le, hh.1.2.le⟩, mem_univ _⟩
    have hrestrict (F : ℝ × E → ℝ) (hF : ∀ z ∉ S, F z = 0) :
        (∫ z, F z ∂μ) = ∫ z, F z ∂prodVol := by
      rw [hμS]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero hF
    calc
      _ = ∫ z, f z * fderiv ℝ φ z (1, 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with z hz
        rw [show U z = f z from hz]
      _ = ∫ z, f z * fderiv ℝ φ z (1, 0) ∂prodVol := hrestrict _ (by
        intro z hz
        rw [fderiv_of_notMem_tsupport ℝ (hn z hz)]
        simp only [zero_apply, mul_zero])
      _ = -(∫ z, g z * φ z ∂prodVol) := integral_axial_spacetime_test hu hφ hφc
      _ = -(∫ z, g z * φ z ∂μ) := congrArg Neg.neg (hrestrict _ (by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (hn z hz), mul_zero])).symm
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with z hz
        rw [show R z = g z from hz]
  have hengine : ∀ (U R : Lp ℝ 2 μ),
      (∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (0 : ℝ) T ×ˢ univ →
        (∫ z, U z * fderiv ℝ φ z (1, 0) ∂μ) = -∫ z, R z * φ z ∂μ) →
      ∃ w : timeH1 H T, ∀ᵐ t ∂timeMeasure T,
        ((w.toFun t : E → ℝ) =ᵐ[volume] fun y => U (t, y)) ∧
        ((w.deriv t : E → ℝ) =ᵐ[volume] fun y => R (t, y)) := by
    have hraw := exists_timeH1_of_spacetime_weak_deriv
      (ν := (volume : Measure E)) (Ω := univ) (a := 0) (b := T) hT isOpen_univ
    rw [Measure.restrict_univ, sub_zero] at hraw
    simpa only [μ, zero_add] using hraw
  obtain ⟨w, hw⟩ := hengine U R hweak
  have huf : ∀ᵐ t ∂timeMeasure T, (fun y : E => U (t, y)) =ᵐ[volume]
      fun y => f (t, y) := Measure.ae_ae_of_ae_prod hf.coeFn_toLp
  have hrg : ∀ᵐ t ∂timeMeasure T, (fun y : E => R (t, y)) =ᵐ[volume]
      fun y => g (t, y) := Measure.ae_ae_of_ae_prod hg.coeFn_toLp
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw, huf] with t ht hft
    exact ht.1.trans hft
  · filter_upwards [hw, hrg] with t ht hgt
    exact ht.2.trans hgt

private theorem timeH1_norm_sub_sq_le_local_energy {T : ℝ} (w : timeH1 H T)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖w.toFun t - w.toFun s‖ ^ 2 ≤
      |t - s| * ∫ r in uIoc s t, ‖w.deriv r‖ ^ 2 := by
  have hsub : uIoc s t ⊆ Icc (0 : ℝ) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have hm : MemLp (fun r => w.deriv r) 2 (volume.restrict (uIoc s t)) :=
    (Lp.memLp w.deriv).mono_measure (Measure.restrict_mono hsub le_rfl)
  let : IsFiniteMeasure (volume.restrict (uIoc s t)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top⟩
  have hcs := DifferentialGeometry.Analysis.integral_sq_le_measure_mul_integral_sq hm.norm
  have hmass : (volume.restrict (uIoc s t)).real univ = |t - s| := by
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_uIoc,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hmass] at hcs
  rw [w.toFun_sub_toFun hs ht]
  exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun r => norm_nonneg _)).mpr
    intervalIntegral.norm_integral_le_integral_norm_uIoc).trans hcs

/-- On every finite positive axial interval, an actual bulk H1 witness has a
continuous L2-valued representative. It agrees with the actual bulk slices
almost everywhere, has the original normal derivative, and satisfies the
fundamental theorem and the sharp local normal-energy displacement bound. -/
theorem MemW1pWitness.exists_axial_timeH1
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) {T : ℝ} (hT : 0 < T) :
    ∃ w : timeH1 H T,
      (∀ᵐ t ∂timeMeasure T, (w.toFun t : E → ℝ) =ᵐ[volume]
        fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) ∧
      (∀ᵐ t ∂timeMeasure T, (w.deriv t : E → ℝ) =ᵐ[volume]
        fun y => hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) 0) ∧
      ContinuousOn w.toFun (Icc (0 : ℝ) T) ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        w.toFun t - w.toFun s = ∫ r in s..t, w.deriv r ∧
        ‖w.toFun t - w.toFun s‖ ^ 2 ≤
          |t - s| * ∫ r in uIoc s t, ∫ y : E,
            (hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (r, y)) 0) ^ 2 := by
  obtain ⟨w, hval, hderiv⟩ := exists_axial_section_agreement hu hT
  let e := EuclideanSpace.finSuccEquivProd d
  refine ⟨w, hval, hderiv, w.continuousOn_toFun, ?_⟩
  intro s hs t ht
  refine ⟨w.toFun_sub_toFun hs ht, ?_⟩
  have hsub : uIoc s t ⊆ Icc (0 : ℝ) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have hsq : ∀ᵐ r ∂timeMeasure T, ‖w.deriv r‖ ^ 2 =
      ∫ y : E, (hu.weakGrad (e.symm (r, y)) 0) ^ 2 := by
    filter_upwards [hderiv] with r hr
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    simp only [Real.inner_apply, hy, pow_two, e]
  have hint : (∫ r in uIoc s t, ‖w.deriv r‖ ^ 2) =
      ∫ r in uIoc s t, ∫ y : E, (hu.weakGrad (e.symm (r, y)) 0) ^ 2 :=
    integral_congr_ae (hsq.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  rw [← hint]
  exact timeH1_norm_sub_sq_le_local_energy w hs ht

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

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
local instance : SecondCountableTopology H := Lp.SecondCountableTopology

/-- For an actual continuous bulk H1 map, the axial section agrees with the
literal slice at every depth. Both L2 graph norms are controlled by the
original bulk values and original stored normal derivative. -/
theorem MemW1pWitness.exists_axial_timeH1_of_continuous
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) (hc : Continuous u)
    {T : ℝ} (hT : 0 < T) :
    ∃ w : timeH1 H T,
      (∀ t ∈ Icc (0 : ℝ) T, (w.toFun t : E → ℝ) =ᵐ[volume]
        fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) ∧
      (∀ᵐ t ∂timeMeasure T, (w.deriv t : E → ℝ) =ᵐ[volume]
        fun y => hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) 0) ∧
      ‖w.toFunL2‖ ≤ (eLpNorm u 2 (volume : Measure E')).toReal ∧
      ‖w.deriv‖ ≤ (eLpNorm (fun x => hu.weakGrad x 0) 2
        (volume : Measure E')).toReal := by
  obtain ⟨w, hw, hd, hcont, _⟩ := hu.exists_axial_timeH1 hT
  have hall : ∀ t ∈ Icc (0 : ℝ) T, (w.toFun t : E → ℝ) =ᵐ[volume]
      fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) := by
    apply Lp.ae_eq_all_slices_of_continuousOn hT hcont _ hw
    intro y
    exact (hc.comp ((EuclideanSpace.finSuccEquivProd d).symm.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn
  have hval : ∀ᵐ t ∂timeMeasure T, (w.toFunL2 t : E → ℝ) =ᵐ[volume]
      fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) := by
    filter_upwards [coeFn_ofContinuousOn w.continuousOn_toFun, hw] with t ht hut
    change w.toFunL2 t = w.toFun t at ht
    rw [ht]
    exact hut
  have hum : MemLp u 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hgm : MemLp (fun x => hu.weakGrad x 0) 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp 0
  exact ⟨w, hall, hd, norm_timeL2_le_bulk_of_ae_slices hum w.toFunL2 hval,
    norm_timeL2_le_bulk_of_ae_slices hgm w.deriv hd⟩

private theorem section_norm_le_graph {T : ℝ} (w : timeH1 H T) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖w.toFun t‖ ≤ (1 + T⁻¹) * ‖w.toFunL2‖ + ‖w.deriv‖ := by
  have hInv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hC : T⁻¹ ≤ (1 + T⁻¹) ^ 2 := by nlinarith [sq_nonneg T⁻¹]
  have hfirst : ‖w.toFunL2‖ ^ 2 / T ≤ ((1 + T⁻¹) * ‖w.toFunL2‖) ^ 2 := by
    calc
      _ = T⁻¹ * ‖w.toFunL2‖ ^ 2 := by ring
      _ ≤ (1 + T⁻¹) ^ 2 * ‖w.toFunL2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = _ := by ring
  have hsecond : 2 * ‖w.toFunL2‖ * ‖w.deriv‖ ≤
      2 * ((1 + T⁻¹) * ‖w.toFunL2‖) * ‖w.deriv‖ := by
    have hbase : ‖w.toFunL2‖ ≤ (1 + T⁻¹) * ‖w.toFunL2‖ := by
      nlinarith [mul_nonneg hInv (norm_nonneg w.toFunL2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbase (by norm_num)) (norm_nonneg w.deriv)
  have htotal := w.agmon_inequality hT ht
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_nonneg ‖w.deriv‖]

/-- Every literal slice of a continuous bulk H1 map is L2, with a uniform
bound on a positive closed axial interval from the actual bulk graph norms.
The explicit constant is bounded, not asserted to be optimal. -/
theorem MemW1pWitness.memLp_slice_and_norm_le_of_continuous
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) (hc : Continuous u)
    {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (fun y : E => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))
      2 (volume : Measure E) ∧
    (eLpNorm (fun y : E =>
      u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume).toReal ≤
      (1 + T⁻¹) * (eLpNorm u 2 (volume : Measure E')).toReal +
        (eLpNorm (fun x => hu.weakGrad x 0) 2 (volume : Measure E')).toReal := by
  obtain ⟨w, hw, _, hnorm, hderiv⟩ := hu.exists_axial_timeH1_of_continuous hc hT
  have heq := hw t ht
  refine ⟨MemLp.ae_eq heq (Lp.memLp (w.toFun t)), ?_⟩
  have hslice : (eLpNorm (fun y : E =>
      u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume).toReal =
      ‖w.toFun t‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae heq]
  rw [hslice]
  exact (section_norm_le_graph w hT ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left hnorm (by positivity)) hderiv)

end DeGiorgi
end
