/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolution
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactMassDerivative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Original - data localized dual traces for weak scalar limits

The compact - test boundary identity constructs the actual localized mass and
its time Sobolev dual representative with the original - data initial value.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma shift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => lo + s) (timeMeasure (hi - lo))
      (volume.restrict (Icc lo hi)) := by
  have h := (measurePreserving_add_right volume lo).restrict_image_emb
    (Homeomorph.addRight lo).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (hi - lo))
  simpa only [timeMeasure,image_add_const_Icc,zero_add,sub_add_cancel,add_comm lo] using h

private lemma dual_measurable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] {lo hi : ℝ}
    (f : ℝ → Y →L[ℝ] ℝ)
    (hf : ∀ y, AEStronglyMeasurable (fun r => f r y) (volume.restrict (Icc lo hi))) :
    AEStronglyMeasurable f (volume.restrict (Icc lo hi)) := by
  have hm := dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable
    (T := hi - lo) (fun s => f (lo + s))
    (fun y => (hf y).comp_measurePreserving (shift_preserving lo hi))
  have h := (innerSL ℝ : Y →L[ℝ] Y →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm
  have he : AEStronglyMeasurable (f ∘ (fun s : ℝ => lo + s)) (timeMeasure (hi - lo)) :=
    h.congr (ae_of_all _ fun s => (InnerProductSpace.toDual ℝ Y).apply_symm_apply (f (lo + s)))
  exact ((shift_preserving lo hi).aestronglyMeasurable_comp_iff
    ((Homeomorph.addLeft lo).isClosedEmbedding.measurableEmbedding)).mp he

private lemma time_apply_memLp {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] {lo hi : ℝ} (hlt : lo ≤ hi)
    (A : Icc lo hi → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hc : ∀ a b, Continuous (fun t => A t a b)) {N : ℝ}
    (hb : ∀ t, ‖A t‖ ≤ N) (v : Lp Y 2 (volume.restrict (Icc lo hi))) :
    ∃ hm : MemLp (fun r => A (projIcc lo hi hlt r) (v r)) 2
        (volume.restrict (Icc lo hi)),
      ‖hm.toLp _‖ ≤ N * ‖v‖ := by
  have hm : AEStronglyMeasurable (fun r => A (projIcc lo hi hlt r) (v r))
      (volume.restrict (Icc lo hi)) := by
    apply AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
    · intro a
      apply dual_measurable
      intro b
      exact ((hc a b).comp continuous_projIcc).aestronglyMeasurable
    · exact Lp.aestronglyMeasurable v
  have hbound (r : ℝ) : ‖A (projIcc lo hi hlt r) (v r)‖ ≤ N * ‖v r‖ :=
    (A _).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  let hmem := (Lp.memLp v).of_le_mul hm (ae_of_all _ hbound)
  refine ⟨hmem,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hmem.coeFn_toLp] with r hr
  rw [hr]
  exact hbound r

private lemma bilin_comp_bound {U V Y Z : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : U →L[ℝ] V →L[ℝ] ℝ) (B : Y →L[ℝ] U) (C : Z →L[ℝ] V) :
    ‖A.bilinearComp B C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro y z
  calc
    _ ≤ ‖A‖ * ‖B y‖ * ‖C z‖ := A.le_opNorm₂ _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖y‖) * (‖C‖ * ‖z‖) := by
      gcongr
      · exact B.le_opNorm y
      · exact C.le_opNorm z
    _ = _ := by ring

private lemma direct_trajectory_memLp {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] {lo hi : ℝ} (hlt : lo ≤ hi)
    (j : Z →L[ℝ] Y) (hj : ‖j‖ ≤ 1)
    (P : Icc lo hi → Y →L[ℝ] Z →L[ℝ] ℝ) (Q : Icc lo hi → Z →L[ℝ] Z →L[ℝ] ℝ)
    (hP : ∀ a b, Continuous (fun t => P t a b))
    (hQ : ∀ a b, Continuous (fun t => Q t a b))
    {N : ℝ} (hPb : ∀ t, ‖P t‖ ≤ N) (hQb : ∀ t, ‖Q t‖ ≤ N)
    (F : Lp Y 2 (volume.restrict (Icc lo hi)))
    (V : Lp Z 2 (volume.restrict (Icc lo hi))) :
    ∃ hp : MemLp (fun r => P (projIcc lo hi hlt r) (j (V r))) 2
        (volume.restrict (Icc lo hi)),
    ∃ hq : MemLp (fun r => P (projIcc lo hi hlt r) (F r)-Q (projIcc lo hi hlt r) (V r)) 2
        (volume.restrict (Icc lo hi)),
      ‖hp.toLp _‖ ≤ N*‖V‖ ∧ ‖hq.toLp _‖ ≤ N*(‖F‖+‖V‖) := by
  have hjP (t) : ‖(P t).comp j‖ ≤ N := by
    calc
      _ ≤ ‖P t‖*‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*1 := mul_le_mul (hPb t) hj (norm_nonneg _) ((norm_nonneg _).trans (hPb t))
      _ = _ := mul_one _
  obtain ⟨h0,h0b⟩ := time_apply_memLp hlt (fun t => (P t).comp j)
    (fun a b => hP (j a) b) hjP V
  have hp := h0
  obtain ⟨hF,hFb⟩ := time_apply_memLp hlt P hP hPb F
  obtain ⟨hV,hVb⟩ := time_apply_memLp hlt Q hQ hQb V
  have hq : MemLp (fun r => P (projIcc lo hi hlt r) (F r) -
      Q (projIcc lo hi hlt r) (V r)) 2 (volume.restrict (Icc lo hi)) := hF.sub hV
  refine ⟨hp,hq,?_,?_⟩
  · exact h0b
  · have he : hq.toLp _ = hF.toLp _ - hV.toLp _ := by
      apply Lp.ext
      filter_upwards [hq.coeFn_toLp,hF.coeFn_toLp,hV.coeFn_toLp,
        Lp.coeFn_sub (hF.toLp _) (hV.toLp _)] with r hr hs ht he
      rw [hr,he]
      change _ = (hF.toLp _) r - (hV.toLp _) r
      rw [hs,ht]
    rw [he]
    calc
      _ ≤ ‖hF.toLp _‖+‖hV.toLp _‖ := norm_sub_le _ _
      _ ≤ N*‖F‖+N*‖V‖ := add_le_add hFb hVb
      _ = _ := by ring

private lemma ac_primitive {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {lo hi : ℝ} (hlt : lo ≤ hi) {q : ℝ → Z}
    (hq : Integrable q (volume.restrict (Icc lo hi))) (c : Z) :
    AbsolutelyContinuousOnInterval (fun t => c + ∫ r in lo..t,q r) lo hi := by
  have hii : IntervalIntegrable q volume lo hi := by
    rw [intervalIntegrable_iff',uIcc_of_le hlt]
    exact hq
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) lo hi :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hn : AbsolutelyContinuousOnInterval (fun t => ∫ r in lo..t, ‖q r‖) lo hi :=
    hii.norm.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hprim : AbsolutelyContinuousOnInterval (fun t => ∫ r in lo..t,q r) lo hi := by
    rw [absolutelyContinuousOnInterval_iff] at hn ⊢
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hn ε hε
    refine ⟨δ,hδ,fun Q hQ hsum => lt_of_le_of_lt ?_ (hd Q hQ hsum)⟩
    apply Finset.sum_le_sum
    intro i hi
    have he := hQ.1 i hi
    have h1 := hii.mono_set (uIcc_subset_uIcc (left_mem_uIcc) he.1)
    have h2 := hii.mono_set (uIcc_subset_uIcc (left_mem_uIcc) he.2)
    rw [dist_eq_norm, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left h1 h2,
      intervalIntegral.integral_interval_sub_left h1.norm h2.norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  exact hconst.add hprim

private lemma ac_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hc : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith (Real.toNNReal (max 0 R)) f (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro t ht
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.coe_toNNReal' (max 0 R), max_eq_left (le_max_left 0 R)] using
      (hR t ht).trans (le_max_right 0 R)
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

private lemma slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma ac_balance {lo hi : ℝ} (hlt : lo < hi) {f d : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f lo hi)
    (hd : Integrable d (volume.restrict (Icc lo hi)))
    (hder : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    Integrable (fun r => deriv η r * f r + η r * d r) (volume.restrict (Icc lo hi)) ∧
    (∫ r in Icc lo hi, deriv η r * f r + η r * d r) = η hi * f hi - η lo * f lo := by
  have hfc : ContinuousOn f (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le, ContinuousLinearMap.apply_apply] using hf.continuousOn
  have hηac : AbsolutelyContinuousOnInterval η lo hi :=
    ac_of_deriv hlt.le (fun t _ => (hη.differentiable (by decide) t).hasDerivAt.hasDerivWithinAt)
      hη.continuous_deriv_one.continuousOn
  refine ⟨(slab_mul hfc.integrableOn_Icc hη.continuous_deriv_one.continuousOn).add
    (slab_mul hd hη.continuous.continuousOn),?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
  calc
    _ = ∫ r in lo..hi, deriv η r * f r + η r * deriv f r := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hs : uIoc lo hi ⊆ Icc lo hi := by
        rw [uIoc_of_le hlt.le]
        exact Ioc_subset_Icc_self
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hder] with r hr
      rw [hr.deriv]
    _ = _ := hηac.integral_deriv_mul_eq_sub hf

private lemma scalar_trace {lo hi : ℝ} (hlt : lo < hi) {M d : ℝ → ℝ}
    (hM : Integrable M (volume.restrict (Icc lo hi)))
    (hd : Integrable d (volume.restrict (Icc lo hi))) (I₀ : ℝ)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
      Integrable (fun r => deriv η r * M r + η r * d r) (volume.restrict (Icc lo hi)) ∧
      (∫ r in Icc lo hi, deriv η r * M r + η r * d r) = -η lo * I₀) :
    M =ᵐ[volume.restrict (Icc lo hi)] (fun t => I₀ + ∫ r in lo..t, d r) := by
  let f := fun t => I₀ + ∫ r in lo..t, d r
  have hint : IntervalIntegrable d volume lo hi := by
    rw [intervalIntegrable_iff', uIcc_of_le hlt.le]
    exact hd
  have hlo : lo ∈ uIcc lo hi := by simp
  have hac : AbsolutelyContinuousOnInterval f lo hi :=
    ((LipschitzWith.const I₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral hlo)
  have hfc : ContinuousOn f (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hac.continuousOn
  have hf0 : f lo = I₀ := by simp [f]
  have hfder : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint.ae_hasDerivAt_integral] with r hr hrK
    exact (hr (by simpa only [uIcc_of_le hlt.le] using hrK) lo hlo).const_add I₀
  have heq : M =ᵐ[volume.restrict (Icc lo hi)] f := by
    apply ae_eq_of_integral_contDiff_smul_eq hM.locallyIntegrable
      hfc.integrableOn_Icc.locallyIntegrable
    intro φ hφ _hφc
    let η := fun t => ∫ r in hi..t, φ r
    have hηd (r : ℝ) : HasDerivAt η (φ r) r :=
      (hφ.continuous.integral_hasStrictDerivAt hi r).hasDerivAt
    have hηder : deriv η = φ := funext (fun r => (hηd r).deriv)
    have hη : ContDiff ℝ 1 η := contDiff_one_iff_deriv.mpr
      ⟨fun r => (hηd r).differentiableAt, hηder.symm ▸ hφ.continuous⟩
    have hηhi : η hi = 0 := by simp [η]
    have ha := (hw η hη hηhi).2
    have hb := (ac_balance hlt hac hd hfder η hη).2
    rw [hηhi,zero_mul,zero_sub,hf0] at hb
    have hMm := slab_mul hM hη.continuous_deriv_one.continuousOn
    have hfm := slab_mul hfc.integrableOn_Icc hη.continuous_deriv_one.continuousOn
    have hdm := slab_mul hd hη.continuous.continuousOn
    rw [integral_add hMm hdm] at ha
    rw [integral_add hfm hdm] at hb
    have hh : (∫ r in Icc lo hi, deriv η r * M r) = ∫ r in Icc lo hi, deriv η r * f r := by
      linarith
    simpa only [smul_eq_mul,hηder] using hh
  exact heq

private lemma initial_of_dense_boundary {Y S : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {lo hi : ℝ} (hlt : lo < hi) (ι : S → Y) (hdense : DenseRange ι)
    (p q : ℝ → Y →L[ℝ] ℝ) (p₀ : Y →L[ℝ] ℝ)
    (hp : MemLp p 2 (volume.restrict (Icc lo hi)))
    (hq : MemLp q 2 (volume.restrict (Icc lo hi)))
    (w : timeH1 (Y →L[ℝ] ℝ) (hi - lo))
    (he : (fun t => p (lo + t)) =ᵐ[timeMeasure (hi - lo)] w.toFun)
    (hcore : ∀ s η, ContDiff ℝ 1 η → η hi = 0 →
      Integrable (fun r => deriv η r * p r (ι s) + η r * q r (ι s)) (volume.restrict (Icc lo hi)) ∧
      (∫ r in Icc lo hi, deriv η r * p r (ι s) + η r * q r (ι s)) = -η lo * p₀ (ι s)) :
    w.toFun 0 = p₀ := by
  apply DFunLike.coe_injective
  apply hdense.equalizer (w.toFun 0).continuous p₀.continuous
  funext s
  have hpi := (ContinuousLinearMap.apply ℝ ℝ (ι s)).integrable_comp (hp.integrable (by norm_num))
  have hqi := (ContinuousLinearMap.apply ℝ ℝ (ι s)).integrable_comp (hq.integrable (by norm_num))
  have hae := scalar_trace hlt hpi hqi (p₀ (ι s)) (hcore s)
  have hf := ac_primitive hlt.le hqi (p₀ (ι s))
  have hfc : ContinuousOn (fun r => p₀ (ι s)+∫ t in lo..r,q t (ι s)) (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le, ContinuousLinearMap.apply_apply] using hf.continuousOn
  have hshift := (shift_preserving lo hi).quasiMeasurePreserving.ae hae
  have hboth : (fun t => w.toFun t (ι s)) =ᵐ[volume.restrict (Icc (0 : ℝ) (hi - lo))]
      (fun t => p₀ (ι s)+∫ r in lo..(lo + t),q r (ι s)) := by
    filter_upwards [he,hshift] with t ht hs
    rw [← ht]
    exact hs
  have hwc :=
    (ContinuousLinearMap.apply ℝ ℝ (ι s)).continuous.comp_continuousOn w.continuousOn_toFun
  have hpc : ContinuousOn (fun t => p₀ (ι s)+∫ r in lo..(lo + t),q r (ι s))
      (Icc (0 : ℝ) (hi - lo)) :=
    hfc.comp (continuous_const.add continuous_id).continuousOn (fun t ht => by
      constructor <;> linarith [ht.1,ht.2])
  have hh := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt (sub_pos.mpr hlt)) hboth hwc hpc
    ⟨le_rfl,(sub_pos.mpr hlt).le⟩
  simpa using hh

private lemma representative_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {lo hi : ℝ} (q : ℝ → Y →L[ℝ] ℝ)
    (w : timeH1 (Y →L[ℝ] ℝ) (hi - lo))
    (hd : w.deriv =ᵐ[timeMeasure (hi - lo)] (fun t => q (lo + t))) :
    ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi,
      w.toFun (t - lo) - w.toFun (s - lo) = ∫ r in s..t,q r := by
  intro s hs t ht
  have hs' : s - lo ∈ Icc (0 : ℝ) (hi - lo) := ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 lo⟩
  have ht' : t - lo ∈ Icc (0 : ℝ) (hi - lo) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 lo⟩
  rw [w.toFun_sub_toFun hs' ht']
  calc
    _ = ∫ r in (s - lo)..(t - lo),q (lo + r) := by
      apply intervalIntegral.integral_congr_ae_restrict
      exact ae_mono (Measure.restrict_mono
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs' ht')) le_rfl) hd
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left]
      congr 1 <;> ring

private lemma representative_testing {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo < hi)
    (p q : ℝ → Y →L[ℝ] ℝ) (p₀ : Y →L[ℝ] ℝ)
    (w : timeH1 (Y →L[ℝ] ℝ) (hi - lo))
    (he : (fun t => p (lo + t)) =ᵐ[timeMeasure (hi - lo)] w.toFun)
    (hd : w.deriv =ᵐ[timeMeasure (hi - lo)] (fun t => q (lo + t))) (h0 : w.toFun 0 = p₀)
    (ζ : timeH1 Y (hi - lo)) :
    Integrable (fun t => p (lo + t) (ζ.deriv t)) (timeMeasure (hi - lo)) ∧
    Integrable (fun t => q (lo + t) (ζ.toFun t)) (timeMeasure (hi - lo)) ∧
    (∫ t,p (lo + t) (ζ.deriv t) ∂timeMeasure (hi - lo))+
      (∫ t,q (lo + t) (ζ.toFun t) ∂timeMeasure (hi - lo)) =
      w.toFun (hi - lo) (ζ.toFun (hi - lo)) - p₀ (ζ.toFun 0) := by
  have hr : Integrable (fun t => w.deriv t (ζ.toFun t)) (timeMeasure (hi - lo)) :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ => ContinuousLinearMap.id ℝ (Y →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (Lp.memLp w.deriv) (memLp_of_continuousOn ζ.continuousOn_toFun)
  have hl : Integrable (fun t => w.toFun t (ζ.deriv t)) (timeMeasure (hi - lo)) :=
    MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable
      (fun _ => ContinuousLinearMap.id ℝ (Y →L[ℝ] ℝ))
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (memLp_of_continuousOn w.continuousOn_toFun) (Lp.memLp ζ.deriv)
  have he' : (fun t => p (lo + t) (ζ.deriv t)) =ᵐ[timeMeasure (hi - lo)]
      (fun t => w.toFun t (ζ.deriv t)) :=
    he.mono (fun t ht => congrArg (fun L : Y →L[ℝ] ℝ => L (ζ.deriv t)) ht)
  have hd' : (fun t => w.deriv t (ζ.toFun t)) =ᵐ[timeMeasure (hi - lo)]
      (fun t => q (lo + t) (ζ.toFun t)) :=
    hd.mono (fun t ht => congrArg (fun L : Y →L[ℝ] ℝ => L (ζ.toFun t)) ht)
  refine ⟨hl.congr he'.symm,hr.congr hd',?_⟩
  rw [integral_congr_ae he', ← integral_congr_ae hd',
    w.integral_dual_deriv_add_deriv_dual (sub_pos.mpr hlt).le, h0]

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g₀ : SmoothRiemannianMetric I M)
variable {g : ℝ → SmoothRiemannianMetric I M} {lo hi C : ℝ}
variable (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
local notation "K" => Icc lo hi
local notation "L" => Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
local notation "X" => TensorH1Compl g₀ 0 0

omit [I.Boundaryless] in
private lemma volume_ac (t : K) :
    riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M g₀ := by
  rw [riemannianVolumeMeasure_eq_withDensity g₀ (g t)]
  exact withDensity_absolutelyContinuous _ _

private lemma physical_energy (t : K) (a b : X) :
    let T := scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    Integrable (fun x => (g t).inner x
      (scalarGlobalGradient (g t) (T a) x) (scalarGlobalGradient (g t) (T b) x))
      (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyEnergy g₀ g hb t a b = ∫ x, (g t).inner x
      (scalarGlobalGradient (g t) (T a) x) (scalarGlobalGradient (g t) (T b) x)
      ∂riemannianVolumeMeasure I M (g t) := by
  dsimp only
  have hp := scalarGlobalGradient_pairing (g t)
    (scalarH1MetricEquiv g₀ (g t) (hb t t.property) a)
    (scalarH1MetricEquiv g₀ (g t) (hb t t.property) b)
  refine ⟨hp.1, ?_⟩
  let a' := scalarH1MetricEquiv g₀ (g t) (hb t t.property) a
  let b' := scalarH1MetricEquiv g₀ (g t) (hb t t.property) b
  change ⟪a', b'⟫_ℝ - ⟪scalarH1ToL2 (g t) a', scalarH1ToL2 (g t) b'⟫_ℝ = _
  linarith only [hp.2]

private lemma energy_bound (t : K) :
    ‖scalarMetricFamilyEnergy g₀ g hb t‖ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro b
  exact ((scalarMetricFamilyForms_bound g₀ g hb t a b).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      (norm_nonneg _))

private lemma scalar_map_bound : ‖scalarH1ToL2 g₀‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simpa only [one_mul] using norm_scalarH1ToL2_apply_le g₀ a

private lemma cutoff_core (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) =
      smoothToTensorH1Compl g₀ 0 0
        ⟨SmoothCcTensor.ofScalar g₀ (fun x => χ x * ψ x) (hχ.mul hψ) hψc.mul_left⟩ := by
  rw [scalarH1Mul_core]
  congr 1
  simp only [scalarH1MulCore,SmoothCcTensor.scalar0_ofScalar]

private lemma scalar_core_ae (t : K) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) =ᵐ[riemannianVolumeMeasure I M (g t)] ψ := by
  apply (volume_ac g₀ (g := g) t).ae_eq
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  exact (MemLp.coeFn_toLp _).trans (ae_of_all _ (fun x => by
    simp only [SmoothCcTensor.scalar0_ofScalar]))

private lemma weak_from_scalar_core (p q : ℝ → X →L[ℝ] ℝ)
    (hp : MemLp p 2 (volume.restrict K)) (hq : MemLp q 2 (volume.restrict K))
    (hcore : ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo lo hi →
        (∫ r,deriv η r * p r b + η r * q r b ∂volume.restrict K) = 0) :
    ∀ b η, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo lo hi →
      (∫ r in Ioo lo hi, deriv η r * p r b) = -∫ r in Ioo lo hi,η r * q r b := by
  apply extend_scalar_weak_deriv_of_denseRange_on (smoothToTensorH1Compl g₀ 0 0)
    UniformSpace.Completion.denseRange_coe hp hq
  intro S η hη hηc hηs
  let ψ := TensorRSField.scalar0 S.toCcTensor.toSection
  have hψ := TensorRSField.scalar0_smooth S.toCcTensor.toSection
  have hψc := SmoothCcTensor.scalar0_hasCompactSupport g₀ S.toCcTensor
  have he := hcore ψ hψ hψc η hη hηc hηs
  rw [← SmoothCcTensorH1.eq_ofScalar_scalar0 g₀ S] at he
  let b := smoothToTensorH1Compl g₀ 0 0 S
  have hpi : Integrable (fun r => p r b) (volume.restrict K) :=
    (ContinuousLinearMap.apply ℝ ℝ b).integrable_comp (hp.integrable (by norm_num))
  have hqi : Integrable (fun r => q r b) (volume.restrict K) :=
    (ContinuousLinearMap.apply ℝ ℝ b).integrable_comp (hq.integrable (by norm_num))
  have hdp : Integrable (fun r => deriv η r * p r b) (volume.restrict K) := by
    simpa only [smul_eq_mul] using hpi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (hη.continuous_deriv (by norm_cast)) hηc.deriv
  have hdq : Integrable (fun r => η r * q r b) (volume.restrict K) := by
    simpa only [smul_eq_mul] using hqi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hη.continuous hηc
  rw [integral_add hdp hdq] at he
  rw [setIntegral_congr_set Ioo_ae_eq_Icc,setIntegral_congr_set Ioo_ae_eq_Icc]
  exact eq_neg_of_add_eq_zero_left he

private lemma operators
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g) (hlt : lo < hi)
    (hKD : K ⊆ D.regular)
    (hpde : ∀ t ∈ K, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (Lχ : X →L[ℝ] X) :
    ∃ (N : ℝ) (P : K → L →L[ℝ] X →L[ℝ] ℝ) (Q : K → X →L[ℝ] X →L[ℝ] ℝ),
      1 ≤ N ∧ (∀ t, ‖P t‖ ≤ N) ∧ (∀ t, ‖Q t‖ ≤ N) ∧
      (∀ f b, Continuous (fun t => P t f b)) ∧
      (∀ a b, Continuous (fun t => Q t a b)) ∧
      (∀ (t : K) (f : L) (b : X),
        Integrable (fun x => f x * χ x * scalarH1ToL2 g₀ b x)
          (riemannianVolumeMeasure I M (g t)) ∧
        P t f b = ∫ x, f x * χ x * scalarH1ToL2 g₀ b x
          ∂riemannianVolumeMeasure I M (g t)) ∧
      (∀ (t : K) (a b : X),
        Integrable (fun x => metricScalarAt (g t) x * scalarH1ToL2 g₀ a x * χ x *
          scalarH1ToL2 g₀ b x) (riemannianVolumeMeasure I M (g t)) ∧
        Q t a b = scalarMetricFamilyEnergy g₀ g hb t a (Lχ b) +
          ∫ x, metricScalarAt (g t) x * scalarH1ToL2 g₀ a x * χ x * scalarH1ToL2 g₀ b x
            ∂riemannianVolumeMeasure I M (g t)) := by
  let j := scalarH1ToL2 g₀
  obtain ⟨NJ, J, R, hNJ, hJR, hJRb, hJc, hRc, _⟩ :=
    scalarMetricCompactMassDerivative g₀ hg hlt hKD hb hpde χ hχ hχc
  let P : K → L →L[ℝ] X →L[ℝ] ℝ := fun t => (J t).bilinearComp (ContinuousLinearMap.id ℝ L) j
  let Q : K → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
    (scalarMetricFamilyEnergy g₀ g hb t).bilinearComp (ContinuousLinearMap.id ℝ X) Lχ -
      (R t).bilinearComp j j
  let NE := |Real.sqrt (C ^ Module.finrank ℝ E) * C| * ‖Lχ‖
  let N := 1 + NJ + NE
  have hNE : 0 ≤ NE := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hN : 1 ≤ N := by dsimp [N]; linarith
  have hNN : 0 ≤ N := zero_le_one.trans hN
  have hj : ‖j‖ ≤ 1 := scalar_map_bound g₀
  have hPb (t : K) : ‖P t‖ ≤ NJ := by
    calc
      _ ≤ ‖J t‖ * ‖ContinuousLinearMap.id ℝ L‖ * ‖j‖ := bilin_comp_bound _ _ _
      _ ≤ NJ * 1 * 1 := by
        gcongr
        · exact (hJRb t).1
        · exact ContinuousLinearMap.norm_id_le
      _ = _ := by ring
  have hQb (t : K) : ‖Q t‖ ≤ NE + NJ := by
    calc
      _ ≤ ‖(scalarMetricFamilyEnergy g₀ g hb t).bilinearComp
          (ContinuousLinearMap.id ℝ X) Lχ‖ + ‖(R t).bilinearComp j j‖ := norm_sub_le _ _
      _ ≤ ‖scalarMetricFamilyEnergy g₀ g hb t‖ * ‖ContinuousLinearMap.id ℝ X‖ * ‖Lχ‖ +
          ‖R t‖ * ‖j‖ * ‖j‖ := add_le_add (bilin_comp_bound _ _ _) (bilin_comp_bound _ _ _)
      _ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| * 1 * ‖Lχ‖ + NJ * 1 * 1 := by
        gcongr
        · exact energy_bound g₀ hb t
        · exact ContinuousLinearMap.norm_id_le
        · exact (hJRb t).2
      _ = _ := by dsimp [NE]; ring
  have hPn (t : K) : ‖P t‖ ≤ N := (hPb t).trans (by dsimp [N]; linarith)
  have hQn (t : K) : ‖Q t‖ ≤ N := (hQb t).trans (by dsimp [N]; linarith)
  have hPc (f : L) (b : X) : Continuous (fun t => P t f b) := by
    change Continuous (fun t => J t f (j b))
    fun_prop
  have hQc (a b : X) : Continuous (fun t => Q t a b) := by
    change Continuous (fun t => scalarMetricFamilyEnergy g₀ g hb t a (Lχ b) - R t (j a) (j b))
    have he : Continuous (fun t : K => scalarMetricFamilyEnergy g₀ g hb t a (Lχ b)) :=
      Continuous.comp
        (g := fun z : K × (X × X) => scalarMetricFamilyEnergy g₀ g hb z.1 z.2.1 z.2.2)
        (f := fun t : K => (t, (a, Lχ b))) (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2
        (continuous_id.prodMk continuous_const)
    exact he.sub (by fun_prop)
  have hphys (t : K) (f : L) (b : X) :
      Integrable (fun x => f x * χ x * j b x) (riemannianVolumeMeasure I M (g t)) ∧
      P t f b = ∫ x, f x * χ x * j b x ∂riemannianVolumeMeasure I M (g t) := by
    have he : (fun x => χ x * f x * j b x) = (fun x => f x * χ x * j b x) := by
      funext x; ring
    exact ⟨he ▸ (hJR t f (j b)).1, (hJR t f (j b)).2.2.1.trans (congrArg _ he)⟩
  have hrphys (t : K) (a b : X) :
      Integrable (fun x => metricScalarAt (g t) x * j a x * χ x * j b x)
        (riemannianVolumeMeasure I M (g t)) ∧
      R t (j a) (j b) = -(∫ x, metricScalarAt (g t) x * j a x * χ x * j b x
        ∂riemannianVolumeMeasure I M (g t)) := by
    have he : (fun x => metricScalarAt (g t) x * χ x * j a x * j b x) =
        (fun x => metricScalarAt (g t) x * j a x * χ x * j b x) := by funext x; ring
    exact ⟨he ▸ (hJR t (j a) (j b)).2.1,
      (hJR t (j a) (j b)).2.2.2.1.trans (congrArg (fun f => -(∫ x, f x
        ∂riemannianVolumeMeasure I M (g t))) he)⟩
  refine ⟨N, P, Q, hN, hPn, hQn, hPc, hQc, hphys, ?_⟩
  intro t a b
  refine ⟨(hrphys t a b).1, ?_⟩
  change scalarMetricFamilyEnergy g₀ g hb t a (Lχ b) - R t (j a) (j b) = _
  rw [(hrphys t a b).2, sub_neg_eq_add]

end Geometry
section Headline
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility with the manifold topology. -/
private local instance : BorelSpace M := ⟨rfl⟩


/-- The physical original-data boundary law constructs the localized native dual trace. -/
theorem scalarWeakBoundaryLocalDual
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |χ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B,
    let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
    ∃ N : ℝ, 1 ≤ N ∧
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      ∃ (p q : ℝ → X →L[ℝ] ℝ) (p₀ : X →L[ℝ] ℝ),
        (∀ (r : ℝ) (b : X),
          Integrable (fun x => scalarH1ToL2 g₀ (V r) x * χ x * scalarH1ToL2 g₀ b x) (μ r) ∧
          p r b = ∫ x, scalarH1ToL2 g₀ (V r) x * χ x * scalarH1ToL2 g₀ b x ∂μ r) ∧
        (∀ b : X,
          Integrable (fun x => f₀ x * χ x * scalarH1ToL2 g₀ b x)
            (riemannianVolumeMeasure I M (g lo)) ∧
          p₀ b = ∫ x, f₀ x * χ x * scalarH1ToL2 g₀ b x
            ∂riemannianVolumeMeasure I M (g lo)) ∧
        ‖p₀‖ ≤ N * ‖f₀‖ ∧
        (∀ r, ‖p r‖ ≤ N * ‖V r‖) ∧
        (∀ (r : ℝ) (b : X),
          Integrable (fun x => F r x * χ x * scalarH1ToL2 g₀ b x) (μ r) ∧
          Integrable (fun x => metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V r) x * χ x * scalarH1ToL2 g₀ b x) (μ r) ∧
          Integrable (fun x => (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ b)) x)) (μ r) ∧
          e (pt r) (V r) (Lχ b) = ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ b)) x) ∂μ r ∧
          q r b = (∫ x, F r x * χ x * scalarH1ToL2 g₀ b x ∂μ r) -
            e (pt r) (V r) (Lχ b) -
            ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x *
              χ x * scalarH1ToL2 g₀ b x ∂μ r) ∧
        (∀ r, ‖q r‖ ≤ N * (‖F r‖ + ‖V r‖)) ∧
        ∃ hp : MemLp p 2 ν, ∃ hq : MemLp q 2 ν,
          ‖hp.toLp p‖ ≤ N * ‖V‖ ∧ ‖hq.toLp q‖ ≤ N * (‖F‖ + ‖V‖) ∧
          ∃ w : timeH1 (X →L[ℝ] ℝ) (hi-lo),
            (fun t => p (lo+t)) =ᵐ[timeMeasure (hi-lo)] w.toFun ∧
            w.deriv =ᵐ[timeMeasure (hi-lo)] (fun t => q (lo+t)) ∧
            w.toFun 0 = p₀ ∧
            Integrable q ν ∧
            AbsolutelyContinuousOnInterval (fun r => w.toFun (r-lo)) lo hi ∧
            ContinuousOn (fun r => w.toFun (r-lo)) K ∧
            (∀ t ∈ K, w.toFun (t-lo) = p₀ + ∫ r in lo..t, q r) ∧
            (∀ s ∈ K, ∀ t ∈ K,
              w.toFun (t-lo) - w.toFun (s-lo) = ∫ r in s..t, q r) ∧
            Tendsto (fun r => w.toFun (r-lo)) (𝓝[K] lo) (𝓝 p₀) ∧
            (∀ t ∈ K, ‖w.toFun (t-lo)‖ ≤
              N * ‖f₀‖ + Real.sqrt (hi-lo) * N * (‖F‖ + ‖V‖)) ∧
            (∀ z : ℝ → X →L[ℝ] ℝ,
              ContinuousOn z (Icc (0 : ℝ) (hi-lo)) →
              z =ᵐ[timeMeasure (hi-lo)] (fun t => p (lo+t)) →
              EqOn z w.toFun (Icc (0 : ℝ) (hi-lo))) ∧
            (∀ ζ : timeH1 X (hi-lo),
              Integrable (fun t => p (lo+t) (ζ.deriv t)) (timeMeasure (hi-lo)) ∧
              Integrable (fun t => q (lo+t) (ζ.toFun t)) (timeMeasure (hi-lo)) ∧
              (∫ t, p (lo+t) (ζ.deriv t) ∂timeMeasure (hi-lo)) +
                (∫ t, q (lo+t) (ζ.toFun t) ∂timeMeasure (hi-lo)) =
                w.toFun (hi-lo) (ζ.toFun (hi-lo)) - p₀ (ζ.toFun 0)) := by
  dsimp only
  let K := Icc lo hi
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let j := scalarH1ToL2 g₀
  obtain ⟨A, B, hA, hB, ha, hgrad⟩ := exists_scalarH1Mul_bounds_of_compactSupport g₀ χ hχ hχc
  refine ⟨A, B, hA, hB, ha, hgrad, ?_⟩
  let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
  obtain ⟨N, P, Q, hN, hPn, hQn, hPc, hQc, hphys, hrphys⟩ :=
    operators g₀ hb hg hlt hKD hpde χ hχ hχc Lχ
  have hNN : 0 ≤ N := zero_le_one.trans hN
  have hj : ‖j‖ ≤ 1 := scalar_map_bound g₀
  refine ⟨N, hN, ?_⟩
  intro f₀ F V hw
  let pt := projIcc lo hi hlt.le
  let p := fun r => P (pt r) (j (V r))
  let q := fun r => P (pt r) (F r) - Q (pt r) (V r)
  let p₀ := P ⟨lo, le_rfl, hlt.le⟩ f₀
  have hpp (r : ℝ) (b : X) := hphys (pt r) (j (V r)) b
  have hp0 (b : X) := hphys ⟨lo, le_rfl, hlt.le⟩ f₀ b
  have hp0n : ‖p₀‖ ≤ N * ‖f₀‖ :=
    ((P _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPn _) (norm_nonneg _))
  have hpn (r : ℝ) : ‖p r‖ ≤ N * ‖V r‖ := by
    calc
      _ ≤ N * ‖j (V r)‖ := ((P _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hPn _) (norm_nonneg _))
      _ ≤ N * ‖V r‖ := mul_le_mul_of_nonneg_left (norm_scalarH1ToL2_apply_le g₀ _) hNN
  have hqn (r : ℝ) : ‖q r‖ ≤ N * (‖F r‖ + ‖V r‖) := by
    calc
      _ ≤ ‖P (pt r) (F r)‖ + ‖Q (pt r) (V r)‖ := norm_sub_le _ _
      _ ≤ N * ‖F r‖ + N * ‖V r‖ := add_le_add
        (((P _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPn _) (norm_nonneg _)))
        (((Q _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hQn _) (norm_nonneg _)))
      _ = _ := by ring
  have hqp (r : ℝ) (b : X) : q r b =
      (∫ x, F r x * χ x * j b x ∂riemannianVolumeMeasure I M (g (pt r))) -
      scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) (Lχ b) -
      ∫ x, metricScalarAt (g (pt r)) x * j (V r) x * χ x * j b x
        ∂riemannianVolumeMeasure I M (g (pt r)) := by
    change P (pt r) (F r) b - Q (pt r) (V r) b = _
    rw [(hphys _ _ _).2, (hrphys _ _ _).2]
    ring
  obtain ⟨hp, hq, hpb, hqb⟩ := direct_trajectory_memLp hlt.le j hj P Q hPc hQc hPn hQn F V
  have hcore (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      ∀ η, ContDiff ℝ 1 η → η hi = 0 →
        Integrable (fun r => deriv η r * p r b + η r * q r b) (volume.restrict K) ∧
        (∫ r, deriv η r * p r b + η r * q r b ∂volume.restrict K) = -η lo * p₀ b := by
    dsimp only
    intro η hη hηhi
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    have hs (t : K) : j b =ᵐ[riemannianVolumeMeasure I M (g t)] ψ := scalar_core_ae g₀ t ψ hψ hψc
    have h1 (r : ℝ) : p r b = ∫ x, j (V r) x * (χ x * ψ x)
        ∂riemannianVolumeMeasure I M (g (pt r)) := by
      rw [(hpp r b).2]
      apply integral_congr_ae
      filter_upwards [hs (pt r)] with x hx
      rw [hx]; ring
    have h0 : p₀ b = ∫ x, f₀ x * (χ x * ψ x) ∂riemannianVolumeMeasure I M (g lo) := by
      rw [(hp0 b).2]
      apply integral_congr_ae
      filter_upwards [hs ⟨lo, le_rfl, hlt.le⟩] with x hx
      rw [hx]; ring
    have hcut := cutoff_core g₀ χ hχ A B hA hB ha hgrad ψ hψ hψc
    have h2 (r : ℝ) : q r b =
        (∫ x, F r x * (χ x * ψ x) ∂riemannianVolumeMeasure I M (g (pt r))) -
        scalarMetricFamilyEnergy g₀ g hb (pt r) (V r)
          (smoothToTensorH1Compl g₀ 0 0
            ⟨SmoothCcTensor.ofScalar g₀ (fun x => χ x * ψ x) (hχ.mul hψ) hψc.mul_left⟩) -
        ∫ x, metricScalarAt (g (pt r)) x * j (V r) x * (χ x * ψ x)
          ∂riemannianVolumeMeasure I M (g (pt r)) := by
      rw [hqp, show Lχ b = _ from hcut]
      congr 1
      · congr 1
        apply integral_congr_ae
        filter_upwards [hs (pt r)] with x hx
        rw [hx]; ring
      · apply integral_congr_ae
        filter_upwards [hs (pt r)] with x hx
        rw [hx]; ring
    have hh := hw (fun x => χ x * ψ x) (hχ.mul hψ) hψc.mul_left η hη hηhi
    change Integrable (fun r => deriv η r * p r b + η r * q r b) (volume.restrict K) ∧
      (∫ r, deriv η r * p r b + η r * q r b ∂volume.restrict K) = -η lo * p₀ b
    simpa only [h1, h2, h0] using hh
  have hweak := weak_from_scalar_core g₀ p q hp hq (by
    intro ψ hψ hψc
    dsimp only
    intro η hη hηc hηs
    have hz (r) (hr : r ∉ Ioo lo hi) : η r = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hr (hηs h))
    have hh := (hcore ψ hψ hψc η (hη.of_le (by norm_cast)) (hz hi (by simp))).2
    simpa only [hz lo (by simp), neg_zero, zero_mul] using hh)
  obtain ⟨w, he, hd⟩ := exists_timeH1_dual_of_weak_deriv_on hlt hp hq hweak
  have h0 : w.toFun 0 = p₀ := by
    apply initial_of_dense_boundary hlt (smoothToTensorH1Compl g₀ 0 0)
      UniformSpace.Completion.denseRange_coe p q p₀ hp hq w he
    intro S η hη hηhi
    let ψ := TensorRSField.scalar0 S.toCcTensor.toSection
    have hψ := TensorRSField.scalar0_smooth S.toCcTensor.toSection
    have hψc := SmoothCcTensor.scalar0_hasCompactSupport g₀ S.toCcTensor
    have hh := hcore ψ hψ hψc η hη hηhi
    rw [← SmoothCcTensorH1.eq_ofScalar_scalar0 g₀ S] at hh
    exact hh
  have hqi := hq.integrable (by norm_num)
  have hftc := representative_ftc q w hd
  have hprim (t) (ht : t ∈ K) : w.toFun (t - lo) = p₀ + ∫ r in lo..t, q r := by
    have hh := hftc lo ⟨le_rfl, hlt.le⟩ t ht
    simp only [sub_self, h0] at hh
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  have hac : AbsolutelyContinuousOnInterval (fun r => w.toFun (r - lo)) lo hi := by
    apply (ac_primitive hlt.le hqi p₀).congr
    intro t ht
    exact (hprim t (by simpa only [uIcc_of_le hlt.le] using ht)).symm
  have hcont : ContinuousOn (fun r => w.toFun (r - lo)) K := by
    simpa only [uIcc_of_le hlt.le] using hac.continuousOn
  have hdnorm : ‖w.deriv‖ = ‖hq.toLp q‖ := by
    have heq : w.deriv = Lp.compMeasurePreserving (fun t => lo + t)
        (shift_preserving lo hi) (hq.toLp q) := by
      apply Lp.ext
      filter_upwards [hd, Lp.coeFn_compMeasurePreserving (hq.toLp q) (shift_preserving lo hi),
        (shift_preserving lo hi).quasiMeasurePreserving.ae hq.coeFn_toLp] with t ht hs hq'
      rw [ht, hs]
      exact hq'.symm
    rw [heq, Lp.norm_compMeasurePreserving]
  refine ⟨p, q, p₀, hpp, hp0, hp0n, hpn, ?_, hqn, hp, hq, hpb, hqb,
    w, he, hd, h0, hqi, hac, hcont, hprim, hftc, ?_, ?_, ?_, ?_⟩
  · intro r b
    exact ⟨(hphys _ _ _).1, (hrphys _ _ _).1,
      (physical_energy g₀ hb (pt r) (V r) (Lχ b)).1,
      (physical_energy g₀ hb (pt r) (V r) (Lχ b)).2, hqp r b⟩
  · have hh := hcont lo ⟨le_rfl, hlt.le⟩
    change Tendsto (fun r => w.toFun (r - lo)) (𝓝[K] lo) (𝓝 (w.toFun (lo - lo))) at hh
    simpa only [sub_self, h0] using hh
  · intro t ht
    have hh := w.norm_toFun_le (t := t - lo) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 lo⟩
    change ‖w.toFun (t - lo)‖ ≤ ‖w.initial‖ + Real.sqrt (hi - lo) * ‖w.deriv‖ at hh
    rw [← w.toFun_zero, h0, hdnorm] at hh
    simpa only [mul_assoc] using hh.trans (add_le_add hp0n
      (mul_le_mul_of_nonneg_left hqb (Real.sqrt_nonneg _)))
  · intro z hz hzrep
    exact Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt (sub_pos.mpr hlt))
      (hzrep.trans he) hz w.continuousOn_toFun
  · exact representative_testing hlt p q p₀ w he hd h0

end Headline
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
