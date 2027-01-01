/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolution
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Localized moving mass in the native time Sobolev dual

Compact smooth multiplication localizes the physical scalar curvature term.
The weak spatial testing identity constructs the dual time derivative.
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

section Multiplication
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma mul_mem (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    MemLp (fun x => φ x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hm.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

private def mulLp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (mul_mem φ hm hb f).toLp _

private lemma mulLp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulLp φ hm hb f =ᵐ[μ] fun x => φ x * f x := MemLp.coeFn_toLp _

private lemma mulLp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    ‖mulLp φ hm hb f‖ ≤ B * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLp_ae φ hm hb f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private def mulOp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous {
    toFun := mulLp φ hm hb
    map_add' := by
      intro f h
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (f+h),mulLp_ae φ hm hb f,
        mulLp_ae φ hm hb h,Lp.coeFn_add f h,
        Lp.coeFn_add (mulLp φ hm hb f) (mulLp φ hm hb h)] with x h1 h2 h3 h4 h5
      simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (c • f),mulLp_ae φ hm hb f,
        Lp.coeFn_smul c f,Lp.coeFn_smul c (mulLp φ hm hb f)] with x h1 h2 h3 h4
      simp only [h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,RingHom.id_apply]
      ring } B (mulLp_bound φ hm hb)

private lemma mulOp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulOp φ hm hb f =ᵐ[μ] fun x => φ x * f x := mulLp_ae φ hm hb f

private lemma mulOp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) : ‖mulOp φ hm hb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

private lemma mulOp_inner (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f h : Lp ℝ 2 μ) :
    ⟪mulOp φ hm hb f,h⟫_ℝ = ∫ x, φ x * (f x * h x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae φ hm hb f] with x hx
  simp only [Real.inner_apply,hx]
  ring

private lemma mulOp_continuous {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (φ : P → X → ℝ) (hm : ∀ t, AEStronglyMeasurable (φ t) μ)
    {B : ℝ} (hb : ∀ t x, ‖φ t x‖ ≤ B)
    (hc : ∀ x, Continuous (fun t => φ t x)) (f : Lp ℝ 2 μ) :
    Continuous (fun t => mulOp (φ t) (hm t) (hb t) f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let A := fun t => mulOp (φ t) (hm t) (hb t) f
  have he (t) : ‖A t - A s‖^2 = ∫ x, ((φ t x - φ s x) * f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A t) (A s),mulOp_ae (φ t) (hm t) (hb t) f,
      mulOp_ae (φ s) (hm s) (hb s) f] with x hx hy hz
    change (A t : X → ℝ) x = _ at hy
    change (A s : X → ℝ) x = _ at hz
    simp only [Real.inner_apply,hx,Pi.sub_apply,hy,hz]
    ring
  have hi : Tendsto (fun t => ∫ x, ((φ t x - φ s x) * f x)^2 ∂μ)
      (𝓝 s) (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (2 * B)^2 * (f x)^2)
    · exact Eventually.of_forall fun t => (((hm t).sub (hm s)).mul
        (Lp.aestronglyMeasurable f)).pow 2
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hh := (norm_sub_le (φ t x) (φ s x)).trans (add_le_add (hb t x) (hb s x))
      rw [Real.norm_eq_abs] at hh
      rw [← sq_abs (φ t x - φ s x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    · exact (Lp.memLp f).integrable_sq.const_mul _
    · exact ae_of_all _ fun x => by simpa using
        ((((hc x).tendsto s).sub (tendsto_const_nhds (x := φ s x))).mul
          (tendsto_const_nhds (x := f x))).pow 2
  have hs : Tendsto (fun t => ‖A t-A s‖^2) (𝓝 s) (𝓝 0) := by
    simpa only [← he,integral_zero] using hi
  have hn : Tendsto (fun t => ‖A t-A s‖) (𝓝 s) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr hn

end Multiplication

private lemma joint_apply {P V W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : P → V →L[ℝ] W) {B : ℝ} (hb : ∀ t, ‖A t‖ ≤ B)
    (hc : ∀ f, Continuous (fun t => A t f)) :
    Continuous (fun p : P × V => A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have he : Tendsto (fun q : P × V => B * ‖q.2-p.2‖) (𝓝 p) (𝓝 0) := by
    have hh : Continuous (fun q : P × V => B * ‖q.2-p.2‖) := by fun_prop
    simpa using hh.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × V => A q.1 q.2 - A q.1 p.2) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ he
    intro q
    rw [← map_sub]
    exact (A q.1).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hb q.1) (norm_nonneg _))
  have ht := ((hc p.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht


private lemma weak_pair_continuous {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ell : P → V →L[ℝ] ℝ) {Q : ℝ} (hb : ∀ t, ‖ell t‖ ≤ Q)
    (hc : ∀ b, Continuous (fun t => ell t b)) (v : P → V) (hv : Continuous v) :
    Continuous (fun t => ell t (v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have he : Tendsto (fun t => Q * ‖v t-v s‖) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Q)).mul
      ((hv.tendsto s).sub (tendsto_const_nhds (x := v s))).norm
  have hd : Tendsto (fun t => ell t (v t)-ell t (v s)) (𝓝 s) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ he
    intro t
    rw [← map_sub]
    exact (ell t).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
  change Tendsto _ (𝓝 s) (𝓝 _)
  simpa using hd.add ((hc (v s)).tendsto s)



private lemma shift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => lo+s) (timeMeasure (hi-lo))
      (volume.restrict (Icc lo hi)) := by
  have h := (measurePreserving_add_right volume lo).restrict_image_emb
    (Homeomorph.addRight lo).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (hi-lo))
  simpa only [timeMeasure,image_add_const_Icc,zero_add,sub_add_cancel,add_comm lo] using h

private lemma dual_measurable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] {lo hi : ℝ}
    (f : ℝ → Y →L[ℝ] ℝ)
    (hf : ∀ y, AEStronglyMeasurable (fun r => f r y) (volume.restrict (Icc lo hi))) :
    AEStronglyMeasurable f (volume.restrict (Icc lo hi)) := by
  have hm := dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable
    (T := hi-lo) (fun s => f (lo+s))
    (fun y => (hf y).comp_measurePreserving (shift_preserving lo hi))
  have h := (innerSL ℝ : Y →L[ℝ] Y →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm
  have he : AEStronglyMeasurable (f ∘ (fun s : ℝ => lo+s)) (timeMeasure (hi-lo)) :=
    h.congr (ae_of_all _ fun s => (InnerProductSpace.toDual ℝ Y).apply_symm_apply (f (lo+s)))
  exact ((shift_preserving lo hi).aestronglyMeasurable_comp_iff
    ((Homeomorph.addLeft lo).isClosedEmbedding.measurableEmbedding)).mp he

private lemma weak_pair_on_compact {P Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (u : P → Y) (hu : ∀ y, Continuous (fun t => ⟪u t, y⟫_ℝ))
    (v : P → Y) (hv : Continuous v) : Continuous (fun t => ⟪u t,v t⟫_ℝ) := by
  obtain ⟨Q,hQ⟩ := banach_steinhaus (g := fun t => InnerProductSpace.toDual ℝ Y (u t)) (by
    intro y
    obtain ⟨Q,hQ⟩ := isCompact_univ.exists_bound_of_continuousOn (hu y).continuousOn
    exact ⟨Q,fun t => hQ t (mem_univ t)⟩)
  exact weak_pair_continuous (fun t => InnerProductSpace.toDual ℝ Y (u t)) hQ hu v hv

private lemma abstract_mass_weak_continuous {P Y : Type*}
    [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : P → Y ≃L[ℝ] (Y →L[ℝ] ℝ))
    (hc : Continuous (fun p : P × Y => J p.1 p.2))
    (hs : ∀ t a b, J t a b = J t b a)
    (u : P → Y) (hu : ∀ b, Continuous (fun t => ⟪u t, b⟫_ℝ)) (b : Y) :
    Continuous (fun t => J t (u t) b) := by
  let v : P → Y := fun t => (InnerProductSpace.toDual ℝ Y).symm (J t b)
  have hj : Continuous (fun t => J t b) := hc.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous v := (InnerProductSpace.toDual ℝ Y).symm.continuous.comp hj
  refine (weak_pair_on_compact u hu v hv).congr ?_
  intro t
  rw [real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply).trans (hs t b (u t))

private lemma time_apply_memLp {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] {lo hi : ℝ} (hlt : lo ≤ hi)
    (A : Icc lo hi → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hc : ∀ a b, Continuous (fun t => A t a b)) {N : ℝ}
    (hb : ∀ t, ‖A t‖ ≤ N) (v : Lp Y 2 (volume.restrict (Icc lo hi))) :
    ∃ hm : MemLp (fun r => A (projIcc lo hi hlt r) (v r)) 2
        (volume.restrict (Icc lo hi)),
      ‖hm.toLp _‖ ≤ N*‖v‖ := by
  have hm : AEStronglyMeasurable (fun r => A (projIcc lo hi hlt r) (v r))
      (volume.restrict (Icc lo hi)) := by
    apply AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
    · intro a
      apply dual_measurable
      intro b
      exact ((hc a b).comp continuous_projIcc).aestronglyMeasurable
    · exact Lp.aestronglyMeasurable v
  have hbound (r : ℝ) : ‖A (projIcc lo hi hlt r) (v r)‖ ≤ N*‖v r‖ :=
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
    ‖A.bilinearComp B C‖ ≤ ‖A‖*‖B‖*‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro y z
  calc
    _ ≤ ‖A‖*‖B y‖*‖C z‖ := A.le_opNorm₂ _ _
    _ ≤ ‖A‖*(‖B‖*‖y‖)*(‖C‖*‖z‖) := by
      gcongr
      · exact B.le_opNorm y
      · exact C.le_opNorm z
    _ = _ := by ring

private lemma dual_trajectory_memLp {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] {lo hi : ℝ} (hlt : lo ≤ hi)
    (j : Z →L[ℝ] Y) (hj : ‖j‖ ≤ 1)
    (P : Icc lo hi → Y →L[ℝ] Z →L[ℝ] ℝ) (Q : Icc lo hi → Z →L[ℝ] Z →L[ℝ] ℝ)
    (hP : ∀ a b, Continuous (fun t => P t a b))
    (hQ : ∀ a b, Continuous (fun t => Q t a b))
    {N : ℝ} (hN : 0 ≤ N) (hPb : ∀ t, ‖P t‖ ≤ N) (hQb : ∀ t, ‖Q t‖ ≤ N)
    (F : Lp Y 2 (volume.restrict (Icc lo hi)))
    (V : Lp Z 2 (volume.restrict (Icc lo hi))) (u : Icc lo hi → Y)
    (hae : (fun r => u (projIcc lo hi hlt r)) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => j (V r))) :
    ∃ hp : MemLp (fun r => P (projIcc lo hi hlt r) (u (projIcc lo hi hlt r))) 2
        (volume.restrict (Icc lo hi)),
    ∃ hq : MemLp (fun r => P (projIcc lo hi hlt r) (F r)-Q (projIcc lo hi hlt r) (V r)) 2
        (volume.restrict (Icc lo hi)),
      ‖hp.toLp _‖ ≤ N*‖V‖ ∧ ‖hq.toLp _‖ ≤ N*(‖F‖+‖V‖) := by
  have hjP (t) : ‖(P t).comp j‖ ≤ N := by
    calc
      _ ≤ ‖P t‖*‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*1 := by gcongr; exact hPb t
      _ = _ := mul_one _
  obtain ⟨h0,h0b⟩ := time_apply_memLp hlt (fun t => (P t).comp j)
    (fun a b => hP (j a) b) hjP V
  have heq : (fun r => (P (projIcc lo hi hlt r)).comp j (V r)) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => P (projIcc lo hi hlt r) (u (projIcc lo hi hlt r))) :=
    hae.mono (fun r hr => by
      change P _ (j (V r)) = P _ (u _)
      exact congrArg (P _) hr.symm)
  have hp := (memLp_congr_ae heq).mp h0
  obtain ⟨hF,hFb⟩ := time_apply_memLp hlt P hP hPb F
  obtain ⟨hV,hVb⟩ := time_apply_memLp hlt Q hQ hQb V
  have hq : MemLp (fun r => P (projIcc lo hi hlt r) (F r) -
      Q (projIcc lo hi hlt r) (V r)) 2 (volume.restrict (Icc lo hi)) := hF.sub hV
  refine ⟨hp,hq,?_,?_⟩
  · have he : hp.toLp _ = h0.toLp _ := by
      apply Lp.ext
      filter_upwards [hp.coeFn_toLp,h0.coeFn_toLp,hae] with r hr hs he
      rw [hr,hs,he]
      rfl
    rw [he]
    exact h0b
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

private lemma time_dual_representative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {lo hi : ℝ} (hlt : lo < hi) (p : Icc lo hi → Y →L[ℝ] ℝ)
    (q : ℝ → Y →L[ℝ] ℝ)
    (hc : ∀ y, Continuous (fun t => p t y))
    (hp : MemLp (fun r => p (projIcc lo hi hlt.le r)) 2 (volume.restrict (Icc lo hi)))
    (hq : MemLp q 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ y η, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo lo hi →
      (∫ r in Ioo lo hi, deriv η r * p (projIcc lo hi hlt.le r) y) =
        -∫ r in Ioo lo hi, η r * q r y) :
    ∃ w : timeH1 (Y →L[ℝ] ℝ) (hi-lo),
      (∀ t ∈ Icc (0 : ℝ) (hi-lo), w.toFun t = p (projIcc lo hi hlt.le (lo+t))) ∧
      w.deriv =ᵐ[timeMeasure (hi-lo)] (fun t => q (lo+t)) ∧
      AbsolutelyContinuousOnInterval (fun r => p (projIcc lo hi hlt.le r)) lo hi ∧
      Integrable q (volume.restrict (Icc lo hi)) ∧
      (∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi,
        p (projIcc lo hi hlt.le b)-p (projIcc lo hi hlt.le a) = ∫ r in a..b,q r) := by
  obtain ⟨w,he,hd⟩ := exists_timeH1_dual_of_weak_deriv_on hlt hp hq hw
  have hall (t) (ht : t ∈ Icc (0 : ℝ) (hi-lo)) :
      w.toFun t = p (projIcc lo hi hlt.le (lo+t)) := by
    ext y
    have he' : (fun s => w.toFun s y) =ᵐ[volume.restrict (Icc (0 : ℝ) (hi-lo))]
        (fun s => p (projIcc lo hi hlt.le (lo+s)) y) :=
      he.symm.mono (fun s hs => congrArg (fun L : Y →L[ℝ] ℝ => L y) hs)
    apply Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt (sub_pos.mpr hlt)) he' _ _ ht
    · exact (ContinuousLinearMap.apply ℝ ℝ y).continuous.comp_continuousOn w.continuousOn_toFun
    · exact ((hc y).comp
        ((continuous_projIcc).comp (continuous_const.add continuous_id))).continuousOn
  have hint := hq.integrable (by norm_num)
  have hftc (a) (ha : a ∈ Icc lo hi) (b) (hb : b ∈ Icc lo hi) :
      p (projIcc lo hi hlt.le b)-p (projIcc lo hi hlt.le a) = ∫ r in a..b,q r := by
    have ha' : a-lo ∈ Icc (0 : ℝ) (hi-lo) := ⟨sub_nonneg.mpr ha.1,sub_le_sub_right ha.2 lo⟩
    have hb' : b-lo ∈ Icc (0 : ℝ) (hi-lo) := ⟨sub_nonneg.mpr hb.1,sub_le_sub_right hb.2 lo⟩
    have hh := w.toFun_sub_toFun ha' hb'
    rw [hall _ ha',hall _ hb'] at hh
    have hla : lo+(a-lo) = a := by ring
    have hlb : lo+(b-lo) = b := by ring
    rw [hla,hlb] at hh
    rw [hh]
    calc
      _ = ∫ s in (a-lo)..(b-lo), q (lo+s) := by
        apply intervalIntegral.integral_congr_ae_restrict
        exact ae_mono (Measure.restrict_mono
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha' hb')) le_rfl) hd
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left]
        rw [hla,hlb]
  have hac := ac_primitive hlt.le hint (p (projIcc lo hi hlt.le lo))
  refine ⟨w,hall,hd,?_,hint,hftc⟩
  apply hac.congr
  intro t ht
  have ht' : t ∈ Icc lo hi := by simpa only [uIcc_of_le hlt.le] using ht
  have hh := hftc lo ⟨le_rfl,hlt.le⟩ t ht'
  dsimp only
  rw [← hh]
  abel

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
private lemma scalar_joint {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun z : ℝ × M => metricScalarAt (g z.1) z.2)
      (D.regular ×ˢ (univ : Set M)) := by
  apply DifferentialGeometry.PDE.RicciFlow.scalarCont_of_joint g D.regular
    D.regular_isOpen.uniqueDiffOn
  intro p
  apply chartGramMatrix_joint_contMDiffOn g D.regular
  intro z hz
  exact (hg.metricCLMSmoothAt (t := z.1) (x := z.2)
    (D.regular_isOpen.mem_nhds hz.1)).contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma scalar_cutoff_bound {g : ℝ → SmoothRiemannianMetric I M}
    {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    {lo hi : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (χ : M → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (t : Icc lo hi) (x : M),
      ‖metricScalarAt (g t) x * χ x‖ ≤ R := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hχ
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn
    ((scalar_joint hg).mono (prod_mono hKD (subset_univ _)))
  refine ⟨max 0 B * max 0 A, mul_nonneg (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro t x
  by_cases hx : x ∈ tsupport χ
  · rw [norm_mul]
    exact mul_le_mul ((hB (t,x) ⟨t.property,hx⟩).trans (le_max_right _ _))
      ((hA x).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
    exact mul_nonneg (le_max_left _ _) (le_max_left _ _)


variable (g₀ : SmoothRiemannianMetric I M)
variable (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ}
variable (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
local notation "K" => Icc lo hi
local notation "L" => Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
local notation "X" => TensorH1Compl g₀ 0 0

omit [I.Boundaryless] in
private lemma volume_ac (t : K) :
    riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M g₀ := by
  rw [riemannianVolumeMeasure_eq_withDensity g₀ (g t)]
  exact withDensity_absolutelyContinuous _ _

omit [I.Boundaryless] in
private lemma weighted_mass_pair (t : K) (φ : M → ℝ)
    (hm : AEStronglyMeasurable φ (riemannianVolumeMeasure I M g₀))
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (f b : L) :
    Integrable (fun x => φ x * f x * b x) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricMassEquiv g₀ g hb t (mulOp φ hm hB f) b =
      ∫ x, φ x*f x*b x ∂riemannianVolumeMeasure I M (g t) := by
  have h := scalarMetricMassEquiv_pair g₀ g hb t (mulOp φ hm hB f) b
  have he : (fun x => mulOp φ hm hB f x*b x) =ᵐ[riemannianVolumeMeasure I M (g t)]
      (fun x => φ x*f x*b x) := by
    filter_upwards [(volume_ac g₀ g t).ae_eq (mulOp_ae φ hm hB f)] with x hx
    rw [hx]
  exact ⟨h.1.congr he,h.2.1.trans (integral_congr_ae he)⟩

omit [I.Boundaryless] in
private lemma mass_symm (t : K) (f b : L) :
    scalarMetricMassEquiv g₀ g hb t f b = scalarMetricMassEquiv g₀ g hb t b f := by
  rw [(scalarMetricMassEquiv_pair g₀ g hb t f b).2.1,
    (scalarMetricMassEquiv_pair g₀ g hb t b f).2.1]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => mul_comm _ _)

omit [I.Boundaryless] in
private lemma mass_weak_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (u : K → L)
    (hu : ∀ b, Continuous (fun t => ⟪u t, b⟫_ℝ)) (b : L) :
    Continuous (fun t => scalarMetricMassEquiv g₀ g hb t (u t) b) := by
  apply abstract_mass_weak_continuous (scalarMetricMassEquiv g₀ g hb)
    (scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1
    (mass_symm g₀ g hb) u hu b

private def curvatureMul (χ : M → ℝ) (hχ : Continuous χ)
    {R : ℝ} (hR : ∀ (t : K) (x : M), ‖metricScalarAt (g t) x * χ x‖ ≤ R) (t : K) :
    L →L[ℝ] L :=
  mulOp (fun x => metricScalarAt (g t) x * χ x)
    (((metricScalar_smooth (g t)).continuous.mul hχ).aestronglyMeasurable) (hR t)

private lemma curvatureMul_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (χ : M → ℝ) (hχ : Continuous χ)
    {R : ℝ} (hR : ∀ (t : K) (x : M), ‖metricScalarAt (g t) x * χ x‖ ≤ R) (f : L) :
    Continuous (fun t => curvatureMul g₀ g χ hχ hR t f) := by
  apply mulOp_continuous
  intro x
  have hs : Continuous (fun t : K => metricScalarAt (g t) x) :=
    ContinuousOn.comp_continuous (g := fun z : ℝ × M => metricScalarAt (g z.1) z.2)
      (f := fun t : K => ((t : ℝ), x)) (scalar_joint hg)
      (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨hKD t.property, mem_univ x⟩)
  exact hs.mul continuous_const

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

private lemma cutoff_pair (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B)
    (t : K) (f : L) (b : X) :
    let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
    Integrable (fun x => f x * χ x*scalarH1ToL2 g₀ b x)
      (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricMassEquiv g₀ g hb t f (scalarH1ToL2 g₀ (Lχ b)) =
      ∫ x, f x * χ x*scalarH1ToL2 g₀ b x ∂riemannianVolumeMeasure I M (g t) := by
  dsimp only
  obtain ⟨hm,he⟩ := scalarH1Mul_scalar g₀ χ hχ A B hA hB ha hgrad b
  have hpair := scalarMetricMassEquiv_pair g₀ g hb t f
    (scalarH1ToL2 g₀ (scalarH1Mul g₀ χ hχ A B hA hB ha hgrad b))
  have he' : (fun x => f x*scalarH1ToL2 g₀
      (scalarH1Mul g₀ χ hχ A B hA hB ha hgrad b) x) =ᵐ[riemannianVolumeMeasure I M (g t)]
      (fun x => f x * χ x*scalarH1ToL2 g₀ b x) := by
    rw [he]
    filter_upwards [(volume_ac g₀ g t).ae_eq hm.coeFn_toLp] with x hx
    rw [hx]
    ring
  exact ⟨hpair.1.congr he',hpair.2.1.trans (integral_congr_ae he')⟩

private lemma cutoff_core (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) =
      smoothToTensorH1Compl g₀ 0 0
        ⟨SmoothCcTensor.ofScalar g₀ (fun x => χ x*ψ x) (hχ.mul hψ) hψc.mul_left⟩ := by
  rw [scalarH1Mul_core]
  congr 1
  simp only [scalarH1MulCore,SmoothCcTensor.scalar0_ofScalar]

private def localMass (Lχ : X →L[ℝ] X) (t : K) : L →L[ℝ] X →L[ℝ] ℝ :=
  (scalarMetricMassEquiv g₀ g hb t).toContinuousLinearMap.bilinearComp
    (ContinuousLinearMap.id ℝ L) ((scalarH1ToL2 g₀).comp Lχ)

private def localEnergy (Lχ : X →L[ℝ] X) (t : K) : X →L[ℝ] X →L[ℝ] ℝ :=
  (scalarMetricFamilyEnergy g₀ g hb t).bilinearComp (ContinuousLinearMap.id ℝ X) Lχ

private def localReaction (χ : M → ℝ) (hχ : Continuous χ)
    {R : ℝ} (hR : ∀ (t : K) (x : M), ‖metricScalarAt (g t) x * χ x‖ ≤ R) (t : K) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  (scalarMetricMassEquiv g₀ g hb t).toContinuousLinearMap.bilinearComp
    ((curvatureMul g₀ g χ hχ hR t).comp (scalarH1ToL2 g₀)) (scalarH1ToL2 g₀)

private lemma localMass_bound (Lχ : X →L[ℝ] X) (t : K) :
    ‖localMass g₀ g hb Lχ t‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E)*‖Lχ‖ := by
  apply le_trans (bilin_comp_bound _ _ _)
  have hj := scalar_map_bound g₀
  have hc := ContinuousLinearMap.opNorm_comp_le (scalarH1ToL2 g₀) Lχ
  have hh : ‖(scalarH1ToL2 g₀).comp Lχ‖ ≤ ‖Lχ‖ := by
    calc
      _ ≤ ‖scalarH1ToL2 g₀‖*‖Lχ‖ := hc
      _ ≤ 1*‖Lχ‖ := mul_le_mul_of_nonneg_right hj (norm_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ Real.sqrt (C ^ Module.finrank ℝ E)*1*‖Lχ‖ := by
      gcongr
      · exact (scalarMetricMassEquiv_bounds g₀ g hb t).1
      · exact ContinuousLinearMap.norm_id_le
    _ = _ := by ring

private lemma localEnergy_bound (Lχ : X →L[ℝ] X) (t : K) :
    ‖localEnergy g₀ g hb Lχ t‖ ≤ |Real.sqrt (C ^ Module.finrank ℝ E)*C| *‖Lχ‖ := by
  apply le_trans (bilin_comp_bound _ _ _)
  calc
    _ ≤ |Real.sqrt (C ^ Module.finrank ℝ E)*C| *1*‖Lχ‖ := by
      gcongr
      · exact energy_bound g₀ g hb t
      · exact ContinuousLinearMap.norm_id_le
    _ = _ := by ring

private lemma localReaction_bound (χ : M → ℝ) (hχ : Continuous χ)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ (t : K) (x : M), ‖metricScalarAt (g t) x * χ x‖ ≤ R) (t : K) :
    ‖localReaction g₀ g hb χ hχ hR t‖ ≤ Real.sqrt (C ^ Module.finrank ℝ E)*R := by
  apply le_trans (bilin_comp_bound _ _ _)
  have hj := scalar_map_bound g₀
  have hr : ‖curvatureMul g₀ g χ hχ hR t‖ ≤ R := mulOp_bound _ _ hR0 _
  have hc : ‖(curvatureMul g₀ g χ hχ hR t).comp (scalarH1ToL2 g₀)‖ ≤ R := by
    calc
      _ ≤ ‖curvatureMul g₀ g χ hχ hR t‖*‖scalarH1ToL2 g₀‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ R*1 := by gcongr
      _ = _ := mul_one _
  calc
    _ ≤ Real.sqrt (C ^ Module.finrank ℝ E)*R*1 := by
      gcongr
      exact (scalarMetricMassEquiv_bounds g₀ g hb t).1
    _ = _ := mul_one _

private lemma localMass_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (Lχ : X →L[ℝ] X) (f : L) (b : X) :
    Continuous (fun t => localMass g₀ g hb Lχ t f b) := by
  change Continuous (fun t : K => scalarMetricMassEquiv g₀ g hb t f
    (scalarH1ToL2 g₀ (Lχ b)))
  have hc : Continuous (fun t : K => scalarMetricMassEquiv g₀ g hb t f) :=
    Continuous.comp (g := fun p : K × L => scalarMetricMassEquiv g₀ g hb p.1 p.2)
      (f := fun t : K => (t,f)) (scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1
      (continuous_id.prodMk continuous_const)
  exact (ContinuousLinearMap.apply ℝ ℝ (scalarH1ToL2 g₀ (Lχ b))).continuous.comp hc

private lemma localEnergy_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (Lχ : X →L[ℝ] X) (a b : X) :
    Continuous (fun t => localEnergy g₀ g hb Lχ t a b) := by
  change Continuous (fun t : K => scalarMetricFamilyEnergy g₀ g hb t a (Lχ b))
  exact Continuous.comp
    (g := fun p : K × (X × X) => scalarMetricFamilyEnergy g₀ g hb p.1 p.2.1 p.2.2)
    (f := fun t : K => (t,(a,Lχ b))) (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2
    (continuous_id.prodMk continuous_const)

private lemma localReaction_continuous {D : RealTimeInterval} (hg : MetricFamilySmoothOn D g)
    (hKD : K ⊆ D.regular) (χ : M → ℝ) (hχ : Continuous χ)
    {R : ℝ} (hR : ∀ (t : K) (x : M), ‖metricScalarAt (g t) x * χ x‖ ≤ R) (a b : X) :
    Continuous (fun t => localReaction g₀ g hb χ hχ hR t a b) := by
  have hc := curvatureMul_continuous g₀ g hg hKD χ hχ hR (scalarH1ToL2 g₀ a)
  have hm : Continuous (fun t => scalarMetricMassEquiv g₀ g hb t
      (curvatureMul g₀ g χ hχ hR t (scalarH1ToL2 g₀ a))) :=
    Continuous.comp (g := fun p : K × L => scalarMetricMassEquiv g₀ g hb p.1 p.2)
      (f := fun t : K => (t,curvatureMul g₀ g χ hχ hR t (scalarH1ToL2 g₀ a)))
      (scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1 (continuous_id.prodMk hc)
  exact (ContinuousLinearMap.apply ℝ ℝ (scalarH1ToL2 g₀ b)).continuous.comp hm

private lemma localReaction_pair (χ : M → ℝ) (hχ : Continuous χ)
    {R : ℝ} (hR : ∀ (t : K) (x : M), ‖metricScalarAt (g t) x * χ x‖ ≤ R)
    (t : K) (a b : X) :
    Integrable (fun x => metricScalarAt (g t) x*scalarH1ToL2 g₀ a x * χ x*scalarH1ToL2 g₀ b x)
      (riemannianVolumeMeasure I M (g t)) ∧
    localReaction g₀ g hb χ hχ hR t a b =
      ∫ x, metricScalarAt (g t) x*scalarH1ToL2 g₀ a x * χ x*scalarH1ToL2 g₀ b x
        ∂riemannianVolumeMeasure I M (g t) := by
  have hh := weighted_mass_pair g₀ g hb t (fun x => metricScalarAt (g t) x * χ x)
    (((metricScalar_smooth (g t)).continuous.mul hχ).aestronglyMeasurable) (hR t)
    (scalarH1ToL2 g₀ a) (scalarH1ToL2 g₀ b)
  have he : (fun x => (metricScalarAt (g t) x * χ x)*scalarH1ToL2 g₀ a x*scalarH1ToL2 g₀ b x) =
      (fun x => metricScalarAt (g t) x*scalarH1ToL2 g₀ a x * χ x*scalarH1ToL2 g₀ b x) := by
    funext x
    ring
  exact ⟨he ▸ hh.1,hh.2.trans (congrArg (fun f => ∫ x,f x ∂riemannianVolumeMeasure I M (g t)) he)⟩

private lemma scalar_core_ae (t : K) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) =ᵐ[riemannianVolumeMeasure I M (g t)] ψ := by
  apply (volume_ac g₀ g t).ae_eq
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  exact (MemLp.coeFn_toLp _).trans (ae_of_all _ (fun x => by
    simp only [SmoothCcTensor.scalar0_ofScalar]))

private lemma weak_from_scalar_core (p q : ℝ → X →L[ℝ] ℝ)
    (hp : MemLp p 2 (volume.restrict K)) (hq : MemLp q 2 (volume.restrict K))
    (hcore : ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo lo hi →
        (∫ r,deriv η r*p r b+η r*q r b ∂volume.restrict K) = 0) :
    ∀ b η, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo lo hi →
      (∫ r in Ioo lo hi,deriv η r*p r b) = -∫ r in Ioo lo hi,η r*q r b := by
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
  have hdp : Integrable (fun r => deriv η r*p r b) (volume.restrict K) := by
    simpa only [smul_eq_mul] using hpi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (hη.continuous_deriv (by norm_cast)) hηc.deriv
  have hdq : Integrable (fun r => η r*q r b) (volume.restrict K) := by
    simpa only [smul_eq_mul] using hqi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hη.continuous hηc
  rw [integral_add hdp hdq] at he
  rw [setIntegral_congr_set Ioo_ae_eq_Icc,setIntegral_congr_set Ioo_ae_eq_Icc]
  exact eq_neg_of_add_eq_zero_left he

end Geometry

section Headline
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact cutoff constructs the actual moving physical mass
and its time Sobolev dual derivative. -/
theorem scalarWeakEvolutionLocalDual
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L₀ := Lp ℝ 2 μ₀
  let X₀ := TensorH1Compl g₀ 0 0
  let K₀ := Icc lo hi
  let ν := volume.restrict K₀
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K₀ => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |χ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B,
    let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
    ∃ N : ℝ, 1 ≤ N ∧
    ∀ (F : Lp L₀ 2 ν) (V : Lp X₀ 2 ν) (u : K₀ → L₀),
      (∀ b : L₀, Continuous (fun t => ⟪u t,b⟫_ℝ)) →
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) →
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u (pt r) x*ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x*ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x*scalarH1ToL2 g₀ (V r) x*ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r*Pψ r+η r*Qψ r) ν ∧
          (∫ r, deriv η r*Pψ r+η r*Qψ r ∂ν) = 0) →
      ∃ (p : K₀ → (X₀ →L[ℝ] ℝ)) (q : ℝ → (X₀ →L[ℝ] ℝ)),
        (∀ (t : K₀) (b : X₀),
          Integrable (fun x => u t x * χ x*scalarH1ToL2 g₀ b x)
            (riemannianVolumeMeasure I M (g t)) ∧
          p t b = ∫ x, u t x * χ x*scalarH1ToL2 g₀ b x
            ∂riemannianVolumeMeasure I M (g t)) ∧
        (∀ t, ‖p t‖ ≤ N*‖u t‖) ∧
        (∀ b : X₀, Continuous (fun t => p t b)) ∧
        (∀ (r : ℝ) (b : X₀),
          Integrable (fun x => F r x * χ x*scalarH1ToL2 g₀ b x) (μ r) ∧
          Integrable (fun x => metricScalarAt (g (pt r)) x*
            scalarH1ToL2 g₀ (V r) x * χ x*scalarH1ToL2 g₀ b x) (μ r) ∧
          Integrable (fun x => (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ b)) x)) (μ r) ∧
          e (pt r) (V r) (Lχ b) = ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ b)) x) ∂μ r ∧
          q r b = (∫ x, F r x * χ x*scalarH1ToL2 g₀ b x ∂μ r) -
            e (pt r) (V r) (Lχ b) -
            ∫ x, metricScalarAt (g (pt r)) x*scalarH1ToL2 g₀ (V r) x*
              χ x*scalarH1ToL2 g₀ b x ∂μ r) ∧
        (∀ r, ‖q r‖ ≤ N*(‖F r‖+‖V r‖)) ∧
        ∃ hp : MemLp (fun r => p (pt r)) 2 ν,
        ∃ hq : MemLp q 2 ν,
          ‖hp.toLp (fun r => p (pt r))‖ ≤ N*‖V‖ ∧
          ‖hq.toLp q‖ ≤ N*(‖F‖+‖V‖) ∧
          ∃ w : timeH1 (X₀ →L[ℝ] ℝ) (hi-lo),
            (∀ t ∈ Icc (0 : ℝ) (hi-lo), w.toFun t = p (pt (lo+t))) ∧
            w.deriv =ᵐ[timeMeasure (hi-lo)] (fun t => q (lo+t)) ∧
            AbsolutelyContinuousOnInterval (fun r => p (pt r)) lo hi ∧
            Integrable q ν ∧
            (∀ a ∈ K₀, ∀ b ∈ K₀, p (pt b)-p (pt a) = ∫ r in a..b, q r)
 := by
  dsimp only
  let K := Icc lo hi
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  obtain ⟨A,B,hA,hB,ha,hgrad⟩ := exists_scalarH1Mul_bounds_of_compactSupport g₀ χ hχ hχc
  refine ⟨A,B,hA,hB,ha,hgrad,?_⟩
  let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
  obtain ⟨R,hR0,hR⟩ := scalar_cutoff_bound hg hKD χ hχ.continuous hχc
  let P := localMass g₀ g hb Lχ
  let Q := fun t : K => localEnergy g₀ g hb Lχ t + localReaction g₀ g hb χ hχ.continuous hR t
  let NP := Real.sqrt (C ^ Module.finrank ℝ E)*‖Lχ‖
  let NQ := |Real.sqrt (C ^ Module.finrank ℝ E)*C| *‖Lχ‖ +
    Real.sqrt (C ^ Module.finrank ℝ E)*R
  let N := 1+NP+NQ
  have hNP : 0 ≤ NP := by positivity
  have hNQ : 0 ≤ NQ := by dsimp [NQ]; positivity
  have hN : 1 ≤ N := by dsimp [N]; linarith
  have hPb (t : K) : ‖P t‖ ≤ N := (localMass_bound g₀ g hb Lχ t).trans (by dsimp [N]; linarith)
  have hQb (t : K) : ‖Q t‖ ≤ N := by
    calc
      _ ≤ ‖localEnergy g₀ g hb Lχ t‖+‖localReaction g₀ g hb χ hχ.continuous hR t‖ := norm_add_le _ _
      _ ≤ NQ := add_le_add (localEnergy_bound g₀ g hb Lχ t)
        (localReaction_bound g₀ g hb χ hχ.continuous hR0 hR t)
      _ ≤ N := by dsimp [N]; linarith
  have hPc (f : L) (b : X) : Continuous (fun t => P t f b) :=
    localMass_continuous g₀ g hb hg hKD Lχ f b
  have hQc (a b : X) : Continuous (fun t => Q t a b) :=
    (localEnergy_continuous g₀ g hb hg hKD Lχ a b).add
      (localReaction_continuous g₀ g hb hg hKD χ hχ.continuous hR a b)
  refine ⟨N,hN,?_⟩
  intro F V u huc hae hw
  let pt := projIcc lo hi hlt.le
  let p := fun t : K => P t (u t)
  let q := fun r => P (pt r) (F r)-Q (pt r) (V r)
  have hphys (t : K) (f : L) (b : X) := cutoff_pair g₀ g hb χ hχ A B hA hB ha hgrad t f b
  have hpp (t : K) (b : X) :
      Integrable (fun x => u t x * χ x*scalarH1ToL2 g₀ b x)
        (riemannianVolumeMeasure I M (g t)) ∧
      p t b = ∫ x,u t x * χ x*scalarH1ToL2 g₀ b x ∂riemannianVolumeMeasure I M (g t) :=
    hphys t (u t) b
  have hpn (t : K) : ‖p t‖ ≤ N*‖u t‖ :=
    ((P t).le_opNorm (u t)).trans (mul_le_mul_of_nonneg_right (hPb t) (norm_nonneg _))
  have hpc (b : X) : Continuous (fun t => p t b) :=
    mass_weak_continuous g₀ g hb hg hKD u huc (scalarH1ToL2 g₀ (Lχ b))
  have hqn (r : ℝ) : ‖q r‖ ≤ N*(‖F r‖+‖V r‖) := by
    calc
      _ ≤ ‖P (pt r) (F r)‖+‖Q (pt r) (V r)‖ := norm_sub_le _ _
      _ ≤ N*‖F r‖+N*‖V r‖ := add_le_add
        (((P _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPb _) (norm_nonneg _)))
        (((Q _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hQb _) (norm_nonneg _)))
      _ = _ := by ring
  have hqp (r : ℝ) (b : X) : q r b =
      (∫ x,F r x * χ x*scalarH1ToL2 g₀ b x ∂riemannianVolumeMeasure I M (g (pt r))) -
      scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) (Lχ b) -
      ∫ x,metricScalarAt (g (pt r)) x*scalarH1ToL2 g₀ (V r) x * χ x*scalarH1ToL2 g₀ b x
        ∂riemannianVolumeMeasure I M (g (pt r)) := by
    change scalarMetricMassEquiv g₀ g hb (pt r) (F r) (scalarH1ToL2 g₀ (Lχ b)) -
      (scalarMetricFamilyEnergy g₀ g hb (pt r) (V r) (Lχ b) +
      localReaction g₀ g hb χ hχ.continuous hR (pt r) (V r) b) = _
    rw [(hphys (pt r) (F r) b).2,(localReaction_pair g₀ g hb χ hχ.continuous hR _ _ _).2]
    ring
  obtain ⟨hp,hq,hpb,hqb⟩ := dual_trajectory_memLp hlt.le (scalarH1ToL2 g₀)
    (scalar_map_bound g₀) P Q hPc hQc (zero_le_one.trans hN) hPb hQb F V u hae
  refine ⟨p,q,hpp,hpn,hpc,?_,hqn,hp,hq,hpb,hqb,?_⟩
  · intro r b
    exact ⟨(hphys (pt r) (F r) b).1,
      (localReaction_pair g₀ g hb χ hχ.continuous hR _ _ _).1,
      (physical_energy g₀ g hb (pt r) (V r) (Lχ b)).1,
      (physical_energy g₀ g hb (pt r) (V r) (Lχ b)).2,hqp r b⟩
  · apply time_dual_representative hlt p q hpc hp hq
    apply weak_from_scalar_core g₀ (fun r => p (pt r)) q hp hq
    intro ψ hψ hψc
    dsimp only
    intro η hη hηc hηs
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    have hcut := cutoff_core g₀ χ hχ A B hA hB ha hgrad ψ hψ hψc
    have h1 (r : ℝ) : p (pt r) b = ∫ x,u (pt r) x*(χ x*ψ x)
        ∂riemannianVolumeMeasure I M (g (pt r)) := by
      rw [(hpp _ b).2]
      apply integral_congr_ae
      filter_upwards [scalar_core_ae g₀ g (pt r) ψ hψ hψc] with x hx
      change scalarH1ToL2 g₀ b x = ψ x at hx
      rw [hx]
      ring
    have h2 (r : ℝ) : q r b =
        (∫ x,F r x*(χ x*ψ x) ∂riemannianVolumeMeasure I M (g (pt r))) -
        scalarMetricFamilyEnergy g₀ g hb (pt r) (V r)
          (smoothToTensorH1Compl g₀ 0 0
            ⟨SmoothCcTensor.ofScalar g₀ (fun x => χ x*ψ x) (hχ.mul hψ) hψc.mul_left⟩) -
        ∫ x,metricScalarAt (g (pt r)) x*scalarH1ToL2 g₀ (V r) x*(χ x*ψ x)
          ∂riemannianVolumeMeasure I M (g (pt r)) := by
      rw [hqp]
      change scalarH1Mul g₀ χ hχ A B hA hB ha hgrad b = _ at hcut
      rw [show Lχ b = _ from hcut]
      congr 1
      · congr 1
        apply integral_congr_ae
        filter_upwards [scalar_core_ae g₀ g (pt r) ψ hψ hψc] with x hx
        change scalarH1ToL2 g₀ b x = ψ x at hx
        rw [hx]
        ring
      · apply integral_congr_ae
        filter_upwards [scalar_core_ae g₀ g (pt r) ψ hψ hψc] with x hx
        change scalarH1ToL2 g₀ b x = ψ x at hx
        rw [hx]
        ring
    have hh := (hw (fun x => χ x*ψ x) (hχ.mul hψ) hψc.mul_left η hη hηc hηs).2
    have he : (fun r => deriv η r*p (pt r) b+η r*q r b) =
        (fun r => deriv η r*(∫ x,u (pt r) x*(χ x*ψ x)
          ∂riemannianVolumeMeasure I M (g (pt r)))+η r*
          ((∫ x,F r x*(χ x*ψ x) ∂riemannianVolumeMeasure I M (g (pt r))) -
            scalarMetricFamilyEnergy g₀ g hb (pt r) (V r)
              (smoothToTensorH1Compl g₀ 0 0
                ⟨SmoothCcTensor.ofScalar g₀ (fun x => χ x*ψ x) (hχ.mul hψ) hψc.mul_left⟩) -
            ∫ x,metricScalarAt (g (pt r)) x*scalarH1ToL2 g₀ (V r) x*(χ x*ψ x)
              ∂riemannianVolumeMeasure I M (g (pt r)))) := by
      funext r
      rw [h1,h2]
    change (∫ r,deriv η r*p (pt r) b+η r*q r b ∂volume.restrict K) = 0
    rw [he]
    exact hh

end Headline
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
