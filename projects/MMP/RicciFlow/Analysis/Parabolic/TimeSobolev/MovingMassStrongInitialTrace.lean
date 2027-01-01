/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.LipschitzMassInitialEnergy
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# The native moving-mass representative and strong initial trace

Dense extension constructs the mass functional on the original Hilbert space.
Coercivity recovers the unique vector at every clock. The scalar energy bounds
its physical norm and proves strong approach to the original initial datum.
The dense-extension continuity argument reuses the method of Bennett Chow's
`ScalarGalerkinMassDual`, without changing that scalar implementation.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private lemma continuous_le_of_ae {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (ha : f ≤ᵐ[timeMeasure T] g) : ∀ t ∈ Icc (0 : ℝ) T, f t ≤ g t := by
  have he : f =ᵐ[timeMeasure T] fun t => min (f t) (g t) := by
    filter_upwards [ha] with t ht
    exact (min_eq_left ht).symm
  have hh := Measure.eqOn_Icc_of_ae_eq volume hT.ne he hf (by fun_prop)
  intro t ht
  rw [hh ht]
  exact min_le_right _ _

private lemma dense_pair_continuous {X L P : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace P]
    (i : X →L[ℝ] L) (hi : DenseRange i) (ell : P → L →L[ℝ] ℝ)
    {K : ℝ} (hb : ∀ t, ‖ell t‖ ≤ K)
    (hc : ∀ z, Continuous (fun t => ell t (i z))) (b : L) :
    Continuous (fun t => ell t b) := by
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp (hi b)
  choose x hx using hy
  have hx' : Tendsto (fun n => i (x n)) atTop (𝓝 b) := by
    simpa only [show (fun n => i (x n)) = y from funext hx] using ht
  have hu : TendstoUniformly (fun (n : ℕ) (t : P) => ell t (i (x n)))
      (fun t => ell t b) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have he : Tendsto (fun n => K * ‖i (x n) - b‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul
        (hx'.sub (tendsto_const_nhds (x := b))).norm
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn t
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact ((ell t).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))).trans_lt hn
  exact hu.continuous (Eventually.of_forall fun n => hc (x n)).frequently

private lemma mass_unique {X L : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (i : X →L[ℝ] L) (hi : DenseRange i)
    (J : L →L[ℝ] L →L[ℝ] ℝ) {C : ℝ} (hC : 0 < C)
    (hco : ∀ a, C * ‖a‖ ^ 2 ≤ J a a) {a b : L}
    (he : ∀ z, J a (i z) = J b (i z)) : a = b := by
  have hp (z : L) : J a z = J b z :=
    hi.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) he
  have h := hco (a - b)
  have hz : J (a - b) (a - b) = 0 := by simp only [map_sub, sub_apply, hp, sub_self]
  rw [hz] at h
  have hs : ‖a - b‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm h (mul_nonneg hC.le (sq_nonneg _)))).resolve_left hC.ne'
  have hn : ‖a - b‖ = 0 := eq_zero_of_pow_eq_zero hs
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem moving_mass_strong_initial_trace
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J)
    (hsym : ∀ t a b, J t a b = J t b a)
    {C : ℝ} (hC : 0 < C) (hco : ∀ t a, C * ‖a‖ ^ 2 ≤ J t a a)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    (f₀ : L) (hp₀ : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ f₀).comp i)
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hEa : E =ᵐ[timeMeasure T]
      (fun t => J (projIcc 0 T hT.le t) (i (U t)) (i (U t))))
    (hE₀ : E 0 = J ⟨0, le_rfl, hT.le⟩ f₀ f₀) :
    ∃ v : Icc (0 : ℝ) T → L,
      (fun t => v (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T] (fun t => i (U t)) ∧
      (∀ t z, J t (v t) (i z) = p.toFun t z) ∧
      (∀ b, Continuous (fun t => J t (v t) b)) ∧
      (∀ b, Continuous (fun t => ⟪v t, b⟫_ℝ)) ∧
      (∀ t, J t (v t) (v t) ≤ E t) ∧
      v ⟨0, le_rfl, hT.le⟩ = f₀ ∧
      Tendsto v (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 f₀) ∧
      Tendsto (fun t => v (projIcc 0 T hT.le t)) (𝓝[Icc 0 T] 0) (𝓝 f₀) ∧
      (∀ w : Icc (0 : ℝ) T → L,
        (∀ t z, J t (w t) (i z) = p.toFun t z) → w = v)
 := by
  classical
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hJ.continuousOn
  let M := Real.sqrt (max 0 B / C)
  have hnorm {t : Icc (0 : ℝ) T} {a : L} (ha : J t a a ≤ E t) : ‖a‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hC).mpr
    calc
      ‖a‖ ^ 2 * C = C * ‖a‖ ^ 2 := mul_comm _ _
      _ ≤ J t a a := hco t a
      _ ≤ E t := ha
      _ ≤ ‖E t‖ := le_abs_self _
      _ ≤ B := hB t t.property
      _ ≤ max 0 B := le_max_right _ _
  have hN' (t : Icc (0 : ℝ) T) : ‖J t‖ ≤ max 0 N := (hN t (mem_univ t)).trans
    (le_max_right _ _)
  let K := max 0 N * M
  have hK : 0 ≤ K := mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hpbound (z : X) (t : Icc (0 : ℝ) T) : ‖p.toFun t z‖ ≤ K * ‖i z‖ := by
    apply continuous_le_of_ae hT
      (p.continuousOn_toFun.clm_apply continuousOn_const).norm continuousOn_const _ t t.property
    filter_upwards [hp, hEa, ae_restrict_mem measurableSet_Icc] with r hr he hrK
    rw [hr]
    have hv : ‖i (U r)‖ ≤ M := hnorm (t := ⟨r, hrK⟩) (by
      simpa only [pt, projIcc_of_mem hT.le hrK] using he.symm.le)
    calc
      _ ≤ ‖J (pt r) (i (U r))‖ * ‖i z‖ := (J (pt r) (i (U r))).le_opNorm _
      _ ≤ (‖J (pt r)‖ * ‖i (U r)‖) * ‖i z‖ := by
        gcongr
        exact (J (pt r)).le_opNorm _
      _ ≤ K * ‖i z‖ := by dsimp only [K]; gcongr; exact hN' _
  let ell := fun t : Icc (0 : ℝ) T => (p.toFun t).toLinearMap.extendOfNorm i.toLinearMap
  have hell (t : Icc (0 : ℝ) T) (z : X) : ell t (i z) = p.toFun t z :=
    LinearMap.extendOfNorm_eq hi ⟨K, fun a => hpbound a t⟩ z
  have hbound (t : Icc (0 : ℝ) T) : ‖ell t‖ ≤ K :=
    LinearMap.opNorm_extendOfNorm_le hi hK (fun z => hpbound z t)
  have hc (b : L) : Continuous (fun t => ell t b) := by
    apply dense_pair_continuous i hi ell hbound
    intro z
    simp only [hell]
    exact continuousOn_iff_continuous_domRestrict.mp
      (p.continuousOn_toFun.clm_apply continuousOn_const)
  have hco' (t : Icc (0 : ℝ) T) : IsCoercive (J t) :=
    ⟨C, hC, fun a => by simpa only [pow_two, mul_assoc] using hco t a⟩
  let A := fun t => (hco' t).continuousLinearEquivOfBilin
  let v := fun t => (A t).symm ((InnerProductSpace.toDual ℝ L).symm (ell t))
  have hv (t : Icc (0 : ℝ) T) (b : L) : J t (v t) b = ell t b := by
    have hh := (hco' t).continuousLinearEquivOfBilin_apply (v t) b
    have he : A t (v t) = (InnerProductSpace.toDual ℝ L).symm (ell t) :=
      (A t).apply_symm_apply _
    change ⟪A t (v t), b⟫_ℝ = J t (v t) b at hh
    rw [he, InnerProductSpace.toDual_symm_apply] at hh
    exact hh.symm
  have hpv (t : Icc (0 : ℝ) T) (z : X) : J t (v t) (i z) = p.toFun t z := by
    rw [hv, hell]
  have hae : (fun t => v (pt t)) =ᵐ[timeMeasure T] (fun t => i (U t)) := by
    filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with t ht htK
    apply mass_unique i hi (J (pt t)) hC (hco (pt t))
    intro z
    rw [hpv]
    simp only [pt, projIcc_of_mem hT.le htK, ht, ContinuousLinearMap.comp_apply]
  have hupper (t : Icc (0 : ℝ) T) : J t (v t) (v t) ≤ E t := by
    have hfixed (z : X) : 2 * ell t (i z) - J t (i z) (i z) ≤ E t := by
      have hh := continuous_le_of_ae hT
        (show ContinuousOn (fun r => 2 * p.toFun r z - J (pt r) (i z) (i z)) (Icc 0 T)
          from (continuousOn_const.mul (p.continuousOn_toFun.clm_apply
            continuousOn_const)).sub
            (((hJ.comp (continuous_projIcc (h := hT.le))).continuousOn.clm_apply
              continuousOn_const).clm_apply continuousOn_const)) hE
      have ha : (fun r => 2 * p.toFun r z - J (pt r) (i z) (i z)) ≤ᵐ[timeMeasure T] E := by
        filter_upwards [hp, hEa] with r hr he
        have hn : 0 ≤ J (pt r) (i (U r) - i z) (i (U r) - i z) :=
          (mul_nonneg hC.le (sq_nonneg _)).trans (hco _ _)
        simp only [map_sub, sub_apply] at hn
        rw [hsym (pt r) (i z) (i (U r))] at hn
        rw [hr, he]
        dsimp only [ContinuousLinearMap.comp_apply]
        linarith
      simpa only [pt, projIcc_of_mem hT.le t.property, hell] using hh ha t t.property
    have hh : 2 * ell t (v t) - J t (v t) (v t) ≤ E t :=
      hi.induction_on (p := fun b => 2 * ell t b - J t b b ≤ E t) (v t)
        (isClosed_le (by fun_prop) continuous_const) hfixed
    rw [← hv] at hh
    linarith
  have hvbound (t : Icc (0 : ℝ) T) : ‖v t‖ ≤ M := hnorm (hupper t)
  have hweak (b : L) : Continuous (fun t => ⟪v t, b⟫_ℝ) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    let w := (A s).symm b
    have hw (t : Icc (0 : ℝ) T) : ⟪v t, b⟫_ℝ = J s (v t) w := by
      rw [hsym]
      have hh := (hco' s).continuousLinearEquivOfBilin_apply w (v t)
      change ⟪A s w, v t⟫_ℝ = _ at hh
      rw [(A s).apply_symm_apply b] at hh
      exact (real_inner_comm _ _).trans hh
    have hd : Tendsto (fun t => J s (v t) w - ell t w) (𝓝 s) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
        (show Tendsto (fun t => ‖J s - J t‖ * M * ‖w‖) (𝓝 s) (𝓝 0) from by
          simpa using (((tendsto_const_nhds (x := J s)).sub (hJ.tendsto s)).norm.mul
            (tendsto_const_nhds (x := M))).mul (tendsto_const_nhds (x := ‖w‖)))
      rw [← hv]
      change ‖(J s - J t) (v t) w‖ ≤ _
      exact ((J s - J t) (v t)).le_opNorm w |>.trans
        (mul_le_mul_of_nonneg_right ((J s - J t).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left (hvbound t) (norm_nonneg _))) (norm_nonneg _))
    have hh := hd.add ((hc w).tendsto s)
    change Tendsto _ (𝓝 s) (𝓝 _)
    simpa only [sub_add_cancel, zero_add, ← hw, ← hv] using hh
  let s : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hinit : v s = f₀ := by
    apply mass_unique i hi (J s) hC (hco s)
    intro z
    rw [hpv]
    change p.toFun 0 z = _
    rw [hp₀]
    rfl
  have hstrong : Tendsto v (𝓝 s) (𝓝 f₀) := by
    have hnorm' (t : Icc (0 : ℝ) T) : C * ‖v t - f₀‖ ^ 2 ≤
        E t - 2 * ell t f₀ + J t f₀ f₀ := by
      have hh := hco t (v t - f₀)
      simp only [map_sub, sub_apply] at hh
      rw [hsym t f₀ (v t)] at hh
      simp only [hv] at hh
      have hu := hupper t
      rw [hv] at hu
      linarith
    have ht : Tendsto (fun t : Icc (0 : ℝ) T =>
        E t - 2 * ell t f₀ + J t f₀ f₀) (𝓝 s) (𝓝 0) := by
      have hec := continuousOn_iff_continuous_domRestrict.mp hE
      have hmc : Continuous (fun t => J t f₀ f₀) := by fun_prop
      have hh := ((hec.sub ((hc f₀).const_mul 2)).add hmc).tendsto s
      have hz : E s - 2 * ell s f₀ + J s f₀ f₀ = 0 := by
        rw [← hv, hinit]
        change E 0 - 2 * J s f₀ f₀ + J s f₀ f₀ = 0
        rw [hE₀]
        ring
      change Tendsto (fun t : Icc (0 : ℝ) T => E t - 2 * ell t f₀ + J t f₀ f₀)
        (𝓝 s) (𝓝 (E s - 2 * ell s f₀ + J s f₀ f₀)) at hh
      rwa [hz] at hh
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hC (sq_pos_of_pos hε)))] with t ht'
    rw [dist_eq_norm]
    have hh := (hnorm' t).trans_lt ht'
    have hh' : ‖v t - f₀‖ ^ 2 < ε ^ 2 := by
      by_contra hn
      have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hC.le
      linarith
    nlinarith [norm_nonneg (v t - f₀)]
  refine ⟨v, hae, hpv, ?_, hweak, hupper, hinit, hstrong, ?_, ?_⟩
  · intro b
    simpa only [hv] using hc b
  · have hpt : Tendsto pt (𝓝[Icc 0 T] 0) (𝓝 s) := by
      simpa only [pt, projIcc_left, s] using
        ((continuous_projIcc (h := hT.le)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hstrong.comp hpt
  · intro w hw
    funext t
    exact mass_unique i hi (J t) hC (hco t) (fun z => (hw t z).trans (hpv t z).symm)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
