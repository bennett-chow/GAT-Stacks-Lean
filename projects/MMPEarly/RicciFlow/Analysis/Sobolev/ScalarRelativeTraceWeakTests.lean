/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativePrimitiveZeroWeakIdentity

/-!
# Relative scalar trace weak tests

The named homogeneous scalar evolution satisfies the weak identity with actual
primitive endpoints and the terminal-minus-initial boundary term. One existing
supported spatial family retains its complete primitive-zero suite and supplies
endpoint-preserving finite tests, exact native balances and a vanishing corrected
physical residual. The zero-time case permits equal nonzero endpoints.
-/

noncomputable section
open Set MeasureTheory Filter Metric TopologicalSpace
open scoped Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
section AffineBridge
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private def slabCutoff (T : NNReal) : ContDiffBump ((T : ℝ) / 2) where
  rIn := (T : ℝ) / 2 + 1 / 4
  rOut := (T : ℝ) / 2 + 1 / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private lemma slabCutoff_inner (T : NNReal) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    t ∈ ball ((T : ℝ) / 2) (slabCutoff T).rIn := by
  rw [mem_ball, Real.dist_eq, abs_lt]
  change -((T : ℝ) / 2 + 1 / 4) < t - (T : ℝ) / 2 ∧
    t - (T : ℝ) / 2 < (T : ℝ) / 2 + 1 / 4
  constructor <;> linarith [ht.1, ht.2, T.coe_nonneg]

private lemma slabCutoff_one (T : NNReal) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    slabCutoff T t = 1 :=
  (slabCutoff T).one_of_mem_closedBall
    (mem_closedBall.mpr (le_of_lt (mem_ball.mp (slabCutoff_inner T ht))))

private lemma slabCutoff_support (T : NNReal) :
    tsupport (slabCutoff T : ℝ → ℝ) ⊆ Ioo (-1) ((T : ℝ) + 1) := by
  rw [(slabCutoff T).tsupport_eq]
  intro t ht
  have hd : |t - (T : ℝ) / 2| ≤ (T : ℝ) / 2 + 1 / 2 := by
    simpa only [mem_closedBall, Real.dist_eq, slabCutoff] using ht
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  constructor <;> linarith

private def flatAffine (T : NNReal) (a d : B) : ℝ → B :=
  fun t => slabCutoff T t • (a + t • d)

private lemma flatAffine_regular (T : NNReal) (a d : B) :
    ContDiff ℝ 1 (flatAffine T a d) ∧ HasCompactSupport (flatAffine T a d) ∧
      tsupport (flatAffine T a d) ⊆ Ioo (-1) ((T : ℝ) + 1) := by
  have hc : ContDiff ℝ 1 (flatAffine T a d) :=
    (slabCutoff T).contDiff.smul (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hs : tsupport (flatAffine T a d) ⊆ tsupport (slabCutoff T : ℝ → ℝ) :=
    tsupport_smul_subset_left (slabCutoff T) (fun t => a + t • d)
  refine ⟨hc, (slabCutoff T).hasCompactSupport.smul_right, hs.trans (slabCutoff_support T)⟩

private lemma flatAffine_on_slab (T : NNReal) (a d : B) {t : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) : flatAffine T a d t = a + t • d := by
  simp only [flatAffine, slabCutoff_one T ht, one_smul]

private lemma flatAffine_deriv_on_slab (T : NNReal) (a d : B) {t : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) : HasDerivAt (flatAffine T a d) d t := by
  have hflat := (slabCutoff T).eventuallyEq_one_of_mem_ball (slabCutoff_inner T ht)
  have heq : flatAffine T a d =ᶠ[𝓝 t] (fun s : ℝ => a + s • d) := by
    filter_upwards [hflat] with s hs
    change slabCutoff T s = (1 : ℝ) at hs
    simp only [flatAffine, hs, one_smul]
  have haff : HasDerivAt (fun s : ℝ => a + s • d) d t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add a
  exact haff.congr_of_eventuallyEq heq

private lemma flatAffine_memLp (T : NNReal) (a d : B) :
    MemLp (flatAffine T a d) 2 (volume.restrict (Icc 0 (T : ℝ))) ∧
      MemLp (deriv (flatAffine T a d)) 2 (volume.restrict (Icc 0 (T : ℝ))) := by
  have hr := flatAffine_regular T a d
  exact ⟨hr.1.continuous.memLp_of_hasCompactSupport hr.2.1,
    hr.1.continuous_deriv_one.memLp_of_hasCompactSupport hr.2.1.deriv⟩

private lemma flatAffine_error (T : NNReal) (a d a' d' : B) {t : ℝ}
    (ht : t ∈ Icc 0 (T : ℝ)) :
    ‖flatAffine T a' d' t - flatAffine T a d t‖ ≤ ‖a' - a‖ + (T : ℝ) * ‖d' - d‖ := by
  rw [flatAffine_on_slab T a' d' ht, flatAffine_on_slab T a d ht]
  calc
    ‖a' + t • d' - (a + t • d)‖ = ‖(a' - a) + t • (d' - d)‖ := by
      congr 1
      module
    _ ≤ ‖a' - a‖ + ‖t • (d' - d)‖ := norm_add_le _ _
    _ = ‖a' - a‖ + t * ‖d' - d‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ ‖a' - a‖ + (T : ℝ) * ‖d' - d‖ := by gcongr; exact ht.2

omit [NormedSpace ℝ B] in
private lemma lp_tendsto_of_slab_bound (T : NNReal)
    (f : ℕ → ℝ → B) (z : ℝ → B)
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hz : MemLp z 2 (volume.restrict (Icc 0 (T : ℝ))))
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hclim : Tendsto c atTop (𝓝 0))
    (hb : ∀ n t, t ∈ Icc 0 (T : ℝ) → ‖f n t - z t‖ ≤ c n) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hz.toLp z)) := by
  let ν := volume.restrict (Icc 0 (T : ℝ))
  let an n := (hf n).toLp (f n)
  let a := hz.toLp z
  have hbound n : ‖an n - a‖ ≤
      (measureUnivNNReal ν : ℝ) ^ (2 : ENNReal).toReal⁻¹ * c n := by
    apply Lp.norm_le_of_ae_bound (hc n)
    filter_upwards [Lp.coeFn_sub (an n) a, (hf n).coeFn_toLp, hz.coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t hs hfn hzt ht
    rw [hs, Pi.sub_apply, hfn, hzt]
    exact hb n t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) hbound
  simpa only [mul_zero] using hclim.const_mul
    ((measureUnivNNReal ν : ℝ) ^ (2 : ENNReal).toReal⁻¹)

private lemma flatAffine_convergence (T : NNReal) (a d : B) (an dn : ℕ → B)
    (ha : Tendsto an atTop (𝓝 a)) (hd : Tendsto dn atTop (𝓝 d)) :
    let hm := fun n => flatAffine_memLp T (an n) (dn n)
    let hz := flatAffine_memLp T a d
    Tendsto (fun n => (hm n).1.toLp (flatAffine T (an n) (dn n))) atTop
      (𝓝 (hz.1.toLp (flatAffine T a d))) ∧
    Tendsto (fun n => (hm n).2.toLp (deriv (flatAffine T (an n) (dn n)))) atTop
      (𝓝 (hz.2.toLp (deriv (flatAffine T a d)))) ∧
    TendstoUniformlyOn (fun n => flatAffine T (an n) (dn n)) (flatAffine T a d)
      atTop (Icc 0 (T : ℝ)) := by
  intro hm hz
  have han : Tendsto (fun n => ‖an n - a‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (ha.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))).norm
  have hdn : Tendsto (fun n => ‖dn n - d‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (hd.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => d) atTop (𝓝 d))).norm
  let c := fun n => ‖an n - a‖ + (T : ℝ) * ‖dn n - d‖
  have hc n : 0 ≤ c n := add_nonneg (norm_nonneg _) (mul_nonneg T.coe_nonneg (norm_nonneg _))
  have hclim : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using han.add (hdn.const_mul (T : ℝ))
  have hv := lp_tendsto_of_slab_bound T _ _ (fun n => (hm n).1) hz.1 c hc hclim
    (fun n t ht => flatAffine_error T a d (an n) (dn n) ht)
  have hder := lp_tendsto_of_slab_bound T _ _ (fun n => (hm n).2) hz.2
    (fun n => ‖dn n - d‖) (fun n => norm_nonneg _) hdn (by
      intro n t ht
      rw [(flatAffine_deriv_on_slab T (an n) (dn n) ht).deriv,
        (flatAffine_deriv_on_slab T a d ht).deriv])
  refine ⟨hv, hder, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hclim.eventually (isOpen_Iio.mem_nhds hε)] with n hn t ht
  rw [dist_comm, dist_eq_norm]
  exact (flatAffine_error T a d (an n) (dn n) ht).trans_lt hn

variable [CompleteSpace B]

private lemma subtract_affine_pair (T : NNReal) (a b d : B)
    (hTd : (T : ℝ) • d = b - a)
    (u du : Lp B 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 (T : ℝ)),
      u t = a + ∫ s in (0 : ℝ)..t, du s)
    (hterminal : b = a + ∫ s in (0 : ℝ)..(T : ℝ), du s) :
    let hm := flatAffine_memLp T a d
    let x := u - hm.1.toLp (flatAffine T a d)
    let dx := du - hm.2.toLp (deriv (flatAffine T a d))
    (∀ᵐ t ∂volume.restrict (Icc 0 (T : ℝ)), x t = ∫ s in (0 : ℝ)..t, dx s) ∧
      (∫ s, dx s ∂volume.restrict (Icc 0 (T : ℝ))) = 0 ∧
      ∀ t ∈ Icc 0 (T : ℝ),
        (∫ s in (0 : ℝ)..t, dx s) = (∫ s in (0 : ℝ)..t, du s) - t • d := by
  intro hm x dx
  let ν := volume.restrict (Icc 0 (T : ℝ))
  have hdx : (dx : ℝ → B) =ᵐ[ν] (fun s => du s - d) := by
    filter_upwards [Lp.coeFn_sub du (hm.2.toLp (deriv (flatAffine T a d))),
      hm.2.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with s hs hd ht
    rw [hs, Pi.sub_apply, hd, (flatAffine_deriv_on_slab T a d ht).deriv]
  have hint t (ht : t ∈ Icc 0 (T : ℝ)) :
      (∫ s in (0 : ℝ)..t, dx s) = (∫ s in (0 : ℝ)..t, du s) - t • d := by
    have hi : IntervalIntegrable (du : ℝ → B) volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      have hdu : IntegrableOn (du : ℝ → B) (Icc 0 (T : ℝ)) :=
        (Lp.memLp du).integrable (by norm_num)
      exact hdu.mono_set (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
    have he : (dx : ℝ → B) =ᵐ[volume.restrict (uIoc 0 t)] (fun s => du s - d) := by
      apply ae_restrict_of_ae_restrict_of_subset _ hdx
      rw [uIoc_of_le ht.1]
      exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_congr_ae_restrict he,
      intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  refine ⟨?_, ?_, hint⟩
  · filter_upwards [Lp.coeFn_sub u (hm.1.toLp (flatAffine T a d)), hm.1.coeFn_toLp,
      hu, ae_restrict_mem measurableSet_Icc] with t hs hv hut ht
    rw [hs, Pi.sub_apply, hv, flatAffine_on_slab T a d ht, hut, hint t ht]
    abel
  · have heq : (∫ s in (0 : ℝ)..(T : ℝ), dx s) = (∫ s, dx s ∂ν) := by
      simpa only [restrict_Ioc_eq_restrict_Icc] using
        (intervalIntegral.integral_of_le (μ := volume) (f := fun s : ℝ => dx s) T.coe_nonneg)
    rw [← heq, hint (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩, hTd]
    apply sub_eq_zero.mpr
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hterminal.symm

end AffineBridge
section MappedCurves
variable {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

private lemma mapped_regularity (A : ℝ → B) (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) {s : Set ℝ} (hs : tsupport A ⊆ s) (L : B →L[ℝ] C) :
    ContDiff ℝ 1 (L ∘ A) ∧
      (∀ t, HasDerivAt (L ∘ A) (L (deriv A t)) t) ∧
      deriv (L ∘ A) = L ∘ deriv A ∧ HasCompactSupport (L ∘ A) ∧
      tsupport (L ∘ A) ⊆ s ∧ tsupport (L ∘ deriv A) ⊆ s := by
  have hd t : HasDerivAt (L ∘ A) (L (deriv A t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (((hA.differentiable (by norm_num)) t).hasDerivAt)
  have heq : deriv (L ∘ A) = L ∘ deriv A := funext fun t => (hd t).deriv
  have hs' : tsupport (L ∘ A) ⊆ s := (tsupport_comp_subset L.map_zero A).trans hs
  refine ⟨L.contDiff.comp hA, hd, heq, hc.comp_left L.map_zero, hs', ?_⟩
  rw [← heq]
  exact tsupport_deriv_subset.trans hs'
end MappedCurves

section AddAffine
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma add_affine_curves
    (P : ℕ → Submodule ℝ B) (proj : ∀ n, B →L[ℝ] P n)
    (T : NNReal) (a d : B)
    (hpa : Tendsto (fun n => (proj n a : B)) atTop (𝓝 a))
    (hpd : Tendsto (fun n => (proj n d : B)) atTop (𝓝 d))
    (x dx : Lp B 2 (volume.restrict (Icc 0 (T : ℝ))))
    (ρ : ∀ n, ℝ → P n)
    (hρ : ∀ n, ContDiff ℝ 1 (ρ n) ∧ HasCompactSupport (ρ n) ∧
      tsupport (ρ n) ⊆ Ioo 0 (T : ℝ))
    (hmρ : ∀ n, MemLp (fun t => (ρ n t : B)) 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hmdρ : ∀ n, MemLp (fun t => ((deriv (ρ n) t : P n) : B)) 2
      (volume.restrict (Icc 0 (T : ℝ))))
    (hρlim : Tendsto (fun n => (hmρ n).toLp (fun t => (ρ n t : B))) atTop (𝓝 x))
    (hρdlim : Tendsto (fun n => (hmdρ n).toLp (fun t => ((deriv (ρ n) t : P n) : B)))
      atTop (𝓝 dx))
    (hρuniform : TendstoUniformlyOn (fun n t => (ρ n t : B))
      (fun t => ∫ s in (0 : ℝ)..t, dx s) atTop (Icc 0 (T : ℝ))) :
    let hz := flatAffine_memLp T a d
    ∃ α : ∀ n, ℝ → P n,
      (∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
        tsupport (α n) ⊆ Ioo (-1) ((T : ℝ) + 1)) ∧
      (∀ n, α n 0 = proj n a ∧ α n T = proj n a + (T : ℝ) • proj n d) ∧
      ∃ (hm : ∀ n, MemLp (fun t => (α n t : B)) 2
          (volume.restrict (Icc 0 (T : ℝ))))
        (hmd : ∀ n, MemLp (fun t => ((deriv (α n) t : P n) : B)) 2
          (volume.restrict (Icc 0 (T : ℝ)))),
        Tendsto (fun n => (hm n).toLp (fun t => (α n t : B))) atTop
          (𝓝 (x + hz.1.toLp (flatAffine T a d))) ∧
        Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (α n) t : P n) : B))) atTop
          (𝓝 (dx + hz.2.toLp (deriv (flatAffine T a d)))) ∧
        TendstoUniformlyOn (fun n t => (α n t : B))
          (fun t => (∫ s in (0 : ℝ)..t, dx s) + flatAffine T a d t)
          atTop (Icc 0 (T : ℝ)) := by
  intro hz
  let γ : ∀ n, ℝ → P n := fun n => flatAffine T (proj n a) (proj n d)
  let α : ∀ n, ℝ → P n := fun n t => ρ n t + γ n t
  have hγ n := flatAffine_regular T (proj n a) (proj n d)
  have hα n : ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
      tsupport (α n) ⊆ Ioo (-1) ((T : ℝ) + 1) := by
    refine ⟨(hρ n).1.add (hγ n).1, (hρ n).2.1.add (hγ n).2.1, ?_⟩
    apply (tsupport_add (ρ n) (γ n)).trans
    apply union_subset
    · intro t ht
      have hh := (hρ n).2.2 ht
      constructor <;> linarith [hh.1, hh.2]
    · exact (hγ n).2.2
  have hγmap n : (P n).subtypeL ∘ γ n =
      flatAffine T (proj n a : B) (proj n d : B) := by
    ext t
    simp only [Function.comp_apply, γ, flatAffine, map_smul, map_add]
    rfl
  have hγder n : deriv (flatAffine T (proj n a : B) (proj n d : B)) =
      (P n).subtypeL ∘ deriv (γ n) := by
    have hh := (mapped_regularity (γ n) (hγ n).1 (hγ n).2.1
      (hγ n).2.2 (P n).subtypeL).2.2.1
    rw [hγmap n] at hh
    exact hh
  have hαder n t : deriv (α n) t = deriv (ρ n) t + deriv (γ n) t := by
    exact ((((hρ n).1.differentiable (by norm_num) t).hasDerivAt).add
      (((hγ n).1.differentiable (by norm_num) t).hasDerivAt)).deriv
  have hvalue n t : (α n t : B) = (ρ n t : B) +
      flatAffine T (proj n a : B) (proj n d : B) t := by
    change (ρ n t : B) + (P n).subtypeL (γ n t) = _
    exact congrArg ((ρ n t : B) + ·) (congrFun (hγmap n) t)
  have hderivative n t : ((deriv (α n) t : P n) : B) =
      ((deriv (ρ n) t : P n) : B) +
        deriv (flatAffine T (proj n a : B) (proj n d : B)) t := by
    rw [hαder, Submodule.coe_add]
    exact congrArg (((deriv (ρ n) t : P n) : B) + ·) (congrFun (hγder n) t).symm
  have hβ n := mapped_regularity (α n) (hα n).1 (hα n).2.1 (hα n).2.2 (P n).subtypeL
  have hm n : MemLp (fun t => (α n t : B)) 2 (volume.restrict (Icc 0 (T : ℝ))) :=
    (hβ n).1.continuous.memLp_of_hasCompactSupport (hβ n).2.2.2.1
  have hmd n : MemLp (fun t => ((deriv (α n) t : P n) : B)) 2
      (volume.restrict (Icc 0 (T : ℝ))) := by
    have hh : MemLp (deriv ((P n).subtypeL ∘ α n)) 2
        (volume.restrict (Icc 0 (T : ℝ))) :=
      (hβ n).1.continuous_deriv_one.memLp_of_hasCompactSupport (hβ n).2.2.2.1.deriv
    rw [(hβ n).2.2.1] at hh
    exact hh
  let hγm n := flatAffine_memLp T (proj n a : B) (proj n d : B)
  have hvclass n : (hm n).toLp (fun t => (α n t : B)) =
      (hmρ n).toLp (fun t => (ρ n t : B)) +
        (hγm n).1.toLp (flatAffine T (proj n a : B) (proj n d : B)) := by
    apply Lp.ext
    filter_upwards [(hm n).coeFn_toLp, Lp.coeFn_add
      ((hmρ n).toLp (fun t => (ρ n t : B)))
      ((hγm n).1.toLp (flatAffine T (proj n a : B) (proj n d : B))),
      (hmρ n).coeFn_toLp, (hγm n).1.coeFn_toLp] with t ht hsum hρt hγt
    rw [ht, hsum, Pi.add_apply, hρt, hγt, hvalue]
  have hdclass n : (hmd n).toLp (fun t => ((deriv (α n) t : P n) : B)) =
      (hmdρ n).toLp (fun t => ((deriv (ρ n) t : P n) : B)) +
        (hγm n).2.toLp (deriv (flatAffine T (proj n a : B) (proj n d : B))) := by
    apply Lp.ext
    filter_upwards [(hmd n).coeFn_toLp, Lp.coeFn_add
      ((hmdρ n).toLp (fun t => ((deriv (ρ n) t : P n) : B)))
      ((hγm n).2.toLp (deriv (flatAffine T (proj n a : B) (proj n d : B)))),
      (hmdρ n).coeFn_toLp, (hγm n).2.coeFn_toLp] with t ht hsum hρt hγt
    rw [ht, hsum, Pi.add_apply, hρt, hγt, hderivative]
  have hγconv := flatAffine_convergence T a d
    (fun n => (proj n a : B)) (fun n => (proj n d : B)) hpa hpd
  refine ⟨α, hα, ?_, hm, hmd, ?_, ?_, ?_⟩
  · intro n
    have he0 : ρ n 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl 0) ((hρ n).2.2 h).1)
    have heT : ρ n T = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (T : ℝ)) ((hρ n).2.2 h).2)
    dsimp only [α, γ]
    rw [he0, heT, flatAffine_on_slab T (proj n a) (proj n d) ⟨le_rfl, T.coe_nonneg⟩,
      flatAffine_on_slab T (proj n a) (proj n d) ⟨T.coe_nonneg, le_rfl⟩]
    simp only [zero_smul, add_zero, zero_add, and_self]
  · simpa only [hvclass] using hρlim.add hγconv.1
  · simpa only [hdclass] using hρdlim.add hγconv.2.1
  · rw [Metric.tendstoUniformlyOn_iff] at hρuniform ⊢
    have hg := hγconv.2.2
    rw [Metric.tendstoUniformlyOn_iff] at hg
    intro ε hε
    filter_upwards [hρuniform (ε / 2) (by positivity), hg (ε / 2) (by positivity)]
      with n hn hgn t ht
    rw [hvalue]
    apply (dist_add_add_le _ _ _ _).trans_lt
    have hh := hn t ht
    have hgh := hgn t ht
    linarith
end AddAffine

section PrimitiveContinuity
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma primitive_continuous_on (T : NNReal) (a : B)
    (du : Lp B 2 (volume.restrict (Icc 0 (T : ℝ)))) :
    ContinuousOn (fun t => a + ∫ s in (0 : ℝ)..t, du s) (Icc 0 (T : ℝ)) := by
  have hi : IntegrableOn (du : ℝ → B) (uIcc 0 (T : ℝ)) := by
    rw [uIcc_of_le T.coe_nonneg]
    exact (Lp.memLp du).integrable (by norm_num)
  have hc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, du s) (Icc 0 (T : ℝ)) := by
    simpa only [uIcc_of_le T.coe_nonneg] using
      intervalIntegral.continuousOn_primitive_interval hi
  have ha : ContinuousOn (fun _ : ℝ => a) (Icc 0 (T : ℝ)) := continuousOn_const
  exact ha.add hc
end PrimitiveContinuity


open Bundle Manifold
open scoped InnerProductSpace Manifold RealInnerProductSpace
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
  DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def massDual (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) : scalarRelativeFormDomain g D →L[ℝ] ℝ :=
  (innerSL ℝ (scalarRelativeToL2 g D a)).comp (scalarRelativeToL2 g D)

private def energyDual (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) : scalarRelativeFormDomain g D →L[ℝ] ℝ :=
  (scalarMinimalEnergy g a).comp (scalarRelativeFormDomain g D).subtypeL

private lemma massDual_continuous (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) :
    Continuous (fun t : ℝ => massDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b)) := by
  have hc := (continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal
  exact (((innerSL ℝ).continuous.comp ((scalarRelativeToL2 g D).continuous.comp hc)).clm_comp
    continuous_const)

private lemma energyDual_continuous (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) :
    Continuous (fun t : ℝ => energyDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b)) := by
  have hc := continuous_subtype_val.comp
    ((continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal)
  exact (((scalarMinimalEnergy g).continuous.comp hc).clm_comp continuous_const)

private lemma massDual_integral (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (t : NNReal) :
    massDual g D (scalarRelativeEvolution g D t b) - massDual g D b =
      -(∫ s in (0 : ℝ)..(t : ℝ), energyDual g D
        (scalarRelativeEvolution g D (Real.toNNReal s) b)) := by
  apply ContinuousLinearMap.ext
  intro c
  have he : IntervalIntegrable (fun s : ℝ => energyDual g D
      (scalarRelativeEvolution g D (Real.toNNReal s) b)) volume 0 (t : ℝ) :=
    (energyDual_continuous g D b).intervalIntegrable 0 t
  rw [sub_apply, neg_apply,
    ContinuousLinearMap.intervalIntegral_apply he]
  exact (scalarRelativeEvolution_weak_identity g D b c t).2

private lemma native_pair_hasDerivAt (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (φ : ℝ → scalarRelativeFormDomain g D)
    (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => massDual g D
      (scalarRelativeEvolution g D (Real.toNNReal s) b) (φ s))
      (-energyDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) +
        massDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b) (deriv φ t)) t := by
  let e : ℝ → scalarRelativeFormDomain g D →L[ℝ] ℝ := fun s =>
    energyDual g D (scalarRelativeEvolution g D (Real.toNNReal s) b)
  have hd := (hasDerivAt_const t (massDual g D b)).sub
    (((energyDual_continuous g D b).integral_hasStrictDerivAt 0 t).hasDerivAt)
  have heq : (fun s : ℝ => massDual g D (scalarRelativeEvolution g D (Real.toNNReal s) b)) =ᶠ[𝓝 t]
      (fun x => massDual g D b - ∫ s in (0 : ℝ)..x, e s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have h := massDual_integral g D b (Real.toNNReal x)
    rw [Real.coe_toNNReal x hx.le] at h
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have hc := hd.congr_of_eventuallyEq heq
  have h := hc.clm_apply (((hφ.differentiable (by norm_num)) t).hasDerivAt)
  simpa only [zero_sub, neg_apply] using h

private lemma native_boundary_balance (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (φ : ℝ → scalarRelativeFormDomain g D)
    (hφ : ContDiff ℝ 1 φ) (T : NNReal) :
    (∫ t in (0 : ℝ)..(T : ℝ), massDual g D
      (scalarRelativeEvolution g D (Real.toNNReal t) b) (deriv φ t)) =
    (∫ t in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g
      (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t)) +
      massDual g D (scalarRelativeEvolution g D T b) (φ T) - massDual g D b (φ 0) := by
  let mass : ℝ → ℝ := fun t => massDual g D
    (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t)
  let energy : ℝ → ℝ := fun t => energyDual g D
    (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t)
  let test : ℝ → ℝ := fun t => massDual g D
    (scalarRelativeEvolution g D (Real.toNNReal t) b) (deriv φ t)
  have hm : Continuous mass := (massDual_continuous g D b).clm_apply hφ.continuous
  have he : Continuous energy := (energyDual_continuous g D b).clm_apply hφ.continuous
  have ht : Continuous test := (massDual_continuous g D b).clm_apply hφ.continuous_deriv_one
  have hiE : IntervalIntegrable energy volume 0 (T : ℝ) := he.intervalIntegrable 0 T
  have hiT : IntervalIntegrable test volume 0 (T : ℝ) := ht.intervalIntegrable 0 T
  have hd t (ht : t ∈ Ioo (0 : ℝ) (T : ℝ)) : HasDerivAt mass (-energy t + test t) t :=
    native_pair_hasDerivAt g D b φ hφ ht.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg
    hm.continuousOn hd (hiE.neg.add hiT)
  have hm0 : mass 0 = massDual g D b (φ 0) := by simp [mass]
  have hmT : mass T = massDual g D (scalarRelativeEvolution g D T b) (φ T) := by
    simp [mass]
  rw [hm0, hmT] at h
  have hadd := intervalIntegral.integral_add hiE.neg hiT
  dsimp only [Pi.neg_apply] at hadd
  rw [hadd, intervalIntegral.integral_neg] at h
  change (∫ t in (0 : ℝ)..(T : ℝ), test t) =
    (∫ t in (0 : ℝ)..(T : ℝ), energy t) +
      massDual g D (scalarRelativeEvolution g D T b) (φ T) - massDual g D b (φ 0)
  linarith

private lemma l2_energy_pair (g : SmoothRiemannianMetric I M) (D : Set M)
    (ν : Measure ℝ) (a b : Lp (scalarRelativeFormDomain g D) 2 ν) :
    let F := scalarRelativeToL2 g D
    Integrable (fun t => scalarMinimalEnergy g (a t) (b t)) ν ∧
      (∫ t, scalarMinimalEnergy g (a t) (b t) ∂ν) =
        ⟪a, b⟫_ℝ - ⟪F.compLp a, F.compLp b⟫_ℝ := by
  intro F
  have hi := (L2.integrable_inner (𝕜 := ℝ) a b).sub
    (L2.integrable_inner (𝕜 := ℝ) (F.compLp a) (F.compLp b))
  have hae : (fun t => ⟪a t, b t⟫_ℝ - ⟪(F.compLp a) t, (F.compLp b) t⟫_ℝ) =ᵐ[ν]
      (fun t => scalarMinimalEnergy g (a t) (b t)) := by
    filter_upwards [F.coeFn_compLp a, F.coeFn_compLp b] with t ha hb
    rw [ha, hb]
    rfl
  refine ⟨hi.congr hae, ?_⟩
  rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner a b)
    (L2.integrable_inner _ _)]
  exact integral_congr_ae hae.symm

private lemma raw_pairings (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (φ ψ : ℝ → scalarRelativeFormDomain g D)
    (hφ : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (hψ : MemLp ψ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let uf := scalarRelativeTimeEvolution g D T f
    Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (φ t)) ν ∧
      (∫ t, ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ ∂ν) =
        ⟪F.compLp uf, F.compLp (hψ.toLp ψ)⟫_ℝ ∧
      (∫ t, scalarMinimalEnergy g (uf t) (φ t) ∂ν) =
        ⟪uf, hφ.toLp φ⟫_ℝ - ⟪F.compLp uf, F.compLp (hφ.toLp φ)⟫_ℝ := by
  intro ν F Z uf
  have hmass : (fun t => ⟪(F.compLp uf) t, (F.compLp (hψ.toLp ψ)) t⟫_ℝ) =ᵐ[ν]
      (fun t => ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ) := by
    filter_upwards [F.coeFn_compLp uf, F.coeFn_compLp (hψ.toLp ψ), hψ.coeFn_toLp,
      scalarRelativeTimeEvolution_realizes g D T f] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have henergy : (fun t => scalarMinimalEnergy g (uf t) ((hφ.toLp φ) t)) =ᵐ[ν]
      (fun t => scalarMinimalEnergy g (uf t) (φ t)) := by
    filter_upwards [hφ.coeFn_toLp] with t ht
    rw [ht]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (F.compLp uf) (F.compLp (hψ.toLp ψ))).congr hmass,
    (l2_energy_pair g D ν uf (hφ.toLp φ)).1.congr henergy, ?_, ?_⟩
  · rw [L2.inner_def]
    exact integral_congr_ae hmass.symm
  · exact (integral_congr_ae henergy).symm.trans (l2_energy_pair g D ν uf (hφ.toLp φ)).2

private lemma rough_boundary_balance (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (φ ψ : ℝ → scalarRelativeFormDomain g D)
    (hφ : ContDiff ℝ 1 φ) (hder : ∀ t, HasDerivAt φ (ψ t) t)
    (hm : MemLp φ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (hmd : MemLp ψ 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) :
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let uf := scalarRelativeTimeEvolution g D T f
    Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (φ t)) ν ∧
      (∫ t, ⟪Z (Real.toNNReal t) f, F (ψ t)⟫_ℝ ∂ν) =
        (∫ t, scalarMinimalEnergy g (uf t) (φ t) ∂ν) +
          ⟪Z T f, F (φ T)⟫_ℝ - ⟪f, F (φ 0)⟫_ℝ := by
  intro ν F Z uf
  have hr := raw_pairings g D T f φ ψ hm hmd
  let S := scalarRelativeTimeEvolution g D T
  let x := hm.toLp φ
  let xd := hmd.toLp ψ
  let A : scalarRelativeL2Domain g D → ℝ := fun z => ⟪F.compLp (S z), F.compLp xd⟫_ℝ
  let B : scalarRelativeL2Domain g D → ℝ := fun z =>
    ⟪S z, x⟫_ℝ - ⟪F.compLp (S z), F.compLp x⟫_ℝ
  let C : scalarRelativeL2Domain g D → ℝ := fun z =>
    ⟪Z T z, F (φ T)⟫_ℝ - ⟪z, F (φ 0)⟫_ℝ
  have hS : Continuous S := S.continuous
  have hFS : Continuous (fun z => F.compLp (S z)) := (F.compLpL 2 ν).continuous.comp hS
  have hA : Continuous A := hFS.inner continuous_const
  have hB : Continuous B := (hS.inner continuous_const).sub (hFS.inner continuous_const)
  have hC : Continuous C := ((Z T).continuous.inner continuous_const).sub
    (continuous_id.inner continuous_const)
  have heq : A = fun z => B z + C z :=
    (scalarRelativeToL2_denseRange g D).equalizer hA (hB.add hC) (by
      funext b
      have hb := raw_pairings g D T (F b) φ ψ hm hmd
      have hφder : deriv φ = ψ := funext fun t => (hder t).deriv
      have hn := native_boundary_balance g D b φ hφ T
      rw [hφder] at hn
      have hnative : (∫ t, massDual g D
          (scalarRelativeEvolution g D (Real.toNNReal t) b) (ψ t) ∂ν) =
          (∫ t, scalarMinimalEnergy g
            (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) ∂ν) +
            massDual g D (scalarRelativeEvolution g D T b) (φ T) - massDual g D b (φ 0) := by
        simpa only [intervalIntegral.integral_of_le T.coe_nonneg,
          restrict_Ioc_eq_restrict_Icc] using hn
      have hmass : (∫ t, ⟪Z (Real.toNNReal t) (F b), F (ψ t)⟫_ℝ ∂ν) =
          ∫ t, massDual g D (scalarRelativeEvolution g D (Real.toNNReal t) b) (ψ t) ∂ν := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        change ⟪scalarRelativeL2Evolution g D (Real.toNNReal t)
          (scalarRelativeToL2 g D b), F (ψ t)⟫_ℝ = _
        rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2]
        rfl
      have henergy : (∫ t, scalarMinimalEnergy g (S (F b) t) (φ t) ∂ν) =
          ∫ t, scalarMinimalEnergy g
            (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) ∂ν := by
        apply integral_congr_ae
        filter_upwards [scalarRelativeTimeEvolution_ae_native g D T b] with t ht
        rw [ht]
      have hboundary : C (F b) =
          massDual g D (scalarRelativeEvolution g D T b) (φ T) - massDual g D b (φ 0) := by
        change ⟪scalarRelativeL2Evolution g D T (scalarRelativeToL2 g D b), F (φ T)⟫_ℝ -
          ⟪F b, F (φ 0)⟫_ℝ = _
        rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2]
        rfl
      change A (F b) = B (F b) + C (F b)
      have hleft : A (F b) = ∫ t, massDual g D
          (scalarRelativeEvolution g D (Real.toNNReal t) b) (ψ t) ∂ν :=
        hb.2.2.1.symm.trans hmass
      have hright : B (F b) = ∫ t, scalarMinimalEnergy g
          (scalarRelativeEvolution g D (Real.toNNReal t) b) (φ t) ∂ν :=
        hb.2.2.2.symm.trans henergy
      rw [hleft, hright, hboundary, hnative]
      ring)
  refine ⟨hr.1, hr.2.1, ?_⟩
  rw [hr.2.2.1, hr.2.2.2]
  have h := congrFun heq f
  change A f = B f + ⟪Z T f, F (φ T)⟫_ℝ - ⟪f, F (φ 0)⟫_ℝ
  dsimp only [C] at h
  linarith

private lemma affine_reduction (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (a b d : scalarRelativeFormDomain g D) (hTd : (T : ℝ) • d = b - a)
    (u du : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (f : scalarRelativeL2Domain g D) :
    let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let uf := scalarRelativeTimeEvolution g D T f
    let hm := flatAffine_memLp T a d
    let x := u - hm.1.toLp (flatAffine T a d)
    let dx := du - hm.2.toLp (deriv (flatAffine T a d))
    Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
      (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
        (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) +
          (⟪Z T f, F b⟫_ℝ - ⟪f, F a⟫_ℝ) +
          ((∫ t, ⟪Z (Real.toNNReal t) f, F (dx t)⟫_ℝ ∂ν) -
            (∫ t, scalarMinimalEnergy g (uf t) (x t) ∂ν)) := by
  intro ν F Z uf hm x dx
  have hr := raw_pairings g D T f (u : ℝ → scalarRelativeFormDomain g D)
    (du : ℝ → scalarRelativeFormDomain g D) (Lp.memLp u) (Lp.memLp du)
  have hc := (flatAffine_regular T a d).1
  have hb := rough_boundary_balance g D T f (flatAffine T a d) (deriv (flatAffine T a d))
    hc (fun t => ((hc.differentiable (by norm_num)) t).hasDerivAt) hm.1 hm.2
  have h0 : flatAffine T a d 0 = a := by
    simpa only [zero_smul, add_zero] using
      flatAffine_on_slab T a d ⟨le_rfl, T.coe_nonneg⟩
  have hT : flatAffine T a d T = b := by
    rw [flatAffine_on_slab T a d ⟨T.coe_nonneg, le_rfl⟩, hTd]
    abel
  have hbeq := hb.2.2
  rw [h0, hT] at hbeq
  have htest : (∫ t, ⟪Z (Real.toNNReal t) f, F (dx t)⟫_ℝ ∂ν) =
      (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) -
        (∫ t, ⟪Z (Real.toNNReal t) f, F (deriv (flatAffine T a d) t)⟫_ℝ ∂ν) := by
    rw [← integral_sub hr.1 hb.1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub du (hm.2.toLp (deriv (flatAffine T a d))),
      hm.2.coeFn_toLp] with t hs ht
    rw [hs, Pi.sub_apply, ht, map_sub, inner_sub_right]
  have henergy : (∫ t, scalarMinimalEnergy g (uf t) (x t) ∂ν) =
      (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) -
        (∫ t, scalarMinimalEnergy g (uf t)
          (flatAffine T a d t : scalarRelativeFormDomain g D) ∂ν) := by
    rw [← integral_sub hr.2.1 hb.2.1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (hm.1.toLp (flatAffine T a d)), hm.1.coeFn_toLp]
      with t hs ht
    change energyDual g D (uf t) (x t) =
      energyDual g D (uf t) (u t) - energyDual g D (uf t) (flatAffine T a d t)
    rw [hs, Pi.sub_apply, ht]
    exact (energyDual g D (uf t)).map_sub _ _
  refine ⟨hr.1, hr.2.1, ?_⟩
  linarith


private lemma family_projection_tendsto
    (g : SmoothRiemannianMetric I M) (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D)))) (A : scalarRelativeFormDomain g D) :
    Tendsto (fun n => (scalarRelativeCountableProjection g D v hv n A :
      scalarRelativeFormDomain g D)) atTop (𝓝 A) := by
  let P := scalarRelativeCountableSpan g D v hv
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  have hdSup : Dense ((iSup P : Submodule ℝ (scalarRelativeFormDomain g D)) :
      Set (scalarRelativeFormDomain g D)) := by
    apply hd.mono
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup P n) hn
  have htop : ⊤ ≤ (⨆ n, P n).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdSup).symm.le
  have hlim := Submodule.starProjection_tendsto_self P hmono A htop
  simpa only [scalarRelativeCountableProjection,
    Submodule.coe_orthogonalProjectionOnto_apply] using hlim


private lemma compact_gradient_pair (g : SmoothRiemannianMetric I M) (f h : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g h x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩) (gradG g ⟨h, hh⟩)
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hnot
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hnot (support_gradFun_subset g f hne)
  exact hx (by simp only [hz, map_zero, zero_apply])

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scalar_pair (μ : Measure M) (f h : M → ℝ)
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x => f x * h x) μ ∧
      (∫ x, f x * h x ∂μ) = ⟪hf.toLp f, hh.toLp h⟫_ℝ := by
  have hae : (fun x => (hf.toLp f) x * (hh.toLp h) x) =ᵐ[μ] (fun x => f x * h x) := by
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hi : Integrable (fun x => (hf.toLp f) x * (hh.toLp h) x) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hh.toLp h)
  refine ⟨hi.congr hae, ?_⟩
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae hae.symm


private lemma family_physical_pair (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0) =
        ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (n : ℕ) (b c : scalarRelativeCountableSpan g D v hv n) :
    let μ := riemannianVolumeMeasure I M g
    let F := scalarRelativeToL2 g D
    Integrable (fun x => J n b x * J n c x) μ ∧
      Integrable (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)) μ ∧
      (∫ x, J n b x * J n c x ∂μ) =
        ⟪F (b : scalarRelativeFormDomain g D), F (c : scalarRelativeFormDomain g D)⟫_ℝ ∧
      (∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x) ∂μ) =
        scalarMinimalEnergy g (b : scalarRelativeFormDomain g D)
          (c : scalarRelativeFormDomain g D) := by
  intro μ F
  have hm := scalar_pair μ (J n b) (J n c) (hmem n b) (hmem n c)
  refine ⟨hm.1, compact_gradient_pair g (J n b) (J n c) (hJ n b).1 (hJ n c).1 (hJ n b).2.1,
    ?_, ?_⟩
  · rw [hm.2, ← hclass, ← hclass]
    rfl
  · rw [← hcom n b, ← hcom n c, scalarMinimalEnergy_smoothToTensorH1Compl]
    dsimp only
    rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]


private lemma time_pair_limits (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hpair : ∀ n (b c : scalarRelativeCountableSpan g D v hv n),
      (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) =
        ⟪scalarRelativeToL2 g D (b : scalarRelativeFormDomain g D),
          scalarRelativeToL2 g D (c : scalarRelativeFormDomain g D)⟫_ℝ ∧
      (∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
        ∂riemannianVolumeMeasure I M g) =
        scalarMinimalEnergy g (b : scalarRelativeFormDomain g D) (c : scalarRelativeFormDomain g D))
    (ν : Measure ℝ)
    (p q : ∀ n, ℝ → scalarRelativeCountableSpan g D v hv n)
    (un vn : ℕ → Lp (scalarRelativeFormDomain g D) 2 ν)
    (hu : ∀ n, ∀ᵐ t ∂ν, un n t = (p n t : scalarRelativeFormDomain g D))
    (hvrep : ∀ n, ∀ᵐ t ∂ν, vn n t = (q n t : scalarRelativeFormDomain g D))
    (u z : Lp (scalarRelativeFormDomain g D) 2 ν)
    (hulim : Tendsto un atTop (𝓝 u)) (hvlim : Tendsto vn atTop (𝓝 z)) :
    let μ := riemannianVolumeMeasure I M g
    let F := scalarRelativeToL2 g D
    let massn := fun n t => ∫ x, J n (p n t) x * J n (q n t) x ∂μ
    let energyn := fun n t => ∫ x,
      g.inner x (gradFun g (J n (p n t)) x) (gradFun g (J n (q n t)) x) ∂μ
    (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν) ∧
      Integrable (fun t => ⟪F (u t), F (z t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (u t) (z t)) ν ∧
      Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
        (𝓝 (∫ t, ⟪F (u t), F (z t)⟫_ℝ ∂ν)) ∧
      Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
        (𝓝 (∫ t, scalarMinimalEnergy g (u t) (z t) ∂ν)) := by
  intro μ F massn energyn
  let j := F
  have hMrep n : massn n =ᵐ[ν] fun t => ⟪(F.compLp (un n)) t, (F.compLp (vn n)) t⟫_ℝ := by
    filter_upwards [hu n, hvrep n, F.coeFn_compLp (un n), F.coeFn_compLp (vn n)]
      with t hp hq hF hG
    rw [hF, hG, hp, hq]
    exact (hpair n (p n t) (q n t)).1
  have hErep n : energyn n =ᵐ[ν] fun t => scalarMinimalEnergy g (un n t) (vn n t) := by
    filter_upwards [hu n, hvrep n] with t hp hq
    rw [hp, hq]
    exact (hpair n (p n t) (q n t)).2
  have htarget : (fun t => ⟪(F.compLp u) t, (F.compLp z) t⟫_ℝ) =ᵐ[ν]
      (fun t => ⟪F (u t), F (z t)⟫_ℝ) := by
    filter_upwards [F.coeFn_compLp u, F.coeFn_compLp z] with t ht hs
    rw [ht, hs]
  have hi n : Integrable (massn n) ν ∧ Integrable (energyn n) ν :=
    ⟨(L2.integrable_inner (𝕜 := ℝ) (F.compLp (un n)) (F.compLp (vn n))).congr (hMrep n).symm,
      (l2_energy_pair g D ν (un n) (vn n)).1.congr (hErep n).symm⟩
  have hmass n : (∫ t, massn n t ∂ν) = ⟪F.compLp (un n), F.compLp (vn n)⟫_ℝ := by
    rw [integral_congr_ae (hMrep n), L2.inner_def]
  have henergy n : (∫ t, energyn n t ∂ν) =
      ⟪un n, vn n⟫_ℝ - ⟪j.compLp (un n), j.compLp (vn n)⟫_ℝ := by
    rw [integral_congr_ae (hErep n)]
    exact (l2_energy_pair g D ν (un n) (vn n)).2
  have hFt : (∫ t, ⟪F (u t), F (z t)⟫_ℝ ∂ν) = ⟪F.compLp u, F.compLp z⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae htarget.symm
  have hFu : Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) :=
    ((F.compLpL 2 ν).continuous.tendsto u).comp hulim
  have hFv : Tendsto (fun n => F.compLp (vn n)) atTop (𝓝 (F.compLp z)) :=
    ((F.compLpL 2 ν).continuous.tendsto z).comp hvlim
  have hju : Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) :=
    ((j.compLpL 2 ν).continuous.tendsto u).comp hulim
  have hjv : Tendsto (fun n => j.compLp (vn n)) atTop (𝓝 (j.compLp z)) :=
    ((j.compLpL 2 ν).continuous.tendsto z).comp hvlim
  refine ⟨hi, (L2.integrable_inner (𝕜 := ℝ) (F.compLp u) (F.compLp z)).congr htarget,
    (l2_energy_pair g D ν u z).1, ?_, ?_⟩
  · simp only [hmass, hFt]
    exact hFu.inner hFv
  · rw [(l2_energy_pair g D ν u z).2]
    simpa only [henergy] using (hulim.inner hvlim).sub (hju.inner hjv)



section NativeCoefficients
variable (g : SmoothRiemannianMetric I M) (D : Set M) (v : ℕ → M → ℝ)
  (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
local notation "Q" => scalarRelativeFormDomain g D
local notation "P" => scalarRelativeCountableSpan g D v hv
local notation "proj" => scalarRelativeCountableProjection g D v hv
private lemma relative_add_affine_curves
    (T : NNReal) (a d : Q)
    (hpa : Tendsto (fun n => (proj n a : Q)) atTop (𝓝 a))
    (hpd : Tendsto (fun n => (proj n d : Q)) atTop (𝓝 d))
    (x dx : Lp Q 2 (volume.restrict (Icc 0 (T : ℝ))))
    (ρ : ∀ n, ℝ → P n)
    (hρ : ∀ n, ContDiff ℝ 1 (ρ n) ∧ HasCompactSupport (ρ n) ∧
      tsupport (ρ n) ⊆ Ioo 0 (T : ℝ))
    (hmρ : ∀ n, MemLp (fun t => (ρ n t : Q)) 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hmdρ : ∀ n, MemLp (fun t => ((deriv (ρ n) t : P n) : Q)) 2
      (volume.restrict (Icc 0 (T : ℝ))))
    (hρlim : Tendsto (fun n => (hmρ n).toLp (fun t => (ρ n t : Q))) atTop (𝓝 x))
    (hρdlim : Tendsto (fun n => (hmdρ n).toLp (fun t => ((deriv (ρ n) t : P n) : Q)))
      atTop (𝓝 dx))
    (hρuniform : TendstoUniformlyOn (fun n t => (ρ n t : Q))
      (fun t => ∫ s in (0 : ℝ)..t, dx s) atTop (Icc 0 (T : ℝ))) :
    let hz := flatAffine_memLp T a d
    ∃ α : ∀ n, ℝ → P n,
      (∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
        tsupport (α n) ⊆ Ioo (-1) ((T : ℝ) + 1)) ∧
      (∀ n, α n 0 = proj n a ∧ α n T = proj n a + (T : ℝ) • proj n d) ∧
      ∃ (hm : ∀ n, MemLp (fun t => (α n t : Q)) 2
          (volume.restrict (Icc 0 (T : ℝ))))
        (hmd : ∀ n, MemLp (fun t => ((deriv (α n) t : P n) : Q)) 2
          (volume.restrict (Icc 0 (T : ℝ)))),
        Tendsto (fun n => (hm n).toLp (fun t => (α n t : Q))) atTop
          (𝓝 (x + hz.1.toLp (flatAffine T a d))) ∧
        Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (α n) t : P n) : Q))) atTop
          (𝓝 (dx + hz.2.toLp (deriv (flatAffine T a d)))) ∧
        TendstoUniformlyOn (fun n t => (α n t : Q))
          (fun t => (∫ s in (0 : ℝ)..t, dx s) + flatAffine T a d t)
          atTop (Icc 0 (T : ℝ)) := by
  exact add_affine_curves (B := Q) P proj T a d hpa hpd x dx ρ hρ hmρ hmdρ
    hρlim hρdlim hρuniform
end NativeCoefficients

/-- Actual Q-valued primitive with specified initial and terminal values.
This is not an endpoint evaluation of an arbitrary Lp representative. -/
def ScalarRelativeTimeTracePair
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (a b : scalarRelativeFormDomain g D)
    (u du : Lp (scalarRelativeFormDomain g D) 2
      (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
    u t = a + ∫ s in (0 : ℝ)..t, du s) ∧
  b = a + ∫ s in (0 : ℝ)..(T : ℝ), du s

/-- Complete intrinsic identity with genuine primitive endpoint data. -/
def ScalarRelativeTraceWeakIdentityFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  ∀ T : NNReal,
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    ∀ (a b : Q) (u du : Lp Q 2 ν),
      ScalarRelativeTimeTracePair g D T a b u du →
      let U : ℝ → Q := fun t => a + ∫ s in (0 : ℝ)..t, du s
      ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = a ∧ U T = b ∧
      (T = 0 → a = b ∧ u = 0 ∧ du = 0) ∧
      ∀ f : K,
        let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
        Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
        Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
        (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
          (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) +
            ⟪Z T f, F b⟫_ℝ - ⟪f, F a⟫_ℝ

private def traceBlock
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
      HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧
        tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      MemLp (J n b) 2 (riemannianVolumeMeasure I M g)) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  let P := scalarRelativeCountableSpan g D v hv
  let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ T : NNReal,
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       ∀ (a b : Q) (u du : Lp Q 2 ν),
         ScalarRelativeTimeTracePair g D T a b u du →
         let U : ℝ → Q := fun t => a + ∫ s in (0 : ℝ)..t, du s
         ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = a ∧ U T = b ∧
         (T = 0 → a = b ∧ u = 0 ∧ du = 0) ∧
         ∃ (α : ∀ n, ℝ → P n),
           (∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
             tsupport (α n) ⊆ Ioo (-1 : ℝ) ((T : ℝ) + 1)) ∧
           (∀ n, α n 0 = scalarRelativeCountableProjection g D v hv n a ∧
             α n T = scalarRelativeCountableProjection g D v hv n b) ∧
           let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
           let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
           let w : ℕ → ℝ → M → ℝ := fun n t => J n (α n t)
           let wd : ℕ → ℝ → M → ℝ := fun n t => J n (deriv (α n) t)
           ∃ (hm : ∀ n, MemLp (β n) 2 ν) (hmd : ∀ n, MemLp (βd n) 2 ν),
             let an : ℕ → Lp Q 2 ν := fun n => (hm n).toLp (β n)
             let adn : ℕ → Lp Q 2 ν := fun n => (hmd n).toLp (βd n)
             (∀ t, α 0 t = 0) ∧
             (∀ n, ContDiff ℝ 1 (β n) ∧
               (∀ t, HasDerivAt (β n) (βd n t) t ∧ deriv (β n) t = βd n t) ∧
               HasCompactSupport (β n) ∧
               tsupport (β n) ⊆ Ioo (-1 : ℝ) ((T : ℝ) + 1)) ∧
             (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
               (∀ t, HasDerivAt (fun s => w n s x) (wd n t x) t) ∧
               HasCompactSupport (fun t => w n t x) ∧
               tsupport (fun t => w n t x) ⊆ Ioo (-1 : ℝ) ((T : ℝ) + 1) ∧
               tsupport (fun t => wd n t x) ⊆ Ioo (-1 : ℝ) ((T : ℝ) + 1)) ∧
             (∀ n t,
               ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n t) ∧ HasCompactSupport (w n t) ∧
               tsupport (w n t) ⊆ scalarRelativeTimeCompactSupport v n ∧
               ContMDiff I 𝓘(ℝ, ℝ) ∞ (wd n t) ∧ HasCompactSupport (wd n t) ∧
               tsupport (wd n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
             (∀ n t,
               j (β n t) = (hmem n (α n t)).toLp (w n t) ∧
               j (βd n t) = (hmem n (deriv (α n) t)).toLp (wd n t)) ∧
             (∀ n t,
               scalarRelativeCompactLift g D (w n t) (hJ n (α n t)).1
                 (hJ n (α n t)).2.1 (hJ n (α n t)).2.2 = β n t ∧
               scalarRelativeCompactLift g D (wd n t) (hJ n (deriv (α n) t)).1
                 (hJ n (deriv (α n) t)).2.1 (hJ n (deriv (α n) t)).2.2 = βd n t) ∧
             Tendsto an atTop (𝓝 u) ∧ Tendsto adn atTop (𝓝 du) ∧
             TendstoUniformlyOn β U atTop (Icc (0 : ℝ) (T : ℝ)) ∧
             Tendsto (fun n => β n 0) atTop (𝓝 a) ∧
             Tendsto (fun n => β n T) atTop (𝓝 b) ∧
             Tendsto (fun n => j.compLp (an n)) atTop (𝓝 (j.compLp u)) ∧
             Tendsto (fun n => j.compLp (adn n)) atTop (𝓝 (j.compLp du)) ∧
             ∀ f : K,
               let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
               let qf : ∀ n, ℝ → P n := fun n t =>
                 scalarRelativeCountableProjection g D v hv n (uf t)
               let wf : ℕ → ℝ → M → ℝ := fun n t => J n (qf n t)
               let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * w n t x ∂μ
               let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * wd n t x ∂μ
               let energyn : ℕ → ℝ → ℝ := fun n t => ∫ x,
                 g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x) ∂μ
               let boundaryn : ℕ → ℝ := fun n =>
                 ⟪Z T f, F (β n T)⟫_ℝ - ⟪f, F (β n 0)⟫_ℝ
               let boundary : ℝ := ⟪Z T f, F b⟫_ℝ - ⟪f, F a⟫_ℝ
               (∀ n t, Integrable (fun x => wf n t x * w n t x) μ ∧
                 Integrable (fun x => wf n t x * wd n t x) μ ∧
                 Integrable (fun x =>
                   g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x)) μ) ∧
               (∀ n t, massn n t = ⟪F (qf n t : Q), F (β n t)⟫_ℝ ∧
                 testn n t = ⟪F (qf n t : Q), F (βd n t)⟫_ℝ ∧
                 energyn n t = scalarMinimalEnergy g (qf n t : Q) (β n t)) ∧
               (∀ n, Integrable (massn n) ν ∧ Integrable (testn n) ν ∧
                 Integrable (energyn n) ν) ∧
               Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) ν ∧
               Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
               Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
               Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
                 (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ ∂ν)) ∧
               Tendsto (fun n => ∫ t, testn n t ∂ν) atTop
                 (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν)) ∧
               Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
                 (𝓝 (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν)) ∧
               (∀ n,
                 Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (βd n t)⟫_ℝ) ν ∧
                 Integrable (fun t => scalarMinimalEnergy g (uf t) (β n t)) ν ∧
                 (∫ t, ⟪Z (Real.toNNReal t) f, F (βd n t)⟫_ℝ ∂ν) =
                   (∫ t, scalarMinimalEnergy g (uf t) (β n t) ∂ν) + boundaryn n) ∧
               ((∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
                 (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) + boundary) ∧
               Tendsto boundaryn atTop (𝓝 boundary) ∧
               Tendsto (fun n => ∫ t, testn n t - energyn n t ∂ν)
                 atTop (𝓝 boundary) ∧
               Tendsto (fun n => (∫ t, testn n t - energyn n t ∂ν) - boundaryn n)
                 atTop (𝓝 0)

/-- Complete joint trace contract. The entire primitive-zero joint body is retained
literally (only its declaration name changes), then one additional trace block is
appended under the SAME spatial family, not a second existential family. -/
def ScalarRelativeTraceWeakTestsJointFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
      HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P := scalarRelativeCountableSpan g D v hv
  DenseRange a ∧ Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 μ),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), j (b : Q) = (hmem n b).toLp (J n b)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (
    ∀ (r : ℝ) (hr : 0 < r) (b : Q) (φ : ℝ → Q), ContDiff ℝ 1 φ →
      let B := scalarRelativeBoundedGenerator g D r hr
      let Z : ℝ → Q := fun t => scalarRelativeBoundedEvolution g D r hr t b
      let Zd : ℝ → Q := fun t => -(B (Z t))
      let F : ℝ → Lp ℝ 2 μ := fun t => r • j (Z t)
      let Y : ℝ → Q := fun t => scalarRelativeVariationalSolution g D r hr (F t)
      let p : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Y t)
      let q : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (φ t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv φ t)
      let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
      let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
      let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
      let mass : ℝ → ℝ := fun t => ⟪j (Z t), j (φ t)⟫_ℝ
      let test : ℝ → ℝ := fun t => ⟪j (Z t), j (deriv φ t)⟫_ℝ
      let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (φ t)
      let massd : ℝ → ℝ := fun t => test t - energy t
      let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * z n t x ∂μ
      let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * zp n t x ∂μ
      let massdn : ℕ → ℝ → ℝ := fun n t =>
        (∫ x, (j (Zd t)) x * z n t x ∂μ) + testn n t
      let energyn : ℕ → ℝ → ℝ := fun n t =>
        ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
      let residual : ℕ → ℝ → ℝ := fun n t =>
        massdn n t + energyn n t - testn n t
      Z 0 = b ∧ ContDiff ℝ 1 Z ∧ Continuous Zd ∧
      ContDiff ℝ 1 F ∧ ContDiff ℝ 1 Y ∧
      (∀ t, HasDerivAt Z (Zd t) t ∧ deriv Z t = Zd t) ∧
      (∀ t (c : Q), scalarMinimalEnergy g (Y t) c = -⟪j (Zd t), j c⟫_ℝ) ∧
      (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
        z n t = scalarRelativeTimeStage g D v hv J n φ t ∧
        zp n t = scalarRelativeTimeStageDerivative g D v hv J n φ t) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
        ContDiff ℝ 1 (fun t => z n t x) ∧ Continuous (fun t => zp n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
      (∀ n t,
        Integrable (fun x => (j (Z t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Zd t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Z t)) x * zp n t x) μ ∧
        Integrable (fun x =>
          g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ) ∧
      (∀ n t,
        massn n t = ⟪j (Z t), j (q n t : Q)⟫_ℝ ∧
        testn n t = ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        massdn n t = ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
          ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        energyn n t = scalarMinimalEnergy g (p n t : Q) (q n t : Q)) ∧
      (∀ n t, massdn n t + scalarMinimalEnergy g (Y t) (q n t : Q) -
        testn n t = 0) ∧
      ContDiff ℝ 1 mass ∧ Continuous massd ∧
      Continuous energy ∧ Continuous test ∧
      (∀ t, HasDerivAt mass (massd t) t) ∧
      (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
        Continuous (energyn n) ∧ Continuous (testn n) ∧ Continuous (residual n)) ∧
      (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn massn mass atTop T ∧
        TendstoUniformlyOn massdn massd atTop T ∧
        TendstoUniformlyOn energyn energy atTop T ∧
        TendstoUniformlyOn testn test atTop T ∧
        TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport φ ∧
        tsupport (fun t => zp n t x) ⊆ tsupport φ) ∧
      ∀ s t : ℝ,
        IntervalIntegrable mass volume s t ∧
        IntervalIntegrable massd volume s t ∧
        IntervalIntegrable energy volume s t ∧
        IntervalIntegrable test volume s t ∧
        (∀ n,
          IntervalIntegrable (massn n) volume s t ∧
          IntervalIntegrable (massdn n) volume s t ∧
          IntervalIntegrable (energyn n) volume s t ∧
          IntervalIntegrable (testn n) volume s t ∧
          IntervalIntegrable (residual n) volume s t ∧
          IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ)) ∧
        (∀ n, (∫ τ in s..t, massdn n τ) = massn n t - massn n s) ∧
        ((∫ τ in s..t, massd τ) = mass t - mass s) ∧
        (mass t - mass s + (∫ τ in s..t, energy τ) -
          (∫ τ in s..t, test τ) = 0) ∧
        (∀ n, (∫ τ in s..t, residual n τ) = massn n t - massn n s +
          (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massn n τ) atTop
          (𝓝 (∫ τ in s..t, mass τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massdn n τ) atTop
          (𝓝 (∫ τ in s..t, massd τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, energyn n τ) atTop
          (𝓝 (∫ τ in s..t, energy τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, testn n τ) atTop
          (𝓝 (∫ τ in s..t, test τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ τ in Icc s t, |residual n τ| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        (tsupport φ ⊆ Ioo s t →
          mass s = 0 ∧ mass t = 0 ∧
          (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) ∧
          (∀ n, massn n s = 0 ∧ massn n t = 0) ∧
          Tendsto (fun n => (∫ τ in s..t, energyn n τ) -
            (∫ τ in s..t, testn n τ)) atTop (𝓝 0))
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal) (f : K),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       let u : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
       let proj : ∀ n, Q →L[ℝ] P n := fun n =>
         scalarRelativeCountableProjection g D v hv n
       let S : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
       let c : ∀ n, Lp (P n) 2 ν := fun n => (proj n).compLp u
       let un : ℕ → Lp Q 2 ν := fun n => (S n).compLp u
       let q : ∀ n, ℝ → P n := fun n s => proj n (u s)
       let w : ℕ → ℝ → M → ℝ := fun n s => J n (q n s)
       let massn : ℕ → ℝ → ℝ := fun n s => ∫ x, (w n s x) ^ 2 ∂μ
       let energyn : ℕ → ℝ → ℝ := fun n s =>
         ∫ x, g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x) ∂μ
       (∀ᵐ s ∂ν, F (u s) = Z (Real.toNNReal s) f) ∧
       (∀ n, StronglyMeasurable (q n) ∧ MemLp (q n) 2 ν ∧
         (∀ x, StronglyMeasurable (fun s => w n s x))) ∧
       (∀ n, ∀ᵐ s ∂ν, c n s = q n s ∧ un n s = (q n s : Q)) ∧
       (∀ n s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n s) ∧
         HasCompactSupport (w n s) ∧
         tsupport (w n s) ⊆ scalarRelativeTimeCompactSupport v n ∧
         tsupport (w n s) ⊆ D ∧
         MemLp (w n s) 2 μ ∧
         Integrable (fun x => (w n s x) ^ 2) μ ∧
         Integrable (fun x =>
           g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x)) μ) ∧
       (∀ n s, scalarRelativeCompactLift g D (w n s)
         (hJ n (q n s)).1 (hJ n (q n s)).2.1 (hJ n (q n s)).2.2 = (q n s : Q)) ∧
       (∀ n s, j (q n s : Q) = (hmem n (q n s)).toLp (w n s)) ∧
       (∀ n s, massn n s = ‖j (q n s : Q)‖ ^ 2 ∧
         energyn n s = scalarMinimalEnergy g (q n s : Q) (q n s : Q) ∧
         massn n s + energyn n s = ‖(q n s : Q)‖ ^ 2 ∧
         0 ≤ massn n s ∧ 0 ≤ energyn n s) ∧
       (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 ∧
         ‖un n‖ ≤ ‖u‖ ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) ≤
           ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2) ∧
       Tendsto un atTop (𝓝 u) ∧
       Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) ∧
       Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) ∧
       Tendsto (fun n => ∫ s, ‖(q n s : Q) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
       Integrable (fun s => ‖Z (Real.toNNReal s) f‖ ^ 2) ν ∧
       Integrable (fun s => scalarMinimalEnergy g (u s) (u s)) ν ∧
       Tendsto (fun n => ∫ s, massn n s ∂ν) atTop
         (𝓝 (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν)) ∧
       Tendsto (fun n => ∫ s, energyn n s ∂ν) atTop
         (𝓝 (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν)) ∧
       (‖Z T f‖ ^ 2 + 2 * (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν) = ‖f‖ ^ 2) ∧
       (∀ b : Q, F b = f → ∀ᵐ s ∂ν,
         u s = scalarRelativeEvolution g D (Real.toNNReal s) b) ∧
       (∀ u' : Lp Q 2 ν, (∀ᵐ s ∂ν, F (u' s) = Z (Real.toNNReal s) f) → u' = u) ∧
       (T = 0 → u = 0 ∧ ∀ n, un n = 0 ∧
         (∫ s, massn n s ∂ν) = 0 ∧ (∫ s, energyn n s ∂ν) = 0)
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       ∀ (u du : Lp Q 2 ν), ScalarRelativeTimePrimitiveZeroPair g D T u du →
       let U : ℝ → Q := fun t => ∫ s in (0 : ℝ)..t, du s
       ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = 0 ∧ U T = 0 ∧
       ∃ (α : ∀ n, ℝ → P n)
         (_ : ∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
           tsupport (α n) ⊆ Ioo (0 : ℝ) (T : ℝ)),
         let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
         let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
         let w : ℕ → ℝ → M → ℝ := fun n t => J n (α n t)
         let wd : ℕ → ℝ → M → ℝ := fun n t => J n (deriv (α n) t)
         ∃ (hm : ∀ n, MemLp (β n) 2 ν) (hmd : ∀ n, MemLp (βd n) 2 ν),
           let an : ℕ → Lp Q 2 ν := fun n => (hm n).toLp (β n)
           let adn : ℕ → Lp Q 2 ν := fun n => (hmd n).toLp (βd n)
           (∀ t, α 0 t = 0) ∧
           (∀ n, ContDiff ℝ 1 (β n) ∧
             (∀ t, HasDerivAt (β n) (βd n t) t ∧ deriv (β n) t = βd n t) ∧
             β n 0 = 0 ∧ β n T = 0 ∧ βd n 0 = 0 ∧ βd n T = 0 ∧
             HasCompactSupport (β n) ∧ tsupport (β n) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
           (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
             (∀ t, HasDerivAt (fun s => w n s x) (wd n t x) t) ∧
             HasCompactSupport (fun t => w n t x) ∧
             tsupport (fun t => w n t x) ⊆ Ioo (0 : ℝ) (T : ℝ) ∧
             tsupport (fun t => wd n t x) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
           (∀ n t,
             ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n t) ∧ HasCompactSupport (w n t) ∧
             tsupport (w n t) ⊆ scalarRelativeTimeCompactSupport v n ∧
             ContMDiff I 𝓘(ℝ, ℝ) ∞ (wd n t) ∧ HasCompactSupport (wd n t) ∧
             tsupport (wd n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
           (∀ n t,
             j (β n t) = (hmem n (α n t)).toLp (w n t) ∧
             j (βd n t) = (hmem n (deriv (α n) t)).toLp (wd n t)) ∧
           (∀ n t,
             scalarRelativeCompactLift g D (w n t) (hJ n (α n t)).1
               (hJ n (α n t)).2.1 (hJ n (α n t)).2.2 = β n t ∧
             scalarRelativeCompactLift g D (wd n t) (hJ n (deriv (α n) t)).1
               (hJ n (deriv (α n) t)).2.1 (hJ n (deriv (α n) t)).2.2 = βd n t) ∧
           Tendsto an atTop (𝓝 u) ∧ Tendsto adn atTop (𝓝 du) ∧
           Tendsto (fun n => ‖an n - u‖ + ‖adn n - du‖) atTop (𝓝 0) ∧
           TendstoUniformlyOn β U atTop (Icc (0 : ℝ) (T : ℝ)) ∧
           Tendsto (fun n => j.compLp (an n)) atTop (𝓝 (j.compLp u)) ∧
           Tendsto (fun n => j.compLp (adn n)) atTop (𝓝 (j.compLp du)) ∧
           Tendsto (fun n => ∫ t, ∫ x,
             g.inner x (gradFun g (w n t) x) (gradFun g (w n t) x) ∂μ ∂ν)
             atTop (𝓝 (∫ t, scalarMinimalEnergy g (u t) (u t) ∂ν)) ∧
           (T = 0 → u = 0 ∧ du = 0 ∧ ∀ n t, α n t = 0) ∧
           ∀ f : K,
             let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
             let qf : ∀ n, ℝ → P n := fun n t =>
               scalarRelativeCountableProjection g D v hv n (uf t)
             let wf : ℕ → ℝ → M → ℝ := fun n t => J n (qf n t)
             let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * w n t x ∂μ
             let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * wd n t x ∂μ
             let energyn : ℕ → ℝ → ℝ := fun n t => ∫ x,
               g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x) ∂μ
             (∀ n t, Integrable (fun x => wf n t x * w n t x) μ ∧
               Integrable (fun x => wf n t x * wd n t x) μ ∧
               Integrable (fun x =>
                 g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x)) μ) ∧
             (∀ n t, massn n t = ⟪F (qf n t : Q), F (β n t)⟫_ℝ ∧
               testn n t = ⟪F (qf n t : Q), F (βd n t)⟫_ℝ ∧
               energyn n t = scalarMinimalEnergy g (qf n t : Q) (β n t)) ∧
             (∀ n, Integrable (massn n) ν ∧ Integrable (testn n) ν ∧
               Integrable (energyn n) ν) ∧
             Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) ν ∧
             Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
             Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
             Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
               (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ ∂ν)) ∧
             Tendsto (fun n => ∫ t, testn n t ∂ν) atTop
               (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν)) ∧
             Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
               (𝓝 (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν)) ∧
             (∀ n,
               Integrable (fun t =>
                 ⟪Z (Real.toNNReal t) f, F (βd n t)⟫_ℝ) ν ∧
               Integrable (fun t => scalarMinimalEnergy g (uf t) (β n t)) ν ∧
               (∫ t, ⟪Z (Real.toNNReal t) f, F (βd n t)⟫_ℝ ∂ν) =
                 ∫ t, scalarMinimalEnergy g (uf t) (β n t) ∂ν) ∧
             ((∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
               ∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) ∧
             Tendsto (fun n => ∫ t, testn n t - energyn n t ∂ν)
               atTop (𝓝 0)) ∧
    traceBlock g D v hv J hJ hmem


private lemma trace_primitive_properties (g : SmoothRiemannianMetric I M) (D : Set M)
    (T : NNReal) (a b : scalarRelativeFormDomain g D)
    (u du : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hp : ScalarRelativeTimeTracePair g D T a b u du) :
    let U : ℝ → scalarRelativeFormDomain g D := fun t => a + ∫ s in (0 : ℝ)..t, du s
    ContinuousOn U (Icc 0 (T : ℝ)) ∧ U 0 = a ∧ U T = b ∧
      (T = 0 → a = b ∧ u = 0 ∧ du = 0) := by
  intro U
  refine ⟨?_, ?_, hp.2.symm, ?_⟩
  · exact primitive_continuous_on T a du
  · simp only [U, intervalIntegral.integral_same, add_zero]
  · intro hT
    have hab : a = b := by
      simpa only [hT, NNReal.coe_zero, intervalIntegral.integral_same, add_zero] using hp.2.symm
    have hbot : ae (volume.restrict (Icc (0 : ℝ) (T : ℝ))) = ⊥ := by simp [hT]
    have hz (x : Lp (scalarRelativeFormDomain g D) 2
        (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) : x = 0 := by
      apply Lp.ext
      rw [hbot]
      exact Filter.eventually_bot
    exact ⟨hab, hz u, hz du⟩

private def zeroTestData (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D) : Prop :=
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  ∀ (T : NNReal) (u du : Lp Q 2 (volume.restrict (Icc 0 (T : ℝ)))),
    ScalarRelativeTimePrimitiveZeroPair g D T u du →
    ∃ ρ : ∀ n, ℝ → P n,
      (∀ n, ContDiff ℝ 1 (ρ n) ∧ HasCompactSupport (ρ n) ∧ tsupport (ρ n) ⊆ Ioo 0 (T : ℝ)) ∧
      ∃ (hm : ∀ n, MemLp (fun t => (ρ n t : Q)) 2 (volume.restrict (Icc 0 (T : ℝ))))
        (hmd : ∀ n, MemLp (fun t => ((deriv (ρ n) t : P n) : Q)) 2
          (volume.restrict (Icc 0 (T : ℝ)))),
        Tendsto (fun n => (hm n).toLp (fun t => (ρ n t : Q))) atTop (𝓝 u) ∧
        Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (ρ n) t : P n) : Q))) atTop (𝓝 du) ∧
        TendstoUniformlyOn (fun n t => (ρ n t : Q))
          (fun t => ∫ s in (0 : ℝ)..t, du s) atTop (Icc 0 (T : ℝ)) ∧
        ∀ f : scalarRelativeL2Domain g D,
          (∫ t, ⟪scalarRelativeL2Evolution g D (Real.toNNReal t) f,
            scalarRelativeToL2 g D (du t)⟫_ℝ ∂volume.restrict (Icc 0 (T : ℝ))) =
          ∫ t, scalarMinimalEnergy g (scalarRelativeTimeEvolution g D T f t) (u t)
            ∂volume.restrict (Icc 0 (T : ℝ))

private lemma produce_trace_residual
    (g : SmoothRiemannianMetric I M) (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (htime : zeroTestData g D v hv) (T : NNReal)
    (a b : scalarRelativeFormDomain g D)
    (u du : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hpair : ScalarRelativeTimeTracePair g D T a b u du) :
    ∃ d : scalarRelativeFormDomain g D,
      (T : ℝ) • d = b - a ∧
      let hbridge := flatAffine_memLp T a d
      let x := u - hbridge.1.toLp (flatAffine T a d)
      let dx := du - hbridge.2.toLp (deriv (flatAffine T a d))
      (∀ t ∈ Icc 0 (T : ℝ),
        (∫ s in (0 : ℝ)..t, dx s) = (∫ s in (0 : ℝ)..t, du s) - t • d) ∧
      ∃ ρ : ∀ n, ℝ → scalarRelativeCountableSpan g D v hv n,
        (∀ n, ContDiff ℝ 1 (ρ n) ∧ HasCompactSupport (ρ n) ∧ tsupport (ρ n) ⊆ Ioo 0 (T : ℝ)) ∧
        ∃ (hm : ∀ n, MemLp (fun t => (ρ n t : scalarRelativeFormDomain g D)) 2
            (volume.restrict (Icc 0 (T : ℝ))))
          (hmd : ∀ n, MemLp (fun t => ((deriv (ρ n) t : scalarRelativeCountableSpan g D v hv n) :
            scalarRelativeFormDomain g D)) 2 (volume.restrict (Icc 0 (T : ℝ)))),
          Tendsto (fun n => (hm n).toLp (fun t => (ρ n t : scalarRelativeFormDomain g D)))
            atTop (𝓝 x) ∧
          Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (ρ n) t :
            scalarRelativeCountableSpan g D v hv n) : scalarRelativeFormDomain g D))) atTop (𝓝 dx) ∧
          TendstoUniformlyOn (fun n t => (ρ n t : scalarRelativeFormDomain g D))
            (fun t => ∫ s in (0 : ℝ)..t, dx s) atTop (Icc 0 (T : ℝ)) ∧
          ∀ f : scalarRelativeL2Domain g D,
            (∫ t, ⟪scalarRelativeL2Evolution g D (Real.toNNReal t) f,
              scalarRelativeToL2 g D (dx t)⟫_ℝ ∂volume.restrict (Icc 0 (T : ℝ))) =
            ∫ t, scalarMinimalEnergy g (scalarRelativeTimeEvolution g D T f t) (x t)
              ∂volume.restrict (Icc 0 (T : ℝ)) := by
  let Q := scalarRelativeFormDomain g D
  have hU := trace_primitive_properties g D T a b u du hpair
  let d : Q := (T : ℝ)⁻¹ • (b - a)
  have hTd : (T : ℝ) • d = b - a := by
    by_cases hT : T = 0
    · have hab := (hU.2.2.2 hT).1
      simp only [hT, NNReal.coe_zero, d, inv_zero, zero_smul, hab, sub_self]
    · dsimp only [d]
      rw [smul_smul, mul_inv_cancel₀ (show (T : ℝ) ≠ 0 from by exact_mod_cast hT), one_smul]
  let hbridge := flatAffine_memLp T a d
  let x := u - hbridge.1.toLp (flatAffine T a d)
  let dx := du - hbridge.2.toLp (deriv (flatAffine T a d))
  have hsubtract := subtract_affine_pair T a b d hTd u du hpair.1 hpair.2
  have hzeroPair : ScalarRelativeTimePrimitiveZeroPair g D T x dx :=
    ⟨hsubtract.1, hsubtract.2.1⟩
  obtain ⟨ρ, hρ, hmρ, hmdρ, hρlim, hρdlim, hρuniform, hρweak⟩ :=
    htime T x dx hzeroPair
  exact ⟨d, hTd, hsubtract.2.2, ρ, hρ, hmρ, hmdρ, hρlim, hρdlim, hρuniform, hρweak⟩

private lemma trace_block_proof
    (g : SmoothRiemannianMetric I M) (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0) =
        ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (hJs : ∀ n b, tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hdense : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D))))
    (hflowlimit : ∀ (T : NNReal) (f : scalarRelativeL2Domain g D),
      Tendsto (fun n => ((scalarRelativeCountableSpan g D v hv n).subtypeL.comp
        (scalarRelativeCountableProjection g D v hv n)).compLp
          (scalarRelativeTimeEvolution g D T f))
        atTop (𝓝 (scalarRelativeTimeEvolution g D T f)))
    (htime : zeroTestData g D v hv) : traceBlock g D v hv J hJ hmem := by
  intro T ν a b u du hpair U
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let P := scalarRelativeCountableSpan g D v hv
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  have hU := trace_primitive_properties g D T a b u du hpair
  obtain ⟨d, hTd, hint, ρ, hρ, hmρ, hmdρ, hρlim, hρdlim, hρuniform, hρweak⟩ :=
    produce_trace_residual g D v hv htime T a b u du hpair
  let hbridge := flatAffine_memLp T a d
  let x := u - hbridge.1.toLp (flatAffine T a d)
  let dx := du - hbridge.2.toLp (deriv (flatAffine T a d))
  let proj := scalarRelativeCountableProjection g D v hv
  have hpoint (A : Q) : Tendsto (fun n => (proj n A : Q)) atTop (𝓝 A) :=
    family_projection_tendsto g D v hv hmono hdense A
  obtain ⟨α, hα, hends, hm, hmd, halim, hadlim, huniform⟩ :=
    relative_add_affine_curves g D v hv T a d (hpoint a) (hpoint d) x dx ρ hρ hmρ hmdρ
      hρlim hρdlim hρuniform
  have ha : Tendsto (fun n => (hm n).toLp (fun t => (α n t : Q))) atTop (𝓝 u) := by
    simpa only [x, sub_add_cancel] using halim
  have had : Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (α n) t : P n) : Q)))
      atTop (𝓝 du) := by
    simpa only [dx, sub_add_cancel] using hadlim
  have hend n : α n 0 = proj n a ∧ α n T = proj n b := by
    refine ⟨(hends n).1, (hends n).2.trans ?_⟩
    rw [← map_smul, ← map_add, hTd]
    congr 1
    abel
  let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
  let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
  let an n := (hm n).toLp (β n)
  let adn n := (hmd n).toLp (βd n)
  have hβ n := mapped_regularity (α n) (hα n).1 (hα n).2.1 (hα n).2.2 (P n).subtypeL
  have hlim0 : Tendsto (fun n => β n 0) atTop (𝓝 a) := by
    simpa only [β, fun n => (hend n).1] using hpoint a
  have hlimT : Tendsto (fun n => β n T) atTop (𝓝 b) := by
    simpa only [β, fun n => (hend n).2] using hpoint b
  have huni : TendstoUniformlyOn β U atTop (Icc 0 (T : ℝ)) := by
    rw [Metric.tendstoUniformlyOn_iff] at huniform ⊢
    intro ε hε
    filter_upwards [huniform ε hε] with n hn t ht
    have heq : (∫ s in (0 : ℝ)..t, dx s) + flatAffine T a d t = U t := by
      rw [hint t ht, flatAffine_on_slab T a d ht]
      dsimp only [U]
      abel
    simpa only [heq] using hn t ht
  have hp := family_physical_pair g D v hv J hJ hmem hcom hclass
  have hphysical n c e := And.intro (hp n c e).2.2.1 (hp n c e).2.2.2
  refine ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2, α, hα, hend, hm, hmd,
    ?_, ?_, ?_, ?_, ?_, ?_, ha, had, huni, hlim0, hlimT, ?_, ?_, ?_⟩
  · intro t
    have hPzero : P 0 = ⊥ := by simp [P, scalarRelativeCountableSpan]
    apply Subtype.ext
    have hz : (α 0 t : Q) ∈ (⊥ : Submodule ℝ Q) := by
      rw [← hPzero]
      exact (α 0 t).property
    simpa only [Submodule.mem_bot, Submodule.coe_zero] using hz
  · intro n
    refine ⟨(hβ n).1, ?_, (hβ n).2.2.2.1, (hβ n).2.2.2.2.1⟩
    intro t
    exact ⟨(hβ n).2.1 t, congrFun (hβ n).2.2.1 t⟩
  · intro n z
    have hr := mapped_regularity (α n) (hα n).1 (hα n).2.1 (hα n).2.2
      (scalarRelativeTimeEval g D v hv n (J n) z)
    exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  · intro n t
    exact ⟨(hJ n (α n t)).1, (hJ n (α n t)).2.1, hJs n (α n t),
      (hJ n (deriv (α n) t)).1, (hJ n (deriv (α n) t)).2.1, hJs n (deriv (α n) t)⟩
  · intro n t
    exact ⟨hclass n (α n t), hclass n (deriv (α n) t)⟩
  · intro n t
    constructor <;> apply Subtype.ext
    · exact hcom n (α n t)
    · exact hcom n (deriv (α n) t)
  · exact ((j.compLpL 2 ν).continuous.tendsto u).comp ha
  · exact ((j.compLpL 2 ν).continuous.tendsto du).comp had
  · intro f
    let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
    let S n := (P n).subtypeL.comp (proj n)
    let un n := (S n).compLp uf
    let qf : ∀ n, ℝ → P n := fun n t => proj n (uf t)
    have hulim := hflowlimit T f
    have hrep n : ∀ᵐ t ∂ν, un n t = (qf n t : Q) := (S n).coeFn_compLp uf
    have hmixed := time_pair_limits g D v hv J hphysical ν qf α un an hrep
      (fun n => (hm n).coeFn_toLp) uf u hulim ha
    have hmixedD := time_pair_limits g D v hv J hphysical ν qf (fun n => deriv (α n))
      un adn hrep (fun n => (hmd n).coeFn_toLp) uf du hulim had
    have hmassae : (fun t => ⟪F (uf t), F (u t)⟫_ℝ) =ᵐ[ν]
        (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) := by
      filter_upwards [scalarRelativeTimeEvolution_realizes g D T f] with t ht
      rw [ht]
    have htestae : (fun t => ⟪F (uf t), F (du t)⟫_ℝ) =ᵐ[ν]
        (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) := by
      filter_upwards [scalarRelativeTimeEvolution_realizes g D T f] with t ht
      rw [ht]
    have hlimM : Tendsto (fun n => ∫ t, ∫ z, J n (qf n t) z * J n (α n t) z
        ∂riemannianVolumeMeasure I M g ∂ν) atTop
        (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ ∂ν)) := by
      rw [← integral_congr_ae hmassae]
      exact hmixed.2.2.2.1
    have hlimTest : Tendsto (fun n => ∫ t, ∫ z, J n (qf n t) z * J n (deriv (α n) t) z
        ∂riemannianVolumeMeasure I M g ∂ν) atTop
        (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν)) := by
      rw [← integral_congr_ae htestae]
      exact hmixedD.2.2.2.1
    have hfinite n := rough_boundary_balance g D T f (β n) (βd n) (hβ n).1
      ((hβ n).2.1) (hm n) (hmd n)
    have hzeroWeak := hρweak f
    have hweak := (affine_reduction g D T a b d hTd u du f).2.2
    change (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) =
      (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) +
        (⟪Z T f, F b⟫_ℝ - ⟪f, F a⟫_ℝ) +
        ((∫ t, ⟪Z (Real.toNNReal t) f, F (dx t)⟫_ℝ ∂ν) -
          (∫ t, scalarMinimalEnergy g (uf t) (x t) ∂ν)) at hweak
    rw [hzeroWeak, sub_self, add_zero] at hweak
    have hboundary : Tendsto (fun n => ⟪Z T f, F (β n T)⟫_ℝ - ⟪f, F (β n 0)⟫_ℝ)
        atTop (𝓝 (⟪Z T f, F b⟫_ℝ - ⟪f, F a⟫_ℝ)) :=
      (tendsto_const_nhds.inner ((F.continuous.tendsto b).comp hlimT)).sub
        (tendsto_const_nhds.inner ((F.continuous.tendsto a).comp hlim0))
    have hdifference := hlimTest.sub hmixed.2.2.2.2
    have heq : (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν) -
        (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν) =
        ⟪Z T f, F b⟫_ℝ - ⟪f, F a⟫_ℝ := by rw [hweak]; ring
    rw [heq] at hdifference
    have hdiff := hdifference.congr' (Eventually.of_forall fun n =>
      (integral_sub (hmixedD.1 n).1 (hmixed.1 n).2).symm)
    refine ⟨?_, ?_, ?_, hmixed.2.1.congr hmassae, hmixedD.2.1.congr htestae,
      hmixed.2.2.1, hlimM, hlimTest, hmixed.2.2.2.2, ?_, ?_, hboundary, hdiff, ?_⟩
    · intro n t
      exact ⟨(hp n (qf n t) (α n t)).1, (hp n (qf n t) (deriv (α n) t)).1,
        (hp n (qf n t) (α n t)).2.1⟩
    · intro n t
      exact ⟨(hp n (qf n t) (α n t)).2.2.1, (hp n (qf n t) (deriv (α n) t)).2.2.1,
        (hp n (qf n t) (α n t)).2.2.2⟩
    · intro n
      exact ⟨(hmixed.1 n).1, (hmixedD.1 n).1, (hmixed.1 n).2⟩
    · intro n
      simpa only [add_sub_assoc] using hfinite n
    · simpa only [add_sub_assoc] using hweak
    · simpa only [sub_self] using hdiff.sub hboundary

/-- One existing spatial family retains the complete primitive-zero suite and
provides native supported tests with genuine projected endpoint values. -/
theorem exists_dense_scalarRelativeTraceWeakTests
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeTraceWeakTestsJointFullProp g D := by
  obtain ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, hflow, htime⟩ := exists_dense_scalarRelativePrimitiveZeroWeakTests g D
  have hz : zeroTestData g D v hv := by
    intro T u du hp
    obtain ⟨_, _, _, ρ, hρ, hm, hmd, _, _, _, _, _, _, ha, had, _, hu, _, _, _, _, hmix⟩ :=
      htime T u du hp
    refine ⟨ρ, hρ, hm, hmd, ha, had, hu, ?_⟩
    intro f
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := hmix f
    exact hw
  have hf (T : NNReal) (f : scalarRelativeL2Domain g D) := by
    obtain ⟨_, _, _, _, _, _, _, _, hl, _⟩ := hflow T f
    exact hl
  refine ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, hflow, htime, ?_⟩
  exact trace_block_proof g D v hv J hJ hmem hcom hclass hJs hmono hunion hf hz

/-- The named relative scalar evolution satisfies the native trace identity with
the actual primitive terminal-minus-initial boundary term. -/
theorem scalarRelativeTraceWeakIdentity
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeTraceWeakIdentityFullProp g D := by
  intro T ν a b u du hpair U
  obtain ⟨v, hv, _, _, _, _, J, hJ, hmem, _, _, _, _, _, _, _, _, _, _, htrace⟩ :=
    exists_dense_scalarRelativeTraceWeakTests g D
  obtain ⟨hc, h0, hT, hz, α, _, _, hm, hmd, _, _, _, _, _, _, _, _, _, _, _, _, _, hf⟩ :=
    htrace T a b u du hpair
  refine ⟨hc, h0, hT, hz, ?_⟩
  intro f
  obtain ⟨_, _, _, _, hiT, hiE, _, _, _, _, hweak, _⟩ := hf f
  exact ⟨hiT, hiE, by simpa only [add_sub_assoc] using hweak⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
