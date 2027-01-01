/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PhysicalMinimalHodgeForm
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # The fixed-metric physical minimal Hodge operator and heat -/

noncomputable section


open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

section RealCalculusConstruction

open Polynomial Set Filter
open scoped ENNReal InnerProductSpace NNReal Polynomial Topology

namespace RealPositiveContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem polynomial_selfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (p : ℝ[X]) : IsSelfAdjoint (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have ha : star a = a := rfl
    exact (show IsSelfAdjoint a from ha).smul (hT.pow n)

private theorem add_square_isUnit (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (a b : ℝ) (hb : b ≠ 0) :
    IsUnit ((T - algebraMap ℝ (H →L[ℝ] H) a) ^ 2 +
      algebraMap ℝ (H →L[ℝ] H) (b ^ 2)) := by
  let L := T - algebraMap ℝ (H →L[ℝ] H) a
  have ha : IsSelfAdjoint (algebraMap ℝ (H →L[ℝ] H) a) :=
    IsSelfAdjoint.algebraMap (H →L[ℝ] H) (IsSelfAdjoint.all a)
  have hL : IsSelfAdjoint L := hT.sub ha
  have hpos : (L ^ 2).IsPositive := by
    have h := ContinuousLinearMap.isPositive_adjoint_comp_self L
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hL] at h
    simpa only [pow_two, ContinuousLinearMap.mul_def] using h
  let c : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩
  have hc : 0 < c := by exact_mod_cast sq_pos_of_ne_zero hb
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ hc
  intro x
  have h := hpos.inner_nonneg_left x
  have hp : ⟪(L ^ 2 + algebraMap ℝ (H →L[ℝ] H) (b ^ 2)) x, x⟫_ℝ =
      ⟪(L ^ 2) x, x⟫_ℝ + b ^ 2 * ‖x‖ ^ 2 := by
    simp only [add_apply, inner_add_left, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
  change ‖x‖ ^ 2 * b ^ 2 ≤ ‖⟪(L ^ 2 + algebraMap ℝ (H →L[ℝ] H) (b ^ 2)) x, x⟫_ℝ‖
  rw [hp, Real.norm_eq_abs, mul_comm (‖x‖ ^ 2)]
  exact (le_add_of_nonneg_left h).trans (le_abs_self _)

private theorem irreducible_eval_isUnit (T : H →L[ℝ] H) (hT : IsSelfAdjoint T)
    (p : ℝ[X]) (hp : Irreducible p)
    (h : ∀ r ∈ spectrum ℝ T, p.eval r ≠ 0) : IsUnit (aeval T p) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z p = 0 :=
    IsAlgClosed.exists_aeval_eq_zero _ p (degree_pos_of_irreducible hp).ne'
  by_cases hi : z.im = 0
  · have hr : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
    have hroot : IsRoot p z.re := by
      change p.eval z.re = 0
      apply Complex.ofReal_injective
      have he := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℝ ℝ ℂ) z.re p
      rw [Polynomial.coe_aeval_eq_eval] at he
      change aeval (z.re : ℂ) p = (↑(p.eval z.re) : ℂ) at he
      rw [hr, hz] at he
      exact he.symm
    have hf : (X - C z.re) ∣ p := dvd_iff_isRoot.mpr hroot
    obtain ⟨q, hq⟩ := hf
    have hq_unit : IsUnit q := by
      rcases hp.isUnit_or_isUnit hq with hlinear | hq_unit
      · exact (not_isUnit_X_sub_C _ hlinear).elim
      · exact hq_unit
    rw [hq, map_mul, map_sub, aeval_X, aeval_C]
    apply IsUnit.mul _ (hq_unit.map (aeval T) )
    rw [IsUnit.sub_iff, ← spectrum.notMem_iff]
    exact fun hmem => h z.re hmem hroot
  · let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    obtain ⟨r, hr⟩ : q ∣ p := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi
    have hq : q = (X - C z.re) ^ 2 + C (z.im ^ 2) := by
      dsimp [q]
      rw [show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by linarith [Complex.sq_norm_sub_sq_re z]]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    have hru : IsUnit r := by
      rcases hp.isUnit_or_isUnit hr with hqu | hru
      · have hdeg := natDegree_eq_zero_of_isUnit hqu
        rw [hq] at hdeg
        have hp2 : ((X - C z.re : ℝ[X]) ^ 2).natDegree = 2 := by simp
        have hdeg' := natDegree_add_eq_left_of_natDegree_lt
          (show (C (z.im ^ 2)).natDegree < ((X - C z.re : ℝ[X]) ^ 2).natDegree by
            rw [hp2, natDegree_C]
            decide)
        rw [hdeg', hp2] at hdeg
        contradiction
      · exact hru
    rw [hr, map_mul]
    apply IsUnit.mul _ (hru.map (aeval T))
    rw [hq, map_add, map_pow, map_sub, aeval_X, aeval_C, aeval_C]
    exact add_square_isUnit T hT z.re z.im hi

private theorem eval_isUnit_of_nonzero_on_spectrum
    (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) (p : ℝ[X]) (hp : p ≠ 0)
    (h : ∀ r ∈ spectrum ℝ T, p.eval r ≠ 0) : IsUnit (aeval T p) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu => exact hu.map (aeval T)
  | mul p i hp' hi ih =>
    rw [map_mul]
    apply IsUnit.mul
    · apply irreducible_eval_isUnit T hT i hi
      intro r hr hz
      exact h r hr (by simp [hz])
    · apply ih hp'
      intro r hr hz
      exact h r hr (by simp [hz])

private theorem polynomial_eval_norm_le [Nontrivial H] (T : H →L[ℝ] H)
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) (p : ℝ[X]) :
    ‖aeval T p‖ ≤ ‖p.toContinuousMapOn (Icc (0 : ℝ) 1)‖ := by
  let J : Set ℝ := Icc 0 1
  let f := p.toContinuousMapOn J
  have hspectrum : spectrum ℝ T ⊆ J := by
    intro r hr
    have h₀ := SpectrumRestricts.nnreal_iff.mp hT.spectrumRestricts r hr
    have h₁ := (spectrum.norm_le_norm_of_mem hr).trans hR
    exact ⟨h₀, (le_abs_self r).trans (by simpa only [Real.norm_eq_abs] using h₁)⟩
  have hradius : spectralRadius ℝ (aeval T p) ≤ (‖f‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun k hk => ?_
    apply ENNReal.coe_le_coe.mpr
    change ‖k‖ ≤ ‖f‖
    by_contra! h
    let q : ℝ[X] := C k - p
    have hq : ∀ r ∈ spectrum ℝ T, q.eval r ≠ 0 := by
      intro r hr hz
      have he : p.eval r = k := (sub_eq_zero.mp (by simpa only [q, eval_sub, eval_C] using hz)).symm
      have hh := f.norm_coe_le_norm ⟨r, hspectrum hr⟩
      change ‖p.eval r‖ ≤ ‖f‖ at hh
      exact h.not_ge (he ▸ hh)
    have hq0 : q ≠ 0 := by
      intro hz
      have hz' : k - p.eval 0 = 0 := by
        simpa only [q, eval_sub, eval_C, eval_zero] using congrArg (Polynomial.eval (0 : ℝ)) hz
      have he : p.eval 0 = k := (sub_eq_zero.mp hz').symm
      have hh := f.norm_coe_le_norm ⟨0, le_rfl, zero_le_one⟩
      change ‖p.eval 0‖ ≤ ‖f‖ at hh
      exact h.not_ge (he ▸ hh)
    have hu := eval_isUnit_of_nonzero_on_spectrum T hT.isSelfAdjoint q hq0 hq
    have hnot : k ∉ spectrum ℝ (aeval T p) := by
      rw [spectrum.notMem_iff]
      simpa only [q, map_sub, aeval_C] using hu
    exact hnot hk
  rw [ContinuousLinearMap.spectralRadius_eq_nnnorm _
    (polynomial_selfAdjoint hT.isSelfAdjoint p)] at hradius
  exact ENNReal.coe_le_coe.mp hradius

private abbrev Interval := Icc (0 : ℝ) 1

private def polynomialRestriction : ℝ[X] →ₐ[ℝ] polynomialFunctions Interval :=
  (Polynomial.toContinuousMapOnAlgHom Interval).codRestrict _ fun p => ⟨p, trivial, rfl⟩

private theorem polynomialRestriction_surjective : Function.Surjective polynomialRestriction := by
  rintro ⟨f,⟨p, _, rfl⟩⟩
  exact ⟨p, rfl⟩

private theorem polynomialRestriction_injective : Function.Injective polynomialRestriction := by
  intro p q h
  have hpq : ∀ r ∈ Interval, p.eval r = q.eval r := by
    intro r hr
    exact congrArg (fun f : polynomialFunctions Interval => (f : C(Interval, ℝ)) ⟨r, hr⟩) h
  apply Polynomial.eq_of_infinite_eval_eq
  have hinfinite := (Set.Ioo_infinite (show (0 : ℝ) < 1 from zero_lt_one)).mono Ioo_subset_Icc_self
  exact hinfinite.mono (fun r hr => hpq r hr)

private def polynomialRepresentation (T : H →L[ℝ] H) :
    polynomialFunctions Interval →ₐ[ℝ] (H →L[ℝ] H) :=
  (aeval T).comp (AlgEquiv.ofBijective polynomialRestriction
    ⟨polynomialRestriction_injective, polynomialRestriction_surjective⟩).symm.toAlgHom

omit [CompleteSpace H] in
private theorem polynomialRepresentation_apply (T : H →L[ℝ] H) (p : ℝ[X]) :
    polynomialRepresentation T (polynomialRestriction p) = aeval T p := by
  unfold polynomialRepresentation
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact congrArg (aeval T) (AlgEquiv.symm_apply_apply (AlgEquiv.ofBijective polynomialRestriction
    ⟨polynomialRestriction_injective, polynomialRestriction_surjective⟩) p)

private theorem polynomialRepresentation_bound [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) (f : polynomialFunctions Interval) :
    ‖polynomialRepresentation T f‖ ≤ ‖f‖ := by
  obtain ⟨p, rfl⟩ := polynomialRestriction_surjective f
  rw [polynomialRepresentation_apply]
  exact polynomial_eval_norm_le T hT hR p

private theorem polynomialRange_dense :
    DenseRange (fun f : polynomialFunctions Interval => (f : C(Interval, ℝ))) := by
  change Dense (Set.range (@Subtype.val C(Interval, ℝ) _))
  rw [Subtype.range_coe]
  intro f
  exact continuousMap_mem_polynomialFunctions_closure 0 1 f

private theorem representation_lipschitz [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) :
    LipschitzWith 1 (polynomialRepresentation T) := by
  refine LipschitzWith.of_dist_le_mul fun f k => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact polynomialRepresentation_bound hT hR (f-k)

private def continuousRepresentation [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) : C(Interval, ℝ) →ₐ[ℝ] (H →L[ℝ] H) := by
  let P := polynomialFunctions Interval
  let i : P →+* C(Interval, ℝ) := P.val.toRingHom
  let f := polynomialRepresentation T
  have u : IsUniformInducing i := isUniformInducing_val _
  let F := IsDenseInducing.extendRingHom (i := i) (f := f.toRingHom)
    u polynomialRange_dense (representation_lipschitz hT hR).uniformContinuous
  refine { F with commutes' := fun c => ?_ }
  change F (i (algebraMap ℝ P c)) = algebraMap ℝ (H →L[ℝ] H) c
  change (u.isDenseInducing polynomialRange_dense).extend f (i (algebraMap ℝ P c)) = _
  rw [IsDenseInducing.extend_eq (u.isDenseInducing polynomialRange_dense)
    (representation_lipschitz hT hR).continuous]
  exact f.commutes c

private theorem continuousRepresentation_extends [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) (f : polynomialFunctions Interval) :
    continuousRepresentation hT hR (f : C(Interval, ℝ)) = polynomialRepresentation T f := by
  let u := isUniformInducing_val (polynomialFunctions Interval : Set C(Interval, ℝ))
  change (u.isDenseInducing polynomialRange_dense).extend
    (polynomialRepresentation T) (f : C(Interval, ℝ)) = _
  exact IsDenseInducing.extend_eq _ (representation_lipschitz hT hR).continuous f

private theorem continuousRepresentation_continuous [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) : Continuous (continuousRepresentation hT hR) :=
  (uniformContinuous_uniformly_extend (isUniformInducing_val _)
    polynomialRange_dense (representation_lipschitz hT hR).uniformContinuous).continuous

private theorem continuousRepresentation_bound [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) (f : C(Interval, ℝ)) :
    ‖continuousRepresentation hT hR f‖ ≤ ‖f‖ := by
  refine polynomialRange_dense.induction_on f
    (isClosed_le (continuousRepresentation_continuous hT hR).norm continuous_norm) ?_
  intro p
  rw [continuousRepresentation_extends hT hR p]
  exact polynomialRepresentation_bound hT hR p

private theorem continuousRepresentation_selfAdjoint [Nontrivial H] {T : H →L[ℝ] H}
    (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) (f : C(Interval, ℝ)) :
    IsSelfAdjoint (continuousRepresentation hT hR f) := by
  have hc := continuousRepresentation_continuous hT hR
  change star (continuousRepresentation hT hR f) = continuousRepresentation hT hR f
  refine polynomialRange_dense.induction_on f (isClosed_eq hc.star hc) ?_
  intro p
  rw [continuousRepresentation_extends hT hR p]
  obtain ⟨q, rfl⟩ := polynomialRestriction_surjective p
  rw [polynomialRepresentation_apply]
  exact polynomial_selfAdjoint hT.isSelfAdjoint q

/-- A positive contraction on a real Hilbert space has a unital real continuous calculus on [0,
1]. -/
theorem exists_continuousCalculus (T : H →L[ℝ] H) (hT : T.IsPositive) (hR : ‖T‖ ≤ 1) :
    ∃ Φ : C(Interval, ℝ) →ₐ[ℝ] (H →L[ℝ] H),
      Φ ⟨Subtype.val, continuous_subtype_val⟩ = T ∧
      (∀ f, ‖Φ f‖ ≤ ‖f‖) ∧ (∀ f, IsSelfAdjoint (Φ f)) ∧
      ∀ f, (∀ x, 0 ≤ f x) → (Φ f).IsPositive := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · let : Subsingleton H := hH
    let Φ : C(Interval, ℝ) →ₐ[ℝ] (H →L[ℝ] H) :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    refine ⟨Φ, Subsingleton.elim _ _, fun f => ?_, fun f => Subsingleton.elim _ _, fun f _ => ?_⟩
    · change ‖(0 : H →L[ℝ] H)‖ ≤ ‖f‖
      simp
    · exact ContinuousLinearMap.isPositive_zero
  · let : Nontrivial H := hH
    let Φ := continuousRepresentation hT hR
    refine ⟨Φ, ?_, continuousRepresentation_bound hT hR,
      continuousRepresentation_selfAdjoint hT hR, ?_⟩
    · have h := continuousRepresentation_extends hT hR (polynomialRestriction Polynomial.X)
      have hX : ((polynomialRestriction Polynomial.X : polynomialFunctions Interval) :
          C(Interval, ℝ)) = ⟨Subtype.val, continuous_subtype_val⟩ := by
        ext x
        exact Polynomial.eval_X
      rw [hX, polynomialRepresentation_apply, aeval_X] at h
      exact h
    · intro f hf
      let w : C(Interval, ℝ) := ⟨fun x => Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
      have hw : w * w = f := by
        ext x
        exact Real.mul_self_sqrt (hf x)
      have hs := continuousRepresentation_selfAdjoint hT hR w
      have hpos := ContinuousLinearMap.isPositive_adjoint_comp_self (Φ w)
      rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hs] at hpos
      rw [← hw, map_mul]
      exact hpos

end RealPositiveContraction

end RealCalculusConstruction

namespace PhysicalHodgeHeatScalars

/-- The positive contraction has spectrum in the compact unit interval. -/
abbrev Interval := Set.Icc (0 : ℝ) 1

private theorem interval_inv_sub_nonneg (x : Interval) (hx : (x : ℝ) ≠ 0) :
    0 ≤ (x : ℝ)⁻¹ - 1 := by
  have hxpos := lt_of_le_of_ne x.property.1 (Ne.symm hx)
  apply sub_nonneg.mpr
  rw [← one_div, le_div_iff₀ hxpos, one_mul]
  exact x.property.2

/-- The shifted resolvent scalar multiplier is continuous on the closed spectrum. -/
def resolventScalar (s : ℝ) (hs : 0 < s) : C(Interval, ℝ) where
  toFun x := (x : ℝ) / (1 + (s - 1) * (x : ℝ))
  continuous_toFun := continuous_subtype_val.div
    (continuous_const.add (continuous_const.mul continuous_subtype_val)) (by
      intro x
      have hx₀ := x.property.1
      have hx₁ := x.property.2
      apply ne_of_gt
      by_cases h : s ≤ 1
      · have hm := mul_le_mul_of_nonpos_left hx₁ (sub_nonpos.mpr h)
        linarith
      · have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hx₀
        linarith)

private def extendedExp (t x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp (-t * (x⁻¹ - 1))

private theorem extendedExp_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (extendedExp t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hzero : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x := continuousAt_const
    apply hzero.congr
    filter_upwards [gt_mem_nhds hx] with y hy
    exact (ite_eq_left hy.le : extendedExp t y = 0).symm
  · have hp : Tendsto (fun y : ℝ => y⁻¹ - 1) (𝓝[>] (0 : ℝ)) atTop :=
      by simpa only [sub_eq_add_neg] using
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have ht' : Tendsto (fun y : ℝ => t * (y⁻¹ - 1)) (𝓝[>] (0 : ℝ)) atTop :=
      hp.const_mul_atTop ht
    have hr := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
    have hpos : Tendsto (extendedExp t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply hr.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_Ioi] at hy
      simp [extendedExp, not_le.mpr hy]
    have hneg : Tendsto (extendedExp t) (𝓝[≤] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ite_eq_left hy : extendedExp t y = 0).symm
    have h0 : extendedExp t 0 = 0 := ite_eq_left le_rfl
    have hunion : 𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) = 𝓝 0 := by
      rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]
    rw [ContinuousAt, h0]
    have hboth : Tendsto (extendedExp t) (𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_sup.mpr ⟨hneg, hpos⟩
    rwa [hunion] at hboth
  · have h : ContinuousAt (fun y : ℝ => Real.exp (-t * (y⁻¹ - 1))) x :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul ((continuousAt_id.inv₀ hx.ne').sub continuousAt_const))
    apply h.congr
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (ite_eq_right (not_le.mpr hy) : extendedExp t y = _).symm

/-- The heat multiplier uses zero at the spectral endpoint zero. -/
def heatScalar (t : ℝ) (ht : 0 < t) : C(Interval, ℝ) :=
  ⟨fun x => extendedExp t x, (extendedExp_continuous t ht).comp continuous_subtype_val⟩

/-- The entire positive-time multiplier agrees with the required pointwise formula. -/
theorem heatScalar_apply (t : ℝ) (ht : 0 < t) (x : Interval) :
    heatScalar t ht x = if (x : ℝ) = 0 then 0 else Real.exp (-t * ((x : ℝ)⁻¹ - 1)) := by
  change extendedExp t x = _
  by_cases h : (x : ℝ) = 0
  · simp [extendedExp, h]
  · have hx := lt_of_le_of_ne x.property.1 (Ne.symm h)
    simp [extendedExp, h, not_le.mpr hx]

/-- The heat multiplier takes values in the unit interval. -/
theorem heatScalar_mem (t : ℝ) (ht : 0 < t) (x : Interval) :
    heatScalar t ht x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [heatScalar_apply]
  split_ifs with hx
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (interval_inv_sub_nonneg x hx))⟩

/-- The positive-time heat multipliers have the exact composition law. -/
theorem heatScalar_add (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    heatScalar (t+s) (add_pos ht hs) = heatScalar t ht * heatScalar s hs := by
  ext x
  simp only [ContinuousMap.mul_apply, heatScalar_apply]
  split_ifs
  · exact (zero_mul (0 : ℝ)).symm
  · rw [← Real.exp_add]
    congr 1
    ring

private def weightedExp (n : ℕ) (t x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (x⁻¹ - 1)^n * Real.exp (-t * (x⁻¹ - 1))

private lemma polyExp_tendsto (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y : ℝ => y^n * Real.exp (-t*y)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop ht)
  have hc := h.const_mul (t ^ n)⁻¹
  convert hc using 1
  · ext y
    simp only [Function.comp_apply, id_eq, mul_pow]
    rw [mul_assoc (t ^ n), ← mul_assoc ((t ^ n)⁻¹) (t ^ n),
      inv_mul_cancel₀ (pow_ne_zero n ht.ne'), one_mul]
    rw [neg_mul]
  · simp

private lemma weightedExp_joint (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => weightedExp n p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) (t, x) := continuousAt_const
    apply hc.congr
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hx)] with p hp
    exact (ite_eq_left hp.le : weightedExp n p.1 p.2 = 0).symm
  · refine (Metric.continuousAt_iff'.mpr ?_).continuousWithinAt
    intro ε hε
    have hhalf : 0 < t/2 := by linarith [show 0 < t from ht]
    obtain ⟨Y, hY⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (polyExp_tendsto n hhalf)) ε hε)
    have ht' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), t/2 < p.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith [show 0 < t from ht]))
    have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), p.2 < (max Y 0 + 1)⁻¹ :=
      (continuous_snd.continuousAt : ContinuousAt Prod.snd (t,(0:ℝ))).eventually
        (gt_mem_nhds (show (0:ℝ) < (max Y 0 + 1)⁻¹ by positivity))
    have h' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), dist (weightedExp n p.1 p.2) (weightedExp n t 0) < ε := by
      filter_upwards [ht', hsmall] with p hp hs
      have hz : weightedExp n t 0 = 0 := ite_eq_left le_rfl
      rw [hz, dist_zero_right]
      by_cases hx : p.2 ≤ 0
      · simpa only [weightedExp, ite_eq_left hx, norm_zero] using hε
      · have hx' : 0 < p.2 := lt_of_not_ge hx
        have hcap : 0 < max Y 0 + 1 := by positivity
        have hs' : max Y 0 + 1 < p.2⁻¹ := by
          have := (lt_inv_comm₀ hx' hcap).mp hs
          exact this
        have hN : max Y 0 ≤ p.2⁻¹ - 1 := by linarith
        have hy0 : 0 ≤ p.2⁻¹ - 1 := (le_max_right Y 0).trans hN
        have hyY : Y ≤ p.2⁻¹ - 1 := (le_max_left Y 0).trans hN
        have hb := hY _ hyY
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
        rw [weightedExp, ite_eq_right hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        apply lt_of_le_of_lt _ hb
        gcongr
    exact h'
  · have hc : ContinuousAt (fun p : ℝ × ℝ => (p.2⁻¹ - 1)^n *
        Real.exp (-p.1 * (p.2⁻¹ - 1))) (t, x) := by
      have h2 : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (t, x) := continuous_snd.continuousAt
      have h : ContinuousAt (fun p : ℝ × ℝ => p.2⁻¹ - 1) (t, x) :=
        (h2.inv₀ hx.ne').sub continuousAt_const
      exact (h.pow n).mul (Real.continuous_exp.continuousAt.comp
        (continuous_fst.continuousAt.neg.mul h))
    apply (hc.congr ?_).continuousWithinAt
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hx)] with p hp
    exact (ite_eq_right (not_le.mpr hp) : weightedExp n p.1 p.2 = _).symm

/-- At positive time all polynomially weighted heat multipliers vanishing at zero are continuous. -/
def weightedHeat (n : ℕ) (t : ℝ) (ht : 0 < t) : C(Interval, ℝ) :=
  ⟨fun x => weightedExp n t x, (weightedExp_joint n).comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun _ => ⟨ht, Set.mem_univ _⟩)⟩

/-- Positive-time weighted multipliers depend continuously on time in the supremum norm. -/
theorem weightedHeat_time_continuous (n : ℕ) :
    Continuous (fun t : Set.Ioi (0:ℝ) => weightedHeat n t t.property) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (weightedExp_joint n).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, Set.mem_univ _⟩)

/-- The zero-th weight is the heat multiplier itself. -/
theorem weightedHeat_zero (t : ℝ) (ht : 0 < t) : weightedHeat 0 t ht = heatScalar t ht := by
  ext x
  change weightedExp 0 t x = extendedExp t x
  simp [weightedExp, extendedExp]

/-- The coordinate times the graph lift multiplier is the heat multiplier. -/
theorem coord_mul_lift (t : ℝ) (ht : 0 < t) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Interval, ℝ)) *
      (weightedHeat 0 t ht + weightedHeat 1 t ht) = heatScalar t ht := by
  ext x
  change (x : ℝ) * (weightedExp 0 t x + weightedExp 1 t x) = extendedExp t x
  by_cases hx : (x : ℝ) ≤ 0
  · simp [weightedExp, extendedExp, hx]
  · have hx' : (x : ℝ) ≠ 0 := (lt_of_not_ge hx).ne'
    simp only [weightedExp, extendedExp, ite_eq_right hx, pow_zero, pow_one, one_mul]
    field_simp
    ring

private theorem point_hasDerivAt (n : ℕ) (x : Interval) (t : ℝ) :
    HasDerivAt (fun s => weightedExp n s x) (-weightedExp (n+1) t x) t := by
  by_cases hx : (x : ℝ) ≤ 0
  · simpa only [weightedExp, ite_eq_left hx, neg_zero] using hasDerivAt_const t (0:ℝ)
  · simp only [weightedExp, ite_eq_right hx]
    let a := (x : ℝ)⁻¹ - 1
    have h : HasDerivAt (fun s : ℝ => -s * a) (-a) t := by
      simpa only [id_eq, Pi.neg_apply, neg_one_mul] using (hasDerivAt_id t).neg.mul_const a
    convert (h.exp.const_mul (a^n)) using 1
    rw [pow_succ]
    ring

/-- Positive-time derivative in the sup-norm space, established by integrating the continuous
derivative. -/
theorem weightedHeat_hasDerivAt (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => if hs : 0 < s then weightedHeat n s hs else 0)
      (-weightedHeat (n+1) t ht) t := by
  let F := fun s => if hs : 0 < s then weightedHeat n s hs else 0
  let G := fun s => if hs : 0 < s then -weightedHeat (n+1) s hs else 0
  have hG : ContinuousOn G (Set.Ioi 0) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine ((weightedHeat_time_continuous (n+1)).neg).congr ?_
    intro s
    change -weightedHeat (n+1) s s.property = G s
    dsimp [G]
    rw [dite_eq_left (show (0 : ℝ) < (s : ℝ) from s.property)]
  have hGa : ContinuousAt G t := hG.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hGI (s : ℝ) (hs : 0 < s) : IntervalIntegrable G MeasureTheory.volume t s := by
    exact (hG.mono (fun r hr => (lt_min ht hs).trans_le hr.1)).intervalIntegrable
  have hGa' : HasDerivAt (fun s => ∫ r in t..s, G r) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hGI t ht)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hG t ht) hGa
  have hg : ∀ᶠ s : ℝ in 𝓝 t, F s = F t + ∫ r in t..s, G r := by
    filter_upwards [lt_mem_nhds ht] with s hs
    ext x
    let L : C(Interval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hmap := L.intervalIntegral_comp_comm (hGI s hs)
    change F s x = F t x + (∫ r in t..s, G r) x
    change (∫ r in t..s, G r x) = (∫ r in t..s, G r) x at hmap
    rw [← hmap]
    have hex : (∫ r in t..s, G r x) = weightedExp n s x - weightedExp n t x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro r hr
        have hr' : 0 < r := (show 0 < min t s from lt_min ht hs).trans_le hr.1
        have h := point_hasDerivAt n x r
        rw [show G r = -weightedHeat (n+1) r hr' from dite_eq_left hr']
        exact h
      · exact intervalIntegrable_iff.mpr (L.integrable_comp (hGI s hs).def')
    rw [hex]
    simp only [F, dite_eq_left ht, dite_eq_left hs]
    change weightedExp n s x = weightedExp n t x + (weightedExp n s x - weightedExp n t x)
    ring
  have h := (hGa'.const_add (F t)).congr_of_eventuallyEq hg
  simpa [F, G, ht] using h

/-- Scalar backward Euler steps on the same spectral interval. -/
def eulerScalar (t : ℝ) (ht : 0 < t) (n : ℕ) : C(Interval, ℝ) :=
  let r : ℝ := ((n : ℝ) + 1) / t
  r • resolventScalar r (div_pos (by positivity) ht)

private theorem eulerScalar_eval {t : ℝ} (ht : 0 < t) (n : ℕ) (x : Interval)
    (hx : (x : ℝ) ≠ 0) :
    eulerScalar t ht n x = (1 + t * ((x : ℝ)⁻¹ - 1) / ((n : ℝ) + 1))⁻¹ := by
  change (((n : ℝ) + 1) / t) * ((x : ℝ) / (1 + (((n : ℝ) + 1) / t - 1) * x)) = _
  have hy : 0 ≤ (x : ℝ)⁻¹ - 1 := interval_inv_sub_nonneg x hx
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hd : 0 < 1 + t * ((x : ℝ)⁻¹ - 1) / ((n : ℝ) + 1) := by positivity
  have hz : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 hx.symm
  have hden : 1 + (((n : ℝ) + 1) / t - 1) * (x : ℝ) =
      (((n : ℝ) + 1) / t) * x * (1 + t * ((x : ℝ)⁻¹ - 1) / ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [hden]
  field_simp

private theorem eulerApprox_log {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (n : ℕ) :
    let N : ℝ := (n : ℝ) + 1
    let z := t*y
    let a := (1 + z/N) ^ (n+1)
    0 ≤ a⁻¹ - Real.exp (-z) ∧
      a⁻¹ - Real.exp (-z) ≤ t^2 * y^2 / N := by
  intro N z a
  have hN : 0 < N := by dsimp [N]; positivity
  have hz : 0 ≤ z := mul_nonneg ht.le hy
  have hu : 0 ≤ z/N := div_nonneg hz hN.le
  have hbase : 0 < 1 + z/N := by positivity
  have hupper := Real.log_le_sub_one_of_pos hbase
  have hlower := Real.one_sub_inv_le_log_of_pos hbase
  have hg0 : 0 ≤ Real.log (1 + z/N) := Real.log_nonneg (by linarith)
  have h₀ : 0 ≤ N * Real.log (1 + z/N) := mul_nonneg hN.le hg0
  have h₁ : N * Real.log (1 + z/N) ≤ z := by
    have hh := mul_le_mul_of_nonneg_left hupper hN.le
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hN.ne'] at hh
    exact hh
  have h₂ : z - N * Real.log (1 + z/N) ≤ z^2/N := by
    have hh := mul_le_mul_of_nonneg_left hlower hN.le
    have hr : N * (1 - (1 + z/N)⁻¹) = z / (1 + z/N) := by field_simp; ring
    rw [hr] at hh
    have hh' : z - z / (1 + z/N) ≤ z^2 / N := by
      have H : z - z / (1 + z/N) = (z^2/N) / (1 + z/N) := by field_simp; ring
      rw [H]
      exact div_le_self (by positivity) (by linarith)
    linarith
  have ha : a⁻¹ = Real.exp (-(N * Real.log (1 + z/N))) := by
    rw [Real.exp_neg, mul_comm N, Real.exp_mul, Real.exp_log hbase]
    dsimp [a, N]
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  rw [ha]
  have h₃ := Real.exp_le_exp.mpr (show -z ≤ -(N * Real.log (1 + z/N)) by linarith)
  refine ⟨sub_nonneg.mpr h₃,?_⟩
  let d := z - N * Real.log (1 + z/N)
  have split : Real.exp (-z) =
      Real.exp (-(N * Real.log (1 + z/N))) * Real.exp (-d) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  rw [split, ← mul_one_sub]
  have hfour : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have hfive : 0 ≤ 1 - Real.exp (-d) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr h₁)))
  have hsix : Real.exp (-(N * Real.log (1 + z/N))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₀)
  have hbound := mul_le_mul_of_nonneg_right hsix hfive
  rw [one_mul] at hbound
  exact hbound.trans (hfour.trans (h₂.trans (by dsimp [z]; ring_nf; exact le_rfl)))

/-- The exact backward Euler powers converge uniformly in the spectral parameter. -/
theorem eulerScalar_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (eulerScalar t ht n)^(n+1)) atTop (𝓝 (heatScalar t ht)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := 2 / (ε*t)
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : Tendsto (fun n : ℕ => (t^2*K^2) / ((n : ℝ)+1)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hh).const_mul (t^2*K^2)
  filter_upwards [((Metric.tendsto_nhds.mp hc) (ε/2) (by positivity))] with n hn
  have hn' : (t^2*K^2) / ((n : ℝ)+1) < ε/2 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hn
    exact hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (by linarith : 0 ≤ ε / 2)).mpr ?_) (by linarith)
  intro x
  rw [ContinuousMap.sub_apply, ContinuousMap.pow_apply, heatScalar_apply]
  by_cases hx : (x : ℝ) = 0
  · rw [ite_eq_left hx]
    change ‖(((((n : ℝ) + 1) / t) * ((x : ℝ) / _))^(n+1)) - 0‖ ≤ ε / 2
    rw [hx, zero_div, mul_zero, zero_pow (Nat.succ_ne_zero n), sub_zero, norm_zero]
    positivity
  · rw [ite_eq_right hx, eulerScalar_eval ht n x hx, inv_pow]
    let y := (x : ℝ)⁻¹ - 1
    have hy : 0 ≤ y := interval_inv_sub_nonneg x hx
    have hN : 0 < (n : ℝ)+1 := by positivity
    have bound := eulerApprox_log ht hy n
    have hb : 0 ≤ ((1 + t*y / ((n : ℝ)+1))^(n+1))⁻¹ - Real.exp (-t*y) := by
      simpa only [neg_mul] using bound.1
    rw [Real.norm_eq_abs]
    change |((1 + t*y / ((n : ℝ)+1))^(n+1))⁻¹ - Real.exp (-t*y)| ≤ ε/2
    rw [abs_of_nonneg hb]
    by_cases hyK : y ≤ K
    · apply (show ((1 + t*y / ((n : ℝ)+1))^(n+1))⁻¹ - Real.exp (-t*y) ≤ t^2*y^2 / ((n : ℝ)+1) by
        simpa only [neg_mul] using bound.2).trans
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy hyK 2) (sq_nonneg t)) hN.le).trans hn'.le
    · have hbase : 1 + t*y ≤ (1 + t*y / ((n : ℝ)+1)) ^ (n+1) := by
        have hz := div_nonneg (mul_nonneg ht.le hy) hN.le
        have h := one_add_mul_le_pow (a := t*y / ((n : ℝ)+1))
          (by linarith only [hz]) (n+1)
        convert h using 1
        push_cast
        field_simp
      have hD : 0 < (1 + t*y / ((n : ℝ)+1)) ^ (n+1) := by positivity
      have hsmall : (1 + t*y)⁻¹ ≤ ε / 2 := by
        have hy' : K ≤ y := (lt_of_not_ge hyK).le
        have hKy : t*K ≤ t*y := mul_le_mul_of_nonneg_left hy' ht.le
        have hK' : t*K = 2/ε := by dsimp [K]; field_simp
        rw [hK'] at hKy
        rw [← one_div, div_le_iff₀ (by positivity)]
        have : 2 ≤ t*y*ε := (div_le_iff₀ hε).mp hKy
        nlinarith
      apply le_trans (sub_le_self _ (Real.exp_pos _).le)
      exact ((inv_le_inv₀ hD (show 0 < 1+t*y by positivity)).mpr hbase).trans hsmall

private theorem energy_multiplier_antitone {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (x : Interval) :
    (heatScalar s (ht.trans_le hts) * weightedHeat 1 s (ht.trans_le hts)) x ≤
      (heatScalar t ht * weightedHeat 1 t ht) x := by
  simp only [ContinuousMap.mul_apply, heatScalar_apply]
  by_cases hx : (x : ℝ) = 0
  · simp [hx]
  · let y : ℝ := (x : ℝ)⁻¹ - 1
    have hy : 0 ≤ y := interval_inv_sub_nonneg x hx
    have hx' : ¬ (x : ℝ) ≤ 0 := not_le.mpr (lt_of_le_of_ne x.property.1 (Ne.symm hx))
    change (if (x : ℝ) = 0 then 0 else Real.exp (-s*y)) * weightedExp 1 s x ≤
      (if (x : ℝ) = 0 then 0 else Real.exp (-t*y)) * weightedExp 1 t x
    simp only [hx, ite_false, weightedExp, hx', pow_one, ← show (x : ℝ)⁻¹ - 1 = y from rfl]
    have h : Real.exp (-s*y) ≤ Real.exp (-t*y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hts) hy)
    exact mul_le_mul h (mul_le_mul_of_nonneg_left h hy) (by positivity) (Real.exp_pos _).le

end PhysicalHodgeHeatScalars

namespace DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.Realization

section PhysicalContract

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

/-- The graph pairing against the actual smooth compact one-form tests.
Membership in the realized minimal form domain is retained. -/
def PhysicalWeakGraph (B : CoreMaps g) (x h : CovectorL2 g) : Prop :=
  ∃ u : graphDomain B, realize B u = x ∧
    ∀ β : compactForms (I := I) (M := M) 1,
      energy B u (coreInclusion B β) = ⟪h, oneL2 B β⟫_ℝ

/-- The physical compact expression agrees with the operator graph of the same form. -/
def PhysicalCompactIdentification (B : CoreMaps g)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) : Prop :=
  ∀ α : compactForms (I := I) (M := M) 1,
    ∃ γ : compactForms (I := I) (M := M) 1,
      (∀ x, asCovector γ.val x = -(hodgeHeat g α.val x)) ∧
      (oneL2 B α, oneL2 B γ) ∈ A.graph ∧
      ∀ β : compactForms (I := I) (M := M) 1,
        Integrable (derivativePair g α.val β.val) (riemannianVolumeMeasure I M g) ∧
        Integrable (fun x => covectorPair g x (asCovector γ.val x) (asCovector β.val x))
          (riemannianVolumeMeasure I M g) ∧
        coreEnergy g α.val β.val =
          ∫ x, covectorPair g x (asCovector γ.val x) (asCovector β.val x)
            ∂(riemannianVolumeMeasure I M g)

/-- A strong Hilbert heat solution at positive time with the given physical initial trace. -/
def IsPhysicalHeatSolution (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (f : CovectorL2 g) (w : ℝ → CovectorL2 g) : Prop :=
  w 0 = f ∧ ContinuousOn w (Ici 0) ∧
    ∀ t : ℝ, 0 < t → ∃ h : A.domain,
      h.val = w t ∧ HasDerivAt w (-(A h)) t

/-- An operator and positive-time lift obey the original weak and physical equations. -/
def OriginalContract (B : CoreMaps g) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : ℝ → CovectorL2 g →L[ℝ] CovectorL2 g)
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B) : Prop :=
  (∀ x h, (x, h) ∈ A.graph ↔ PhysicalWeakGraph B x h) ∧
  PhysicalCompactIdentification B A ∧
  (∀ f : CovectorL2 g, IsPhysicalHeatSolution A f (fun t => S t f)) ∧
  (∀ f t, 0 < t → realize B (U t f) = S t f) ∧
  (∀ f T, 0 ≤ T →
    let e : ℝ → ℝ := fun t => if 0 < t then energy B (U t f) (U t f) else 0
    IntervalIntegrable e volume 0 T ∧
      ‖S T f‖ ^ 2 + 2 * (∫ t in 0..T, e t) = ‖f‖ ^ 2) ∧
  ∀ f w, IsPhysicalHeatSolution A f w → Set.EqOn w (fun t => S t f) (Ici 0)

/-- Strictly positive spectral shifts. -/
abbrev PositiveShift := Set.Ioi (0 : ℝ)

/-- A family of variational solutions in the original joint graph domain. -/
abbrev FormResolvents (B : CoreMaps g) :=
  PositiveShift → CovectorL2 g →L[ℝ] graphDomain B

/-- The physical resolvent is the realization of the variational solution. -/
def resolvent (B : CoreMaps g) (W : FormResolvents B) (shift : PositiveShift) :
    CovectorL2 g →L[ℝ] CovectorL2 g :=
  (realize B).comp (W shift)

/-- The form shifted by the physical L² pairing. -/
def shiftedPair (B : CoreMaps g) (shift : PositiveShift) :
    graphDomain B →L[ℝ] graphDomain B →L[ℝ] ℝ :=
  let pair : graphDomain B →L[ℝ] graphDomain B →L[ℝ] ℝ :=
    (innerSL ℝ : CovectorL2 g →L[ℝ] CovectorL2 g →L[ℝ] ℝ).bilinearComp
      (realize B) (realize B)
  energy B + (shift : ℝ) • pair

/-- The prescribed variational lift is obtained by inverting the coercive form map. -/
def variationalLift (B : CoreMaps g) [CompleteSpace (graphDomain B)]
    (shift : PositiveShift) (h : IsCoercive (shiftedPair B shift)) :
    CovectorL2 g →L[ℝ] graphDomain B :=
  h.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint (realize B))

/-- Exact variational equation and its uniqueness in the inherited graph domain. -/
def VariationalResolvent (B : CoreMaps g) (W : FormResolvents B) : Prop :=
  (∀ hV : CompleteSpace (graphDomain B),
    letI := hV
    ∀ shift, ∃ h : IsCoercive (shiftedPair B shift), W shift = variationalLift B shift h) ∧
  (∀ shift f v, shiftedPair B shift (W shift f) v = ⟪f, realize B v⟫_ℝ) ∧
  ∀ shift f u, (∀ v, shiftedPair B shift u v = ⟪f, realize B v⟫_ℝ) → u = W shift f

/-- The graph built from the unit-shift resolvent on the physical Hilbert space. -/
def graphFromResolvent (B : CoreMaps g) (W : FormResolvents B) :
    Submodule ℝ (CovectorL2 g × CovectorL2 g) :=
  let R := resolvent B W ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩
  LinearMap.range (R.toLinearMap.prod (LinearMap.id - R.toLinearMap))

/-- The canonical partial linear operator defined by the resolvent graph. -/
def associatedOperator (B : CoreMaps g) (W : FormResolvents B) :
    CovectorL2 g →ₗ.[ℝ] CovectorL2 g :=
  (graphFromResolvent B W).toLinearPMap

/-- The prescribed graph is the weak form graph, yielding a dense self-adjoint realization. -/
def OperatorContract (B : CoreMaps g) (W : FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) : Prop :=
  A = associatedOperator B W ∧ A.graph = graphFromResolvent B W ∧
  Dense (A.domain : Set (CovectorL2 g)) ∧ IsSelfAdjoint A ∧ A.IsClosed ∧
  (∀ h : A.domain, 0 ≤ ⟪A h, h.val⟫_ℝ) ∧
  (∀ x h, (x, h) ∈ A.graph ↔
    ∃ u : graphDomain B, realize B u = x ∧ ∀ v, energy B u v = ⟪h, realize B v⟫_ℝ) ∧
  (∀ x h, (x, h) ∈ A.graph ↔ PhysicalWeakGraph B x h) ∧
  (∀ x, x ∈ A.domain ↔ ∃ h, PhysicalWeakGraph B x h) ∧
  ∀ A' : CovectorL2 g →ₗ.[ℝ] CovectorL2 g,
    (∀ x h, (x, h) ∈ A'.graph ↔ PhysicalWeakGraph B x h) → A' = A

/-- The resolvent is the inverse shift on the same operator, including both directions. -/
def ResolventContract (B : CoreMaps g) (W : FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) : Prop :=
  VariationalResolvent B W ∧
  (∀ shift, IsSelfAdjoint (resolvent B W shift) ∧
    (∀ f, 0 ≤ ⟪resolvent B W shift f, f⟫_ℝ) ∧ ‖resolvent B W shift‖ ≤ (shift : ℝ)⁻¹ ∧
    Function.Injective (resolvent B W shift) ∧ DenseRange (resolvent B W shift)) ∧
  (∀ shift f, (resolvent B W shift f, f - (shift : ℝ) • resolvent B W shift f) ∈ A.graph) ∧
  (∀ shift (h : A.domain), resolvent B W shift ((shift : ℝ) • h.val + A h) = h.val) ∧
  ∀ shift ν, resolvent B W shift - resolvent B W ν =
    ((ν : ℝ) - (shift : ℝ)) • (resolvent B W shift).comp (resolvent B W ν)

/-- One backward Euler step for the actual operator, with the horizon divided into n+1 pieces. -/
def eulerStep (B : CoreMaps g) (W : FormResolvents B) (t : PositiveShift) (n : ℕ) :
    CovectorL2 g →L[ℝ] CovectorL2 g :=
  let shift : PositiveShift := ⟨((n : ℝ) + 1) / (t : ℝ),
    by
      change 0 < ((n : ℝ) + 1) / (t : ℝ)
      have ht : (0 : ℝ) < (t : ℝ) := t.property
      exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) ht⟩
  (shift : ℝ) • resolvent B W shift

/-- The semigroup is produced by the resolvent, with the associated operator as its exact
generator. -/
def HeatContract (B : CoreMaps g) (W : FormResolvents B)
    (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g) (S : BoundedC0Semigroup (CovectorL2 g))
    (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B) : Prop :=
  (∀ t : PositiveShift, ∀ f : CovectorL2 g,
    Tendsto (fun n : ℕ => ((eulerStep B W t n) ^ (n + 1)) f) atTop (𝓝 (S t.val f))) ∧
  (∀ t f, 0 ≤ t → ‖S t f‖ ≤ ‖f‖) ∧
  (∀ t, 0 ≤ t → IsSelfAdjoint (S t)) ∧
  (∀ f, Tendsto (fun t : ℝ => S t f) (𝓝[Set.Ici 0] 0) (𝓝 f)) ∧
  (∀ f h, HasDerivWithinAt (fun t : ℝ => S t f) (-h) (Ici 0) 0 ↔ (f, h) ∈ A.graph) ∧
  (∀ f, ContinuousOn (fun t : ℝ => U t f) (Ioi 0)) ∧
  (∀ f (t : ℝ), 0 < t → ∀ s, t ≤ s → energy B (U s f) (U s f) ≤ energy B (U t f) (U t f)) ∧
  (∀ f t, 0 < t → 2 * t * energy B (U t f) (U t f) ≤ ‖f‖ ^ 2) ∧
  (∀ (shift : PositiveShift) f,
    IntegrableOn (fun t : ℝ => Real.exp (-(shift : ℝ) * t) • S t f) (Ici 0) volume ∧
    (∫ t in Ici 0, Real.exp (-(shift : ℝ) * t) • S t f) = resolvent B W shift f) ∧
  OriginalContract B A S.toFun U

/-- The same supplied physical form dictionaries yield all native output maps. -/
def NativeContract (B : CoreMaps g) : Prop :=
  ∃ (W : FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B),
    OperatorContract B W A ∧ ResolventContract B W A ∧ HeatContract B W A S U

/-- Realize each given copy of the same exact minimal form data. -/
def NativeFromGraph (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ B : CoreMaps g, CoreMapIdentities B → ClosedFormContract B → NativeGreen B → NativeContract B

/-- The proposed minimal-form dependency and the realization share exactly one family of maps. -/
def WholeContract (g : SmoothRiemannianMetric I M) : Prop :=
  NativeFromGraph g ∧
    (Minimal.WholeContract g →
      ∃ B : CoreMaps g, CoreMapIdentities B ∧ NativeClosability B ∧ ClosedFormContract B ∧
        NativeGreen B ∧ NativeContract B)

end PhysicalContract

/-- The compact real spectral interval of a positive contraction. -/
abbrev SpectralInterval := Set.Icc (0 : ℝ) 1

/-- The coordinate of the unit-interval calculus. -/
def spectralCoordinate : C(SpectralInterval, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

section RealCalculus

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The real functional calculus of the specified operator, with operator-norm bound
and preservation of positivity. -/
def RealCalculus (R : X →L[ℝ] X)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) : Prop :=
  Φ spectralCoordinate = R ∧
    (∀ f, ‖Φ f‖ ≤ ‖f‖) ∧
    (∀ f, IsSelfAdjoint (Φ f)) ∧
    (∀ f, (∀ x, 0 ≤ f x) → (Φ f).IsPositive)

/-- The reusable real positive-contraction calculus to be constructed. -/
def RealCalculusExistence : Prop :=
  ∀ R : X →L[ℝ] X, R.IsPositive → ‖R‖ ≤ 1 →
    ∃ Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X), RealCalculus R Φ

/-- Construct the approved continuous calculus of each positive real contraction. -/
theorem realCalculusExistence : RealCalculusExistence (X := X) :=
  fun R hR hn => RealPositiveContraction.exists_continuousCalculus R hR hn

end RealCalculus

section PhysicalCalculus

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

/-- One real calculus produces the shifted resolvents, the exact backward Euler
steps, the heat and its positive graph-domain lift, using the same physical form. -/
def PhysicalCalculus (B : CoreMaps g) (W : FormResolvents B)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B) : Prop :=
  let unit : PositiveShift := ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩
  ∃ Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g),
    RealCalculus (resolvent B W unit) Φ ∧
    (∀ shift : PositiveShift, ∃ r : C(SpectralInterval, ℝ),
      (∀ x : SpectralInterval, r x = (x : ℝ) / (1 + ((shift : ℝ) - 1) * (x : ℝ))) ∧
      Φ r = resolvent B W shift) ∧
    (∀ (t : PositiveShift) (n : ℕ), ∃ e : C(SpectralInterval, ℝ),
      let shift : ℝ := ((n : ℝ) + 1) / (t : ℝ)
      (∀ x : SpectralInterval, e x = shift * (x : ℝ) / (1 + (shift - 1) * (x : ℝ))) ∧
      Φ e = eulerStep B W t n ∧ Φ (e ^ (n + 1)) = (eulerStep B W t n) ^ (n + 1)) ∧
    ∀ t : PositiveShift, ∃ h k : C(SpectralInterval, ℝ),
      (∀ x : SpectralInterval, h x =
        if (x : ℝ) = 0 then 0 else Real.exp (-(t : ℝ) * ((x : ℝ)⁻¹ - 1))) ∧
      k ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ spectralCoordinate * k = h ∧
      Φ h = S t.val ∧ (W unit).comp (Φ k) = U t.val

/-- The same native witnesses obey all approved laws and the specified calculus
identities at once. -/
def NativeContractWithCalculus (B : CoreMaps g) : Prop :=
  ∃ (W : FormResolvents B) (A : CovectorL2 g →ₗ.[ℝ] CovectorL2 g)
    (S : BoundedC0Semigroup (CovectorL2 g)) (U : ℝ → CovectorL2 g →L[ℝ] graphDomain B),
    OperatorContract B W A ∧ ResolventContract B W A ∧ HeatContract B W A S U ∧
      PhysicalCalculus B W S U

/-- The produced calculus accompanies the universal and supplied-form realizations. -/
def WholeContractWithCalculus (g : SmoothRiemannianMetric I M) : Prop :=
  (∀ B : CoreMaps g, CoreMapIdentities B → ClosedFormContract B → NativeGreen B →
    NativeContractWithCalculus B) ∧
  (Minimal.WholeContract g →
    ∃ B : CoreMaps g, CoreMapIdentities B ∧ NativeClosability B ∧ ClosedFormContract B ∧
      NativeGreen B ∧ NativeContractWithCalculus B)

end PhysicalCalculus

private def calculusCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X}
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ) :
    C(SpectralInterval, ℝ) →L[ℝ] (X →L[ℝ] X) :=
  Φ.toLinearMap.mkContinuous 1 (fun f => by
    change ‖Φ f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact hΦ.2.1 f)

private def heatMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (t : ℝ) : X →L[ℝ] X :=
  if ht : 0 < t then Φ (PhysicalHodgeHeatScalars.heatScalar t ht) else 1

private theorem heatMap_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X}
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ)
    (t : ℝ) : ‖heatMap Φ t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [heatMap, dite_eq_left ht]
    apply (hΦ.2.1 _).trans
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    obtain ⟨h₀, h₁⟩ := PhysicalHodgeHeatScalars.heatScalar_mem t ht x
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁
  · rw [heatMap, dite_eq_right ht]
    exact ContinuousLinearMap.norm_id_le

private theorem heatMap_contract {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X}
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ)
    (t : ℝ) (f : X) : ‖heatMap Φ t f‖ ≤ ‖f‖ :=
  ((heatMap Φ t).le_opNorm f).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (heatMap_norm Φ hΦ t) (norm_nonneg f)

private theorem heatMap_semigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X))
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    heatMap Φ (t+s) = (heatMap Φ t).comp (heatMap Φ s) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [heatMap, ContinuousLinearMap.one_def]
  rcases hs.eq_or_lt with rfl | hs
  · simp [heatMap, ContinuousLinearMap.one_def]
  rw [heatMap, dite_eq_left (add_pos ht hs), PhysicalHodgeHeatScalars.heatScalar_add t s ht hs,
      map_mul]
  simp only [heatMap, dite_eq_left ht, dite_eq_left hs, ContinuousLinearMap.mul_def]

private theorem heatScalar_trace_bound {t : ℝ} (ht : 0 < t) :
    ‖(PhysicalHodgeHeatScalars.heatScalar t ht - 1 : C(SpectralInterval, ℝ)) *
      spectralCoordinate‖ ≤ t := by
  apply (ContinuousMap.norm_le _ ht.le).mpr
  intro x
  change ‖(PhysicalHodgeHeatScalars.heatScalar t ht x - 1) * (x : ℝ)‖ ≤ t
  obtain ⟨hx₀, hx₁⟩ := x.property
  obtain ⟨he₀, he₁⟩ := PhysicalHodgeHeatScalars.heatScalar_mem t ht x
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he₁) hx₀)]
  by_cases hz : (x : ℝ) = 0
  · simpa only [hz, mul_zero, neg_zero] using ht.le
  · rw [PhysicalHodgeHeatScalars.heatScalar_apply, ite_eq_right hz]
    have h := Real.add_one_le_exp (-t * ((x : ℝ)⁻¹ - 1))
    have hh : -(Real.exp (-t * ((x : ℝ)⁻¹ - 1)) - 1) ≤ t * ((x : ℝ)⁻¹ - 1) := by linarith
    rw [← neg_mul]
    apply (mul_le_mul_of_nonneg_right hh hx₀).trans
    have key : t * ((x : ℝ)⁻¹ - 1) * (x : ℝ) = t * (1 - (x : ℝ)) := by
      field_simp
    rw [key]
    nlinarith

private theorem heatMap_trace (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (R : X →L[ℝ] X) (hR : DenseRange R)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ)
    (f : X) : Tendsto (fun t : ℝ => heatMap Φ t f) (𝓝[Set.Ici 0] 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,⟨v, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hR f) (ε/4) (by positivity)
  have hvt : ContinuousAt (fun t : ℝ => t * ‖v‖) 0 :=
    continuousAt_id.mul continuousAt_const
  have hv : ∀ᶠ t : ℝ in 𝓝[Set.Ici 0] (0 : ℝ), t * ‖v‖ < ε / 2 :=
    hvt.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa only [zero_mul] using (show 0 < ε/2 by positivity)))
  filter_upwards [self_mem_nhdsWithin, hv] with t ht htε
  have h1 : ‖heatMap Φ t (f - R v)‖ < ε / 4 := by
    apply (heatMap_contract Φ hΦ t (f - R v)).trans_lt
    rwa [dist_eq_norm] at hy
  have h2 : ‖heatMap Φ t (R v) - R v‖ < ε / 2 := by
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
    · simp [heatMap, hε]
    · have hA :=
        (Φ ((PhysicalHodgeHeatScalars.heatScalar t ht' - 1) * spectralCoordinate)).le_opNorm v
      have hB := (hΦ.2.1 _).trans (heatScalar_trace_bound ht')
      rw [heatMap, dite_eq_left ht']
      calc
        ‖Φ (PhysicalHodgeHeatScalars.heatScalar t ht') (R v) - R v‖ =
            ‖Φ ((PhysicalHodgeHeatScalars.heatScalar t ht' - 1) * spectralCoordinate) v‖ := by
          rw [map_mul, map_sub, map_one, hΦ.1, mul_apply_eq_comp, sub_apply, one_apply_eq_self]
        _ ≤ ‖Φ ((PhysicalHodgeHeatScalars.heatScalar t ht' - 1) * spectralCoordinate)‖ * ‖v‖ := hA
        _ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
        _ < ε / 2 := htε
  have h3 : ‖R v - f‖ < ε / 4 := by rwa [← dist_eq_norm, dist_comm]
  rw [dist_eq_norm]
  have he : heatMap Φ t f - f =
      heatMap Φ t (f - R v) + (heatMap Φ t (R v) - R v) + (R v - f) := by
    rw [map_sub]
    abel
  rw [he]
  have hh := norm_add_le (heatMap Φ t (f - R v) + (heatMap Φ t (R v) - R v)) (R v - f)
  have hh' := norm_add_le (heatMap Φ t (f - R v)) (heatMap Φ t (R v) - R v)
  linarith

private theorem heatMap_hasDerivAt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X}
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ)
    (f : X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatMap Φ s f)
      (-(Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht) f)) t := by
  let F := calculusCLM Φ hΦ
  let L : (X →L[ℝ] X) →L[ℝ] X :=
    (ContinuousLinearMap.apply ℝ X f)
  have hp := PhysicalHodgeHeatScalars.weightedHeat_hasDerivAt 0 ht
  have hq := (L.comp F).hasFDerivAt.comp_hasDerivAt t hp
  have heq : (fun s => heatMap Φ s f) =ᶠ[𝓝 t]
      ((L.comp F) ∘
        fun s => if hs : 0 < s then PhysicalHodgeHeatScalars.weightedHeat 0 s hs else 0) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, heatMap, dite_eq_left hs,
      PhysicalHodgeHeatScalars.weightedHeat_zero]
    rfl
  have hr := hq.congr_of_eventuallyEq heq
  change HasDerivAt (fun s => heatMap Φ s f)
    (L (F (-PhysicalHodgeHeatScalars.weightedHeat 1 t ht))) t at hr
  rw [map_neg, map_neg] at hr
  exact hr

private def heatSemigroup {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {R : X →L[ℝ] X} (hR : DenseRange R)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (X →L[ℝ] X)) (hΦ : RealCalculus R Φ) :
    BoundedC0Semigroup X where
  toFun := heatMap Φ
  apply_zero := by simp [heatMap, ContinuousLinearMap.one_def]
  apply_add := fun t s => heatMap_semigroup Φ t s
  opNorm_le_one := fun t _ => heatMap_norm Φ hΦ t
  continuousOn_apply := by
    intro f t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
    · have h := heatMap_trace X R hR Φ hΦ f
      change Tendsto (fun t : ℝ => heatMap Φ t f) (𝓝[Set.Ici 0] 0) (𝓝 (heatMap Φ 0 f))
      simpa [heatMap] using h
    · exact (heatMap_hasDerivAt Φ hΦ f ht').continuousAt.continuousWithinAt


section Variational

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M}

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem shiftedPair_apply (B : CoreMaps g) (shift : PositiveShift) (u v : graphDomain B) :
    shiftedPair B shift u v = energy B u v + (shift : ℝ) * ⟪realize B u, realize B v⟫_ℝ := by
  simp only [shiftedPair, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]

omit [I.Boundaryless] in
private theorem shiftedPair_symm (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (u v : graphDomain B) :
    shiftedPair B shift u v = shiftedPair B shift v u := by
  rw [shiftedPair_apply, shiftedPair_apply, hB.2.2.2.2.2.2.2.1 u v,
    real_inner_comm (realize B u) (realize B v)]

omit [I.Boundaryless] in
private theorem shiftedPair_coercive (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) : IsCoercive (shiftedPair B shift) := by
  have hs : (0 : ℝ) < (shift : ℝ) := shift.property
  refine ⟨min 1 (shift : ℝ), lt_min zero_lt_one hs, ?_⟩
  intro u
  have he := hB.2.2.2.2.2.2.2.2.1 u
  have hn := hB.2.2.2.2.2.2.2.2.2.1 u
  let c := min 1 (shift : ℝ)
  have hq : c * energy B u u ≤ energy B u u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (shift : ℝ)) he
  have hj : c * ‖realize B u‖ ^ 2 ≤ (shift : ℝ) * ‖realize B u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (shift : ℝ)) (sq_nonneg _)
  calc
    c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 := by ring
    _ = c * ‖realize B u‖ ^ 2 + c * energy B u u := by rw [← hn, mul_add]
    _ ≤ (shift : ℝ) * ‖realize B u‖ ^ 2 + energy B u u := add_le_add hj hq
    _ = shiftedPair B shift u u := by rw [shiftedPair_apply, real_inner_self_eq_norm_sq, add_comm]

/-- The canonical variational solutions on the given completed physical form. -/
def formResolvents (B : CoreMaps g) (hB : ClosedFormContract B) : FormResolvents B :=
  letI : CompleteSpace (graphDomain B) := hB.1
  fun shift => variationalLift B shift (shiftedPair_coercive B hB shift)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem variationalLift_spec (B : CoreMaps g) [CompleteSpace (graphDomain B)]
    (shift : PositiveShift) (h : IsCoercive (shiftedPair B shift))
    (f : CovectorL2 g) (v : graphDomain B) :
    shiftedPair B shift (variationalLift B shift h f) v = ⟪f, realize B v⟫_ℝ := by
  change shiftedPair B shift (h.continuousLinearEquivOfBilin.symm
    ((ContinuousLinearMap.adjoint (realize B)) f)) v = _
  rw [← h.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.adjoint_inner_left]

omit [I.Boundaryless] in
private theorem formResolvents_spec (B : CoreMaps g) (hB : ClosedFormContract B) :
    VariationalResolvent B (formResolvents B hB) := by
  let : CompleteSpace (graphDomain B) := hB.1
  refine ⟨fun _ shift => ⟨shiftedPair_coercive B hB shift, rfl⟩, ?_, ?_⟩
  · exact fun shift f v => variationalLift_spec B shift (shiftedPair_coercive B hB shift) f v
  · intro shift f u hu
    have h := shiftedPair_coercive B hB shift
    change u = h.continuousLinearEquivOfBilin.symm ((ContinuousLinearMap.adjoint (realize B)) f)
    apply h.continuousLinearEquivOfBilin.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ext_inner_right ℝ fun v => by
      rw [h.continuousLinearEquivOfBilin_apply, ContinuousLinearMap.adjoint_inner_left, hu]

omit [I.Boundaryless] in
private theorem resolvent_inner (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (f h : CovectorL2 g) :
    ⟪resolvent B (formResolvents B hB) shift f, h⟫_ℝ =
      ⟪f, resolvent B (formResolvents B hB) shift h⟫_ℝ := by
  let W := formResolvents B hB
  have hh := (formResolvents_spec B hB).2.1 shift h (W shift f)
  rw [shiftedPair_symm B hB, real_inner_comm] at hh
  exact hh.symm.trans ((formResolvents_spec B hB).2.1 shift f (W shift h))

omit [I.Boundaryless] in
private theorem resolvent_adjoint (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) :
    (resolvent B (formResolvents B hB) shift).adjoint =
      resolvent B (formResolvents B hB) shift := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (resolvent_inner B hB shift)

omit [I.Boundaryless] in
private theorem resolvent_energy (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (f : CovectorL2 g) :
    energy B (formResolvents B hB shift f) (formResolvents B hB shift f) +
      (shift : ℝ) * ‖resolvent B (formResolvents B hB) shift f‖ ^ 2 =
        ⟪f, resolvent B (formResolvents B hB) shift f⟫_ℝ := by
  have h := (formResolvents_spec B hB).2.1 shift f (formResolvents B hB shift f)
  rw [shiftedPair_apply, real_inner_self_eq_norm_sq] at h
  exact h

omit [I.Boundaryless] in
private theorem resolvent_positive (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) : (resolvent B (formResolvents B hB) shift).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr (resolvent_adjoint B hB shift), fun f => ?_⟩
  have hs : (0 : ℝ) < (shift : ℝ) := shift.property
  rw [real_inner_comm, ← resolvent_energy B hB shift f]
  exact add_nonneg (hB.2.2.2.2.2.2.2.2.1 _) (mul_nonneg hs.le (sq_nonneg _))

omit [I.Boundaryless] in
private theorem resolvent_opNorm_le (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) : ‖resolvent B (formResolvents B hB) shift‖ ≤ (shift : ℝ)⁻¹ := by
  let R := resolvent B (formResolvents B hB) shift
  have hs : (0 : ℝ) < (shift : ℝ) := shift.property
  refine ContinuousLinearMap.opNorm_le_bound R (inv_nonneg.mpr hs.le) fun f => ?_
  have henergy := resolvent_energy B hB shift f
  have he := hB.2.2.2.2.2.2.2.2.1 (formResolvents B hB shift f)
  have hinner := real_inner_le_norm f (R f)
  by_cases hz : R f = 0
  · simp only [hz, norm_zero]
    positivity
  · have hp : 0 < ‖R f‖ := norm_pos_iff.mpr hz
    have hb : ((shift : ℝ) * ‖R f‖) * ‖R f‖ ≤ ‖f‖ * ‖R f‖ := by
      change energy B (formResolvents B hB shift f) (formResolvents B hB shift f) +
        (shift : ℝ) * ‖R f‖ ^ 2 = ⟪f, R f⟫_ℝ at henergy
      nlinarith
    have hb' := (mul_le_mul_iff_of_pos_right hp).mp hb
    rw [← div_eq_inv_mul, le_div_iff₀ hs, mul_comm]
    exact hb'

omit [I.Boundaryless] in
private theorem resolvent_injective (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) : Function.Injective (resolvent B (formResolvents B hB) shift) := by
  intro f h heq
  have ha : formResolvents B hB shift f = formResolvents B hB shift h :=
    hB.2.2.1 heq
  apply ext_inner_right ℝ
  intro z
  refine hB.2.2.2.1.induction_on z
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro b
  rw [← (formResolvents_spec B hB).2.1 shift f b, ← (formResolvents_spec B hB).2.1 shift h b, ha]

omit [I.Boundaryless] in
private theorem resolvent_denseRange (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) : DenseRange (resolvent B (formResolvents B hB) shift) := by
  let R := resolvent B (formResolvents B hB) shift
  apply (Submodule.dense_iff_topologicalClosure_eq_top (s := R.range)).mpr
  have h := R.orthogonal_ker
  change R.kerᗮ = (resolvent B (formResolvents B hB) shift).adjoint.range.topologicalClosure at h
  rw [resolvent_adjoint B hB, show R.ker = ⊥ from LinearMap.ker_eq_bot.mpr
    (resolvent_injective B hB shift), Submodule.bot_orthogonal_eq_top] at h
  exact h.symm

omit [I.Boundaryless] in
private theorem shiftedGraph_solve (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (f : CovectorL2 g) :
    ∃ u : graphDomain B, realize B u = resolvent B (formResolvents B hB) shift f ∧
      ∀ v, energy B u v =
        ⟪f - (shift : ℝ) • resolvent B (formResolvents B hB) shift f, realize B v⟫_ℝ := by
  refine ⟨formResolvents B hB shift f, rfl, fun v => ?_⟩
  have h := (formResolvents_spec B hB).2.1 shift f v
  rw [shiftedPair_apply] at h
  simp only [inner_sub_left, real_inner_smul_left]
  change energy B (formResolvents B hB shift f) v =
    ⟪f, realize B v⟫_ℝ - (shift : ℝ) *
      ⟪realize B (formResolvents B hB shift f), realize B v⟫_ℝ
  linarith

omit [I.Boundaryless] in
private theorem shiftedGraph_inverse (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (x z : CovectorL2 g) (u : graphDomain B)
    (hx : realize B u = x) (he : ∀ v, energy B u v = ⟪z, realize B v⟫_ℝ) :
    resolvent B (formResolvents B hB) shift ((shift : ℝ) • x + z) = x := by
  have hu := (formResolvents_spec B hB).2.2 shift ((shift : ℝ) • x + z) u
    (fun v => by rw [shiftedPair_apply, he, hx, inner_add_left, real_inner_smul_left, add_comm])
  exact (congrArg (realize B) hu).symm.trans hx

omit [I.Boundaryless] in
private theorem associatedOperator_graph (B : CoreMaps g) (hB : ClosedFormContract B) :
    (associatedOperator B (formResolvents B hB)).graph =
      graphFromResolvent B (formResolvents B hB) := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x, y⟩ ⟨f, hf⟩ hx
  let shift : PositiveShift := ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩
  let R := resolvent B (formResolvents B hB) shift
  change (R f, f - R f) = (x, y) at hf
  have hxf := congrArg Prod.fst hf
  change x = 0 at hx
  have hf0 : f = 0 := (resolvent_injective B hB shift) (by simpa only [map_zero, hx] using hxf)
  have hy := congrArg Prod.snd hf
  simpa only [hf0, map_zero, sub_zero] using hy.symm

omit [I.Boundaryless] in
private theorem associatedOperator_mem_graph_iff (B : CoreMaps g) (hB : ClosedFormContract B)
    (x z : CovectorL2 g) :
    (x, z) ∈ (associatedOperator B (formResolvents B hB)).graph ↔
      ∃ u : graphDomain B, realize B u = x ∧
        ∀ v, energy B u v = ⟪z, realize B v⟫_ℝ := by
  let shift : PositiveShift := ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩
  let R := resolvent B (formResolvents B hB) shift
  rw [associatedOperator_graph B hB]
  change (∃ f : CovectorL2 g, (R f, f - R f) = (x, z)) ↔ _
  constructor
  · rintro ⟨f, hf⟩
    have h := shiftedGraph_solve B hB shift f
    change ∃ u : graphDomain B, realize B u = R f ∧
      ∀ v, energy B u v = ⟪f - (1 : ℝ) • R f, realize B v⟫_ℝ at h
    rw [one_smul] at h
    obtain ⟨u, hu, he⟩ := h
    refine ⟨u, hu.trans (congrArg Prod.fst hf), fun v => ?_⟩
    exact (he v).trans (congrArg (fun w => ⟪w, realize B v⟫_ℝ) (congrArg Prod.snd hf))
  · rintro ⟨u, hx, he⟩
    have h := shiftedGraph_inverse B hB shift x z u hx he
    change R ((1 : ℝ) • x + z) = x at h
    rw [one_smul] at h
    refine ⟨x + z, Prod.ext h ?_⟩
    change x + z - R (x+z) = z
    rw [h]
    abel

omit [I.Boundaryless] in
private theorem associatedOperator_weak (B : CoreMaps g) (hB : ClosedFormContract B)
    (x z : CovectorL2 g) :
    (x, z) ∈ (associatedOperator B (formResolvents B hB)).graph ↔ PhysicalWeakGraph B x z := by
  rw [associatedOperator_mem_graph_iff B hB]
  constructor
  · rintro ⟨u, hx, hu⟩
    refine ⟨u, hx, fun β => ?_⟩
    rw [hu, (hB.2.2.2.2.2.1 β).1]
  · rintro ⟨u, hx, hu⟩
    refine ⟨u, hx, fun v => ?_⟩
    refine hB.2.1.induction_on v
      (isClosed_eq (energy B u).continuous (continuous_const.inner (realize B).continuous)) ?_
    intro β
    rw [(hB.2.2.2.2.2.1 β).1]
    exact hu β

omit [I.Boundaryless] in
private theorem associatedOperator_shift_mem (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (f : CovectorL2 g) :
    let R := resolvent B (formResolvents B hB) shift
    (R f, f - (shift : ℝ) • R f) ∈ (associatedOperator B (formResolvents B hB)).graph :=
  (associatedOperator_mem_graph_iff B hB _ _).mpr (shiftedGraph_solve B hB shift f)

omit [I.Boundaryless] in
private theorem associatedOperator_shift_inverse (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift : PositiveShift) (v : (associatedOperator B (formResolvents B hB)).domain) :
    let A := associatedOperator B (formResolvents B hB)
    resolvent B (formResolvents B hB) shift ((shift : ℝ) • v.val + A v) = v.val := by
  let A := associatedOperator B (formResolvents B hB)
  obtain ⟨u, hx, he⟩ := (associatedOperator_mem_graph_iff B hB _ _).mp (A.mem_graph v)
  exact shiftedGraph_inverse B hB shift v.val (A v) u hx he

omit [I.Boundaryless] in
private theorem associatedOperator_dense (B : CoreMaps g) (hB : ClosedFormContract B) :
    Dense ((associatedOperator B (formResolvents B hB)).domain : Set (CovectorL2 g)) := by
  let shift : PositiveShift := ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩
  apply (resolvent_denseRange B hB shift).mono
  rintro _ ⟨f, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph (associatedOperator_shift_mem B hB shift f)

omit [I.Boundaryless] in
private theorem associatedOperator_symmetric (B : CoreMaps g) (hB : ClosedFormContract B) :
    let A := associatedOperator B (formResolvents B hB)
    ∀ v w : A.domain, ⟪A v, w.val⟫_ℝ = ⟪v.val, A w⟫_ℝ := by
  intro A v w
  obtain ⟨x, hx, hvx⟩ := (associatedOperator_mem_graph_iff B hB _ _).mp (A.mem_graph v)
  obtain ⟨y, hy, hwy⟩ := (associatedOperator_mem_graph_iff B hB _ _).mp (A.mem_graph w)
  calc
    ⟪A v, w.val⟫_ℝ = energy B x y := hy ▸ (hvx y).symm
    _ = energy B y x := hB.2.2.2.2.2.2.2.1 x y
    _ = ⟪v.val, A w⟫_ℝ := by rw [hwy, hx, real_inner_comm]

omit [I.Boundaryless] in
private theorem associatedOperator_selfAdjoint (B : CoreMaps g) (hB : ClosedFormContract B) :
    IsSelfAdjoint (associatedOperator B (formResolvents B hB)) := by
  let A := associatedOperator B (formResolvents B hB)
  let shift : PositiveShift := ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩
  change IsSelfAdjoint A
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (associatedOperator_dense B hB)]
  ext ⟨x, z⟩
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h
    let R := resolvent B (formResolvents B hB) shift
    let v := R (x + z)
    have hv := associatedOperator_shift_mem B hB shift (x+z)
    change (v, x + z - (1 : ℝ) • v) ∈ A.graph at hv
    rw [one_smul] at hv
    let V : A.domain := ⟨v, LinearPMap.mem_domain_of_mem_graph hv⟩
    have hvA : A V = x + z - v :=
      A.mem_graph_snd_inj (A.mem_graph V) hv rfl
    have horth : ∀ w : CovectorL2 g, ⟪w, x - v⟫_ℝ = 0 := by
      intro w
      let y := R w
      have hy := associatedOperator_shift_mem B hB shift w
      change (y, w - (1 : ℝ) • y) ∈ A.graph at hy
      rw [one_smul] at hy
      let Y : A.domain := ⟨y, LinearPMap.mem_domain_of_mem_graph hy⟩
      have hyA : A Y = w - y := A.mem_graph_snd_inj (A.mem_graph Y) hy rfl
      have hyv := associatedOperator_symmetric B hB Y V
      change ⟪A Y, v⟫_ℝ = ⟪y, A V⟫_ℝ at hyv
      rw [hyA, hvA] at hyv
      have hyx := h y (w-y) hy
      simp only [inner_sub_right, inner_sub_left, inner_add_right] at hyv hyx ⊢
      linarith
    have eq : x = v := sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp (horth (x-v))
    simpa only [← eq, add_sub_cancel_left] using hv
  · intro hx y w hy
    obtain ⟨v, rfl, rfl⟩ := (A.mem_graph_iff.mp hx)
    obtain ⟨u, rfl, rfl⟩ := (A.mem_graph_iff.mp hy)
    exact sub_eq_zero.mpr (associatedOperator_symmetric B hB u v)

omit [I.Boundaryless] in
private theorem associatedOperator_nonneg (B : CoreMaps g) (hB : ClosedFormContract B)
    (v : (associatedOperator B (formResolvents B hB)).domain) :
    ⟪(associatedOperator B (formResolvents B hB)) v, v.val⟫_ℝ ≥ 0 := by
  let A := associatedOperator B (formResolvents B hB)
  obtain ⟨u, hx, he⟩ := (associatedOperator_mem_graph_iff B hB _ _).mp (A.mem_graph v)
  rw [← hx, ← he]
  exact hB.2.2.2.2.2.2.2.2.1 u

omit [I.Boundaryless] in
/-- The operator produced from the shift-one graph is the unique physical weak realization. -/
theorem physicalOperatorContract (B : CoreMaps g) (hB : ClosedFormContract B) :
    OperatorContract B (formResolvents B hB) (associatedOperator B (formResolvents B hB)) := by
  let A := associatedOperator B (formResolvents B hB)
  have hA := associatedOperator_selfAdjoint B hB
  refine ⟨rfl, associatedOperator_graph B hB, associatedOperator_dense B hB, hA, hA.isClosed,
    associatedOperator_nonneg B hB, associatedOperator_mem_graph_iff B hB,
    associatedOperator_weak B hB, ?_, ?_⟩
  · intro x
    rw [LinearPMap.mem_domain_iff]
    exact exists_congr fun z => associatedOperator_weak B hB x z
  · intro A' h
    apply LinearPMap.eq_of_eq_graph
    ext ⟨x, z⟩
    exact (h x z).trans (associatedOperator_weak B hB x z).symm

omit [I.Boundaryless] in
private theorem formResolvents_sub (B : CoreMaps g) (hB : ClosedFormContract B)
    (shift other : PositiveShift) (f : CovectorL2 g) :
    formResolvents B hB shift f - formResolvents B hB other f =
      formResolvents B hB shift (((other : ℝ) - (shift : ℝ)) •
        resolvent B (formResolvents B hB) other f) := by
  let W := formResolvents B hB
  apply (formResolvents_spec B hB).2.2
  intro v
  have h : shiftedPair B shift (W shift f) v = ⟪f, realize B v⟫_ℝ :=
    (formResolvents_spec B hB).2.1 shift f v
  have h' : shiftedPair B other (W other f) v = ⟪f, realize B v⟫_ℝ :=
    (formResolvents_spec B hB).2.1 other f v
  rw [shiftedPair_apply] at h h'
  rw [shiftedPair_apply]
  rw [(energy B).map_sub, (realize B).map_sub]
  simp only [sub_apply, inner_sub_left, real_inner_smul_left]
  change energy B (W shift f) v - energy B (W other f) v +
    (shift : ℝ) * (⟪realize B (W shift f), realize B v⟫_ℝ -
      ⟪realize B (W other f), realize B v⟫_ℝ) =
    ((other : ℝ) - (shift : ℝ)) * ⟪realize B (W other f), realize B v⟫_ℝ
  nlinarith

omit [I.Boundaryless] in
/-- All positive shifts solve the variational equation and invert the same physical operator. -/
theorem physicalResolventContract (B : CoreMaps g) (hB : ClosedFormContract B) :
    ResolventContract B (formResolvents B hB) (associatedOperator B (formResolvents B hB)) := by
  refine ⟨formResolvents_spec B hB, ?_, associatedOperator_shift_mem B hB,
    associatedOperator_shift_inverse B hB, ?_⟩
  · intro shift
    have h := resolvent_positive B hB shift
    exact ⟨h.isSelfAdjoint, h.inner_nonneg_left, resolvent_opNorm_le B hB shift,
      resolvent_injective B hB shift, resolvent_denseRange B hB shift⟩
  · intro shift other
    apply ContinuousLinearMap.ext
    intro f
    have h := congrArg (realize B) (formResolvents_sub B hB shift other f)
    simpa only [map_sub, map_smul, resolvent, ContinuousLinearMap.comp_apply,
      sub_apply, smul_apply] using h

private theorem physicalCompact (B : CoreMaps g)
    (hclosed : ClosedFormContract B) (hgreen : NativeGreen B) :
    PhysicalCompactIdentification B (associatedOperator B (formResolvents B hclosed)) := by
  intro α
  obtain ⟨γ, hγ, hpair⟩ := hgreen α
  refine ⟨γ, hγ,(associatedOperator_weak B hclosed _ _).mpr ?_, fun β => ?_⟩
  · exact ⟨coreInclusion B α,(hclosed.2.2.2.2.2.1 α).1, fun β => (hpair β).1⟩
  · obtain ⟨hd, hh, he⟩ := (physicalMinimalHodgeForm g).1.2 α β
    change Integrable (derivativePair g α.val β.val) (riemannianVolumeMeasure I M g) at hd
    simpa only [hγ] using And.intro hd (And.intro hh he)

private def oneShift : PositiveShift := ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩

private theorem shiftScalar_identity (shift : PositiveShift) :
    ((1 : C(SpectralInterval, ℝ)) + ((shift : ℝ) - 1) • spectralCoordinate) *
      PhysicalHodgeHeatScalars.resolventScalar shift shift.property = spectralCoordinate := by
  ext x
  change (1 + ((shift : ℝ) - 1) * (x : ℝ)) *
    ((x : ℝ) / (1 + ((shift : ℝ) - 1) * (x : ℝ))) = (x : ℝ)
  have hs : 0 < (shift : ℝ) := shift.property
  have hx : 0 ≤ (x : ℝ) := x.property.1
  have hx' : (x : ℝ) ≤ 1 := x.property.2
  have h : 0 < 1 + ((shift : ℝ) - 1) * (x : ℝ) := by
    by_cases h : (shift : ℝ) ≤ 1
    · linarith [mul_le_mul_of_nonpos_left hx' (sub_nonpos.mpr h)]
    · linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hx]
  field_simp

omit [I.Boundaryless] in
private theorem calculus_resolvent (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (shift : PositiveShift) :
    Φ (PhysicalHodgeHeatScalars.resolventScalar shift shift.property) =
      resolvent B (formResolvents B hc) shift := by
  let W := formResolvents B hc
  let R := resolvent B W oneShift
  let L : CovectorL2 g →L[ℝ] CovectorL2 g := 1 + ((shift : ℝ) - 1) • R
  let r := PhysicalHodgeHeatScalars.resolventScalar shift shift.property
  have h : L * Φ r = R := by
    have h := congrArg Φ (shiftScalar_identity shift)
    simpa only [map_mul, map_add, map_one, map_smul, hΦ.1, L, R, r] using h
  have hL (f : CovectorL2 g) :
      resolvent B W shift (L f) = R f := by
    have hpair := associatedOperator_shift_mem B hc oneShift f
    let A := associatedOperator B W
    let u : A.domain := ⟨R f, LinearPMap.mem_domain_of_mem_graph hpair⟩
    have hu : A u = f - (1 : ℝ) • R f := A.mem_graph_snd_inj (A.mem_graph u) hpair rfl
    have hinv := associatedOperator_shift_inverse B hc shift u
    change resolvent B W shift ((shift : ℝ) • R f + A u) = R f at hinv
    rw [hu, one_smul] at hinv
    convert hinv using 2
    change f + ((shift : ℝ) - 1) • R f = (shift : ℝ) • R f + (f - R f)
    rw [sub_smul, one_smul]
    abel
  apply ContinuousLinearMap.ext
  intro f
  have hcomm : Commute (Φ spectralCoordinate) (Φ r) := (Commute.all spectralCoordinate r).map Φ
  have hRcomm : R.comp (Φ r) = (Φ r).comp R := by
    have h' := hcomm.eq
    rw [hΦ.1] at h'
    exact h'
  have hLR : L.comp (Φ r) = (Φ r).comp L := by
    ext x
    simp only [L, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      one_apply_eq_self, map_add, map_smul]
    rw [show R (Φ r x) = Φ r (R x) from
      congrArg (fun T : CovectorL2 g →L[ℝ] CovectorL2 g => T x) hRcomm]
  have hright (y : CovectorL2 g) : (Φ r) (L y) = R y :=
    (congrArg (fun T : CovectorL2 g →L[ℝ] CovectorL2 g => T y) hLR).symm.trans
      (congrArg (fun T : CovectorL2 g →L[ℝ] CovectorL2 g => T y) h)
  have ht (y : CovectorL2 g) :
      L (y + (1 - (shift : ℝ)) • resolvent B W shift y) = y := by
    let A := associatedOperator B W
    let x := resolvent B W shift y
    have hpair := associatedOperator_shift_mem B hc shift y
    let u : A.domain := ⟨x, LinearPMap.mem_domain_of_mem_graph hpair⟩
    have hu : A u = y - (shift : ℝ) • x := A.mem_graph_snd_inj (A.mem_graph u) hpair rfl
    have hinv := associatedOperator_shift_inverse B hc oneShift u
    change R ((1 : ℝ) • x + A u) = x at hinv
    rw [hu, one_smul] at hinv
    have hy : y + (1 - (shift : ℝ)) • x = x + (y - (shift : ℝ) • x) := by
      rw [sub_smul, one_smul]
      abel
    change L (y + (1 - (shift : ℝ)) • x) = y
    simp only [L, add_apply, smul_apply, one_apply_eq_self]
    rw [show R (y + (1 - (shift : ℝ)) • x) = x from hy ▸ hinv]
    rw [sub_smul, sub_smul, one_smul]
    abel
  let y := f + (1 - (shift : ℝ)) • resolvent B W shift f
  exact (ht f) ▸ ((hright y).trans (hL y).symm)

private def graphLiftScalar (t : ℝ) (ht : 0 < t) : C(SpectralInterval, ℝ) :=
  PhysicalHodgeHeatScalars.weightedHeat 0 t ht + PhysicalHodgeHeatScalars.weightedHeat 1 t ht

private def heatLift (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (t : ℝ) : CovectorL2 g →L[ℝ] graphDomain B :=
  if ht : 0 < t then (formResolvents B hc oneShift).comp (Φ (graphLiftScalar t ht)) else 0

omit [I.Boundaryless] in
private theorem heatLift_eval (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f : CovectorL2 g) {t : ℝ} (ht : 0 < t) :
    realize B (heatLift B hc Φ t f) = heatMap Φ t f := by
  have key := congrArg Φ (PhysicalHodgeHeatScalars.coord_mul_lift t ht)
  change Φ (spectralCoordinate * graphLiftScalar t ht) =
    Φ (PhysicalHodgeHeatScalars.heatScalar t ht) at key
  rw [map_mul, hΦ.1] at key
  rw [heatLift, dite_eq_left ht, heatMap, dite_eq_left ht]
  exact congrArg (fun R : CovectorL2 g →L[ℝ] CovectorL2 g => R f) key

omit [I.Boundaryless] in
private theorem heatGraph_mem (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f : CovectorL2 g) {t : ℝ} (ht : 0 < t) :
    (heatMap Φ t f, Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht) f) ∈
      (associatedOperator B (formResolvents B hc)).graph := by
  have h := associatedOperator_shift_mem B hc oneShift (Φ (graphLiftScalar t ht) f)
  change (realize B ((formResolvents B hc oneShift) (Φ (graphLiftScalar t ht) f)),
    Φ (graphLiftScalar t ht) f - (1 : ℝ) •
      realize B ((formResolvents B hc oneShift) (Φ (graphLiftScalar t ht) f))) ∈ _ at h
  rw [← show heatLift B hc Φ t f =
    (formResolvents B hc oneShift) (Φ (graphLiftScalar t ht) f) from
      congrArg (fun W : CovectorL2 g →L[ℝ] graphDomain B => W f) (dite_eq_left ht),
      heatLift_eval B hc Φ hΦ f ht, one_smul] at h
  have he : Φ (graphLiftScalar t ht) f - heatMap Φ t f =
      Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht) f := by
    rw [graphLiftScalar, map_add, add_apply, PhysicalHodgeHeatScalars.weightedHeat_zero,
      heatMap, dite_eq_left ht, add_sub_cancel_left]
  rwa [he] at h

omit [I.Boundaryless] in
private theorem heatLift_continuous (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ) (f : CovectorL2 g) :
    ContinuousOn (fun t => heatLift B hc Φ t f) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let W := formResolvents B hc oneShift
  let F := calculusCLM Φ hΦ
  let L := ContinuousLinearMap.apply ℝ (CovectorL2 g) f
  have hscalar : Continuous fun t : Ioi (0:ℝ) => graphLiftScalar t t.property :=
    (PhysicalHodgeHeatScalars.weightedHeat_time_continuous 0).add
      (PhysicalHodgeHeatScalars.weightedHeat_time_continuous 1)
  apply (W.continuous.comp ((L.comp F).continuous.comp hscalar)).congr
  intro t
  change _ = heatLift B hc Φ t f
  rw [heatLift, dite_eq_left (show 0 < (t : ℝ) from t.property)]
  rfl

omit [I.Boundaryless] in
private theorem heat_natural_solution (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ) (f : CovectorL2 g) :
    IsPhysicalHeatSolution (associatedOperator B (formResolvents B hc)) f
      (fun t => heatMap Φ t f) := by
  let S := heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ
  refine ⟨?_, S.continuousOn_apply f, fun t ht => ?_⟩
  · simp [heatMap]
  · let A := associatedOperator B (formResolvents B hc)
    have h := heatGraph_mem B hc Φ hΦ f ht
    let d : A.domain := ⟨heatMap Φ t f, LinearPMap.mem_domain_of_mem_graph h⟩
    have hv : A d = Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht) f :=
      A.mem_graph_snd_inj (A.mem_graph d) h rfl
    refine ⟨d, rfl,?_⟩
    rw [hv]
    exact heatMap_hasDerivAt Φ hΦ f ht

omit [I.Boundaryless] in
private theorem heatGraph_deriv_identity (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f h : CovectorL2 g) {t : ℝ} (ht : 0 < t)
    (hgraph : (f, h) ∈ (associatedOperator B (formResolvents B hc)).graph) :
    Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht) f = heatMap Φ t h := by
  let A := associatedOperator B (formResolvents B hc)
  let R := resolvent B (formResolvents B hc) oneShift
  obtain ⟨d, hd, hd'⟩ := A.mem_graph_iff.mp hgraph
  have hf : R (f+h) = f := by
    have k := associatedOperator_shift_inverse B hc oneShift d
    change R ((1:ℝ) • d.val + A d) = d.val at k
    rwa [one_smul, hd, hd'] at k
  let F := PhysicalHodgeHeatScalars.weightedHeat 1 t ht
  let G := PhysicalHodgeHeatScalars.heatScalar t ht
  have hk : F * spectralCoordinate = G * (1 - spectralCoordinate) := by
    ext x
    change PhysicalHodgeHeatScalars.weightedHeat 1 t ht x * (x : ℝ) =
      PhysicalHodgeHeatScalars.heatScalar t ht x * (1 - (x : ℝ))
    -- The underlying scalar equality follows from the already checked lift identity.
    have he := congrArg (fun p : C(SpectralInterval, ℝ) => p x)
      (PhysicalHodgeHeatScalars.coord_mul_lift t ht)
    change (x : ℝ) * (PhysicalHodgeHeatScalars.weightedHeat 0 t ht x +
      PhysicalHodgeHeatScalars.weightedHeat 1 t ht x) =
      PhysicalHodgeHeatScalars.heatScalar t ht x at he
    rw [PhysicalHodgeHeatScalars.weightedHeat_zero] at he
    nlinarith
  have hl := congrArg (fun Q : C(SpectralInterval, ℝ) => Φ Q (f+h)) hk
  simp only [map_mul, map_sub, map_one, hΦ.1, mul_apply_eq_comp, sub_apply, one_apply_eq_self] at hl
  rw [← (Φ G).map_sub] at hl
  change Φ F (R (f+h)) = Φ G ((f+h) - R (f+h)) at hl
  rw [hf, show f + h - f = h by abel] at hl
  rw [heatMap, dite_eq_left ht]
  exact hl

omit [I.Boundaryless] in
private theorem heat_deriv_on_graph (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f h : CovectorL2 g) (hgraph : (f, h) ∈ (associatedOperator B (formResolvents B hc)).graph)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s => heatMap Φ s f) (-heatMap Φ t h) t := by
  rw [← heatGraph_deriv_identity B hc Φ hΦ f h ht hgraph]
  exact heatMap_hasDerivAt Φ hΦ f ht

omit [I.Boundaryless] in
private theorem heat_rightGenerator (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f h : CovectorL2 g) :
    HasDerivWithinAt (fun t => heatMap Φ t f) (-h) (Ici 0) 0 ↔
      (f, h) ∈ (associatedOperator B (formResolvents B hc)).graph := by
  let A := associatedOperator B (formResolvents B hc)
  let S := heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ
  have forward (x z : CovectorL2 g) (hx : (x, z) ∈ A.graph) :
      HasDerivWithinAt (fun t => heatMap Φ t x) (-z) (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    · exact fun t ht => (heatMap_hasDerivAt Φ hΦ x ht).differentiableAt.differentiableWithinAt
    · exact (S.continuousOn_apply x _ (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    · have hlim := (heatMap_trace _ _ (resolvent_denseRange B hc oneShift) Φ hΦ z).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      apply hlim.neg.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (heat_deriv_on_graph B hc Φ hΦ x z hx ht).deriv.symm
  refine ⟨fun hd => ?_, forward f h⟩
  have hA := associatedOperator_selfAdjoint B hc
  rw [← (LinearPMap.isSelfAdjoint_def.mp hA),
    LinearPMap.adjoint_graph_eq_graph_adjoint (associatedOperator_dense B hc)]
  rw [Submodule.mem_adjoint_iff]
  intro x z hgraph
  have h1 := hd.inner ℝ (hasDerivWithinAt_const (s := Ici 0) 0 x)
  have h2 := (hasDerivWithinAt_const (s := Ici 0) 0 f).inner ℝ (forward x z hgraph)
  have he : Set.EqOn (fun t => ⟪heatMap Φ t f, x⟫_ℝ) (fun t => ⟪f, heatMap Φ t x⟫_ℝ) (Ici 0) := by
    intro t ht
    change ⟪heatMap Φ t f, x⟫_ℝ = ⟪f, heatMap Φ t x⟫_ℝ
    by_cases hpos : 0 < t
    · simp only [heatMap, dite_eq_left hpos]
      exact (hΦ.2.2.1 _).isSymmetric f x
    · simp [heatMap, hpos]
  have h2' := h2.congr he (he (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))
  have huniq := uniqueDiffWithinAt_Ici (0 : ℝ)
  have hu := (HasDerivWithinAt.derivWithin h1 huniq).symm.trans
    (HasDerivWithinAt.derivWithin h2' huniq)
  have hu' : -⟪h, x⟫_ℝ = -⟪f, z⟫_ℝ := by
    simpa only [inner_neg_left, inner_neg_right, inner_zero_left, inner_zero_right,
      zero_add, add_zero] using hu
  change ⟪z, f⟫_ℝ - ⟪x, h⟫_ℝ = 0
  rw [sub_eq_zero, real_inner_comm f z, real_inner_comm h x]
  exact (neg_inj.mp hu').symm

omit [I.Boundaryless] in
private theorem heatEnergy_pairing (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f : CovectorL2 g) {t : ℝ} (ht : 0 < t) :
    energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f) =
      ⟪Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht) f, heatMap Φ t f⟫_ℝ := by
  obtain ⟨u, hu, he⟩ := (associatedOperator_mem_graph_iff B hc _ _).mp
    (heatGraph_mem B hc Φ hΦ f ht)
  have hu' : u = heatLift B hc Φ t f := hc.2.2.1 (hu.trans (heatLift_eval B hc Φ hΦ f ht).symm)
  rw [hu'] at he
  rw [he, heatLift_eval B hc Φ hΦ f ht]

omit [I.Boundaryless] in
private theorem heat_norm_energy (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f : CovectorL2 g) (T : ℝ) (hT : 0 ≤ T) :
    let e : ℝ → ℝ := fun t =>
      if 0 < t then energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f) else 0
    IntervalIntegrable e volume 0 T ∧
      ‖heatMap Φ T f‖ ^ 2 + 2 * (∫ t in 0..T, e t) = ‖f‖ ^ 2 := by
  intro e
  let S := heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ
  let G : ℝ → ℝ := fun t => -(‖heatMap Φ t f‖ ^ 2) / 2
  have hcont : ContinuousOn G (Icc 0 T) :=
    (((S.continuousOn_apply f).norm.pow 2).neg.div_const 2).mono Icc_subset_Ici_self
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt G (e t) t := by
    intro t ht
    have h := (heatMap_hasDerivAt Φ hΦ f ht.1).norm_sq
    have h' := h.neg.div_const (2:ℝ)
    unfold G at h' ⊢
    convert h' using 1
    change (if 0 < t then energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f) else 0) = _
    rw [ite_eq_left ht.1, heatEnergy_pairing B hc Φ hΦ f ht.1, inner_neg_right,
      real_inner_comm (Φ (PhysicalHodgeHeatScalars.weightedHeat 1 t ht.1) f)]
    ring
  have hi : IntervalIntegrable e volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    apply intervalIntegral.integrableOn_deriv_of_nonneg hcont hd
    intro t ht
    change 0 ≤ if 0 < t then energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f) else 0
    rw [ite_eq_left ht.1]
    exact hc.2.2.2.2.2.2.2.2.1 _
  refine ⟨hi,?_⟩
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hd hi
  change (∫ t in 0..T, e t) = -(‖heatMap Φ T f‖ ^ 2) / 2 -
    -(‖heatMap Φ 0 f‖ ^ 2) / 2 at k
  have hzero : heatMap Φ 0 f = f := by simp [heatMap]
  rw [hzero] at k
  linarith

omit [I.Boundaryless] in
private theorem strong_solution_unique (B : CoreMaps g) (hc : ClosedFormContract B)
    (f : CovectorL2 g) {w v : ℝ → CovectorL2 g}
    (hw : IsPhysicalHeatSolution (associatedOperator B (formResolvents B hc)) f w)
    (hv : IsPhysicalHeatSolution (associatedOperator B (formResolvents B hc)) f v) :
    Set.EqOn w v (Ici 0) := by
  let A := associatedOperator B (formResolvents B hc)
  let P : ℝ → ℝ := fun t => ‖w t - v t‖ ^ 2
  have hcont : ContinuousOn P (Ici 0) := ((hw.2.1.sub hv.2.1).norm.pow 2)
  have hmono : AntitoneOn P (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      intro t ht
      obtain ⟨x, _, hx⟩ := hw.2.2 t ht
      obtain ⟨y, _, hy⟩ := hv.2.2 t ht
      exact ((hx.sub hy).norm_sq).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨x, hx, hx'⟩ := hw.2.2 t ht
      obtain ⟨y, hy, hy'⟩ := hv.2.2 t ht
      have hd := ((hx'.sub hy').norm_sq).deriv
      change deriv P t = _ at hd
      rw [hd]
      change 2 * ⟪w t - v t, -A x - -A y⟫_ℝ ≤ 0
      rw [← hx, ← hy, show -A x - -A y = -(A x - A y) by abel,
        inner_neg_right, real_inner_comm (A x - A y) (x.val - y.val)]
      have h := associatedOperator_nonneg B hc (x-y)
      change 0 ≤ ⟪A (x-y), (x-y).val⟫_ℝ at h
      rw [A.map_sub, Submodule.coe_sub] at h
      linarith
  have h0 : P 0 = 0 := by simp [P, hw.1, hv.1]
  intro t ht
  have h := hmono (mem_Ici.mpr le_rfl) ht (mem_Ici.mp ht)
  rw [h0] at h
  have hz : ‖w t - v t‖ = 0 := by
    change ‖w t - v t‖ ^ 2 ≤ 0 at h
    nlinarith [sq_nonneg ‖w t - v t‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

omit [I.Boundaryless] in
private theorem heatEnergy_antitone (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f : CovectorL2 g) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    energy B (heatLift B hc Φ s f) (heatLift B hc Φ s f) ≤
      energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f) := by
  let h (r : ℝ) (hr : 0 < r) := PhysicalHodgeHeatScalars.heatScalar r hr
  let k (r : ℝ) (hr : 0 < r) := PhysicalHodgeHeatScalars.weightedHeat 1 r hr
  have hs := ht.trans_le hts
  have he (r : ℝ) (hr : 0 < r) :
      energy B (heatLift B hc Φ r f) (heatLift B hc Φ r f) = ⟪Φ (h r hr * k r hr) f, f⟫_ℝ := by
    rw [heatEnergy_pairing B hc Φ hΦ f hr, heatMap, dite_eq_left hr, map_mul, mul_apply_eq_comp]
    exact ((hΦ.2.2.1 (h r hr)).isSymmetric _ _).symm
  rw [he s hs, he t ht]
  have hp := (hΦ.2.2.2 (h t ht * k t ht - h s hs * k s hs)
    (fun x => sub_nonneg.mpr
      (PhysicalHodgeHeatScalars.energy_multiplier_antitone ht hts x))).inner_nonneg_left f
  rw [map_sub, sub_apply, inner_sub_left] at hp
  exact sub_nonneg.mp hp

omit [I.Boundaryless] in
private theorem heatEnergy_decay (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (f : CovectorL2 g) {t : ℝ} (ht : 0 < t) :
    2 * t * energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f) ≤ ‖f‖ ^ 2 := by
  obtain ⟨hi, he⟩ := heat_norm_energy B hc Φ hΦ f t ht.le
  let c := energy B (heatLift B hc Φ t f) (heatLift B hc Φ t f)
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    (intervalIntegrable_const (c := c)) hi (fun r hr => by
      simp only [ite_eq_left hr.1]
      exact heatEnergy_antitone B hc Φ hΦ f hr.1 hr.2.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  change 2 * t * c ≤ _
  linarith [sq_nonneg ‖heatMap Φ t f‖]

omit [I.Boundaryless] in
private theorem heat_laplace (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (shift : PositiveShift) (f : CovectorL2 g) :
    IntegrableOn (fun t : ℝ => Real.exp (-(shift : ℝ) * t) • heatMap Φ t f) (Ici 0) ∧
    (∫ t in Ici 0, Real.exp (-(shift : ℝ) * t) • heatMap Φ t f) =
      resolvent B (formResolvents B hc) shift f := by
  let rate : ℝ := shift
  let S := heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ
  let x := resolvent B (formResolvents B hc) shift f
  let h := f - rate • x
  let a : ℝ → ℝ := fun t => Real.exp (-rate*t)
  let G : ℝ → CovectorL2 g := fun t => a t • heatMap Φ t x
  let F : ℝ → CovectorL2 g := fun t => a t • heatMap Φ t f
  have hgraph : (x, h) ∈ (associatedOperator B (formResolvents B hc)).graph :=
    associatedOperator_shift_mem B hc shift f
  have ha t : HasDerivAt a (a t * -rate) t := by
    simpa only [a, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-rate)).exp
  have hd : ∀ t ∈ Ioi 0, HasDerivAt G (-(F t)) t := by
    intro t ht
    have k := (ha t).smul (heat_deriv_on_graph B hc Φ hΦ x h hgraph ht)
    convert k using 1
    change -(a t • heatMap Φ t f) =
      a t • -heatMap Φ t h + (a t * -rate) • heatMap Φ t x
    simp only [h, map_sub, map_smul, smul_sub, smul_neg, neg_sub, neg_smul, mul_smul]
    abel
  have hcont (v : CovectorL2 g) : ContinuousOn (fun t => a t • heatMap Φ t v) (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (S.continuousOn_apply v)
  have norm_bound (t : ℝ) (v : CovectorL2 g) :
      ‖a t • heatMap Φ t v‖ ≤ a t * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (heatMap_contract Φ hΦ t v) (Real.exp_pos _).le
  have hF : IntegrableOn F (Ioi 0) := by
    have haI := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr shift.property) 0).mul_const ‖f‖
    refine haI.mono (((hcont f).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with t _
    change ‖F t‖ ≤ ‖a t * ‖f‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact norm_bound t f
  have hlim : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun t => norm_bound t x)
    have ha₀ : Tendsto a atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr shift.property))
    simpa only [zero_mul] using ha₀.mul_const ‖x‖
  have k := integral_Ioi_of_hasDerivAt_of_tendsto
    (hcont x 0 (mem_Ici.mpr le_rfl)) hd hF.neg hlim
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hF, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  change (∫ t in Ioi 0, F t) = x
  simp only [integral_neg, zero_sub, neg_inj] at k
  have hzero : G 0 = x := by simp [G, a, heatMap]
  exact k.trans hzero

omit [I.Boundaryless] in
private theorem calculus_euler (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (t : PositiveShift) (n : ℕ) :
    Φ (PhysicalHodgeHeatScalars.eulerScalar t t.property n) =
      eulerStep B (formResolvents B hc) t n := by
  let shift : PositiveShift := ⟨((n : ℝ) + 1) / (t : ℝ),
    div_pos (by positivity) (show 0 < (t : ℝ) from t.property)⟩
  change Φ ((shift : ℝ) • PhysicalHodgeHeatScalars.resolventScalar shift shift.property) =
    (shift : ℝ) • resolvent B (formResolvents B hc) shift
  rw [map_smul, calculus_resolvent B hc Φ hΦ shift]

omit [I.Boundaryless] in
private theorem heat_euler (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ)
    (t : PositiveShift) (f : CovectorL2 g) :
    Tendsto (fun n : ℕ => ((eulerStep B (formResolvents B hc) t n) ^ (n + 1)) f)
      atTop (𝓝 (heatMap Φ t f)) := by
  have h := PhysicalHodgeHeatScalars.eulerScalar_tendsto t.property
  have h' := ((ContinuousLinearMap.apply ℝ (CovectorL2 g) f).continuous.comp
    (calculusCLM Φ hΦ).continuous).continuousAt.tendsto.comp h
  change Tendsto (fun n : ℕ => Φ ((PhysicalHodgeHeatScalars.eulerScalar t t.property n) ^ (n+1)) f)
    atTop (𝓝 (Φ (PhysicalHodgeHeatScalars.heatScalar t t.property) f)) at h'
  have ht : 0 < (t : ℝ) := t.property
  simpa only [map_pow, calculus_euler B hc Φ hΦ, heatMap, dite_eq_left ht] using h'

omit [I.Boundaryless] in
private theorem form_physicalCalculus (B : CoreMaps g) (hc : ClosedFormContract B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ) :
    PhysicalCalculus B (formResolvents B hc)
      (heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ) (heatLift B hc Φ) := by
  refine ⟨Φ, hΦ,?_,?_,?_⟩
  · intro shift
    exact ⟨PhysicalHodgeHeatScalars.resolventScalar shift shift.property,
      fun _ => rfl, calculus_resolvent B hc Φ hΦ shift⟩
  · intro t n
    let e := PhysicalHodgeHeatScalars.eulerScalar t t.property n
    have h := calculus_euler B hc Φ hΦ t n
    exact ⟨e, fun x => by dsimp [e, PhysicalHodgeHeatScalars.eulerScalar,
      PhysicalHodgeHeatScalars.resolventScalar]; exact (mul_div_assoc _ _ _).symm, h,
      (map_pow Φ e (n+1)).trans (congrArg (· ^ (n+1)) h)⟩
  · intro t
    let h := PhysicalHodgeHeatScalars.heatScalar t t.property
    let k := graphLiftScalar t t.property
    refine ⟨h, k, PhysicalHodgeHeatScalars.heatScalar_apply t t.property,?_,?_,?_,?_⟩
    · change PhysicalHodgeHeatScalars.weightedExp 0 t 0 +
        PhysicalHodgeHeatScalars.weightedExp 1 t 0 = 0
      simp [PhysicalHodgeHeatScalars.weightedExp]
    · exact PhysicalHodgeHeatScalars.coord_mul_lift t t.property
    · change Φ h = heatMap Φ t
      rw [heatMap, dite_eq_left (show 0 < (t : ℝ) from t.property)]
    · change (formResolvents B hc oneShift).comp (Φ k) = heatLift B hc Φ t
      rw [heatLift, dite_eq_left (show 0 < (t : ℝ) from t.property)]

private theorem form_heatContract (B : CoreMaps g) (hc : ClosedFormContract B)
    (hg : NativeGreen B)
    (Φ : C(SpectralInterval, ℝ) →ₐ[ℝ] (CovectorL2 g →L[ℝ] CovectorL2 g))
    (hΦ : RealCalculus (resolvent B (formResolvents B hc) oneShift) Φ) :
    HeatContract B (formResolvents B hc) (associatedOperator B (formResolvents B hc))
      (heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ) (heatLift B hc Φ) := by
  refine ⟨heat_euler B hc Φ hΦ, fun t f _ => heatMap_contract Φ hΦ t f,?_,
    heatMap_trace _ _ (resolvent_denseRange B hc oneShift) Φ hΦ, heat_rightGenerator B hc Φ hΦ,
    heatLift_continuous B hc Φ hΦ, fun f t ht s hts => heatEnergy_antitone B hc Φ hΦ f ht hts,
    fun f t ht => heatEnergy_decay B hc Φ hΦ f ht, heat_laplace B hc Φ hΦ,?_⟩
  · intro t _
    change IsSelfAdjoint (heatMap Φ t)
    by_cases ht : 0 < t
    · rw [heatMap, dite_eq_left ht]
      exact hΦ.2.2.1 _
    · rw [heatMap, dite_eq_right ht]
      simp [IsSelfAdjoint]
  · refine ⟨associatedOperator_weak B hc, physicalCompact B hc hg,
      heat_natural_solution B hc Φ hΦ, heatLift_eval B hc Φ hΦ,
      heat_norm_energy B hc Φ hΦ,?_⟩
    intro f w hw
    exact strong_solution_unique B hc f hw (heat_natural_solution B hc Φ hΦ f)

/-- Realize the same supplied physical form using its positive unit-shift resolvent. -/
theorem physicalNativeContractWithCalculus (B : CoreMaps g) (_hB : CoreMapIdentities B)
    (hc : ClosedFormContract B) (hg : NativeGreen B) : NativeContractWithCalculus B := by
  let R := resolvent B (formResolvents B hc) oneShift
  have hR : R.IsPositive := resolvent_positive B hc oneShift
  have hn : ‖R‖ ≤ 1 := by
    have h := resolvent_opNorm_le B hc oneShift
    simpa only [R, oneShift, inv_one] using h
  obtain ⟨Φ, hΦ⟩ := realCalculusExistence R hR hn
  exact ⟨formResolvents B hc, associatedOperator B (formResolvents B hc),
    heatSemigroup (resolvent_denseRange B hc oneShift) Φ hΦ, heatLift B hc Φ,
    physicalOperatorContract B hc, physicalResolventContract B hc,
    form_heatContract B hc hg Φ hΦ, form_physicalCalculus B hc Φ hΦ⟩

/-- The same witnesses discharge the originally proposed native realization. -/
theorem physicalNativeContract (B : CoreMaps g) (hB : CoreMapIdentities B)
    (hc : ClosedFormContract B) (hg : NativeGreen B) : NativeContract B := by
  obtain ⟨W, A, S, U, ho, hr, hh, _⟩ := physicalNativeContractWithCalculus B hB hc hg
  exact ⟨W, A, S, U, ho, hr, hh⟩

/-- The universal and minimal-form realizations have the exact same calculus laws. -/
theorem physicalMinimalHodgeRealizationWithCalculus (g : SmoothRiemannianMetric I M) :
    WholeContractWithCalculus g := by
  refine ⟨physicalNativeContractWithCalculus, fun h => ?_⟩
  obtain ⟨B, hB, hclose, hc, hg⟩ := h.2
  exact ⟨B, hB, hclose, hc, hg, physicalNativeContractWithCalculus B hB hc hg⟩

/-- The physical minimal Hodge form has the approved operator and heat realization. -/
theorem physicalMinimalHodgeRealization (g : SmoothRiemannianMetric I M) : WholeContract g := by
  refine ⟨physicalNativeContract, fun h => ?_⟩
  obtain ⟨B, hB, hclose, hc, hg⟩ := h.2
  exact ⟨B, hB, hclose, hc, hg, physicalNativeContract B hB hc hg⟩

end Variational

end DifferentialGeometry.Geometry.Riemannian.Forms.Minimal.Realization
