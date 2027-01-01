/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2Source
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Finite physical evolution for L²-in-time scalar sources

The original Bochner L² source produces actual integrable finite forcing. Its
Duhamel trajectory is absolutely continuous and satisfies the physical equation
almost everywhere, with uniqueness in the native absolutely continuous class.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma ac_const {V : Type*} [NormedAddCommGroup V] (v : V) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => v) a b :=
  (LipschitzWith.const v).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma ac_sum {V ι : Type*} [NormedAddCommGroup V] (S : Finset ι)
    {f : ι → ℝ → V} {a b : ℝ}
    (hf : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ S, f i t) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ac_const (0 : V) a b
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using! (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma ac_primitive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {f : ℝ → V} {a b s : ℝ}
    (hf : IntervalIntegrable f volume a b) (hs : s ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in s..t, f r) a b := by
  let e := stdOrthonormalBasis ℝ V
  have hi (i : Fin (Module.finrank ℝ V)) :
      IntervalIntegrable (fun r => ⟪e i, f r⟫_ℝ) volume a b :=
    ⟨(innerSL ℝ (e i)).integrable_comp hf.1, (innerSL ℝ (e i)).integrable_comp hf.2⟩
  have hc := ac_sum Finset.univ (fun i _ =>
    ((hi i).absolutelyContinuousOnInterval_intervalIntegral hs).smul (ac_const (e i) a b))
  apply hc.congr
  intro t ht
  have hst := hf.mono_set (uIcc_subset_uIcc hs ht)
  change (∑ i, (∫ r in s..t, ⟪e i, f r⟫_ℝ) • e i) = ∫ r in s..t, f r
  have he (i : Fin (Module.finrank ℝ V)) :
      (∫ r in s..t, ⟪e i, f r⟫_ℝ) = ⟪e i, ∫ r in s..t, f r⟫_ℝ :=
    (innerSL ℝ (e i)).intervalIntegral_comp_comm hst
  simp only [he]
  exact e.sum_repr' _

private lemma ac_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : ℝ → V →L[ℝ] V} {v : ℝ → V} {a b : ℝ}
    (hF : ∀ w, AbsolutelyContinuousOnInterval (fun t => F t w) a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => F t (v t)) a b := by
  let e := stdOrthonormalBasis ℝ V
  have hc := ac_sum Finset.univ (fun i _ =>
    ((innerSL ℝ (e i)).lipschitzWith.comp_absolutelyContinuousOnInterval hv).smul (hF (e i)))
  apply hc.congr
  intro t _
  change (∑ i, ⟪e i, v t⟫_ℝ • F t (e i)) = F t (v t)
  simpa only [map_sum, map_smul] using congrArg (F t) (e.sum_repr' (v t))

private lemma operator_deriv_of_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V →L[ℝ] V} {F' : V →L[ℝ] V} {S : Set ℝ} {t : ℝ}
    (h : ∀ w, HasDerivWithinAt (fun r => F r w) (F' w) S t) :
    HasDerivWithinAt F F' S t := by
  let b := stdOrthonormalBasis ℝ V
  let T := fun i => ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b i))
  have he (L : V →L[ℝ] V) : ∑ i, T i (L (b i)) = L := by
    ext w
    simp only [sum_apply]
    change (∑ i, ⟪b i, w⟫_ℝ • L (b i)) = L w
    simpa only [map_sum, map_smul] using congrArg L (b.sum_repr' w)
  have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    (T i).hasFDerivAt.comp_hasDerivWithinAt t (h (b i)))
  simpa only [Function.comp_apply, he] using hs

private lemma ac_of_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {a b : ℝ} (hab : a ≤ b)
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

private lemma inverse_operator_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Q : ℝ → V ≃L[ℝ] V} {A : V →L[ℝ] V} {S : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun r => (Q r).toContinuousLinearMap)
      ((-A).comp (Q t).toContinuousLinearMap) S t) :
    HasDerivWithinAt (fun r => (Q r).symm.toContinuousLinearMap)
      ((Q t).symm.toContinuousLinearMap.comp A) S t := by
  have hh := (hasFDerivAt_ringInverse (𝕜 := ℝ) (Q t).toUnit).comp_hasDerivWithinAt t hd
  have he (r : ℝ) : Ring.inverse (Q r).toContinuousLinearMap =
      (Q r).symm.toContinuousLinearMap := Ring.inverse_unit (Q r).toUnit
  simp only [Function.comp_def, he] at hh
  convert hh using 1
  ext w
  change (Q t).symm (A w) = -((Q t).symm ((-A) ((Q t) ((Q t).symm w))))
  simp only [ContinuousLinearEquiv.apply_symm_apply, neg_apply, map_neg, neg_neg]

private lemma lp_square {V α : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace α] {μ : Measure α} (F : Lp V 2 μ) :
    (∫ t, ‖F t‖^2 ∂μ) = ‖F‖^2 := by
  calc
    _ = ∫ t, ⟪F t, F t⟫_ℝ ∂μ := by simp only [real_inner_self_eq_norm_sq]
    _ = ‖F‖^2 := (L2.inner_def F F).symm.trans (real_inner_self_eq_norm_sq F)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g₀ : SmoothRiemannianMetric I M)
  {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
  (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
  (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
  (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
  (φ : Fin (Module.finrank ℝ W) → M → ℝ)
  (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i))
  (hJ : Injective (scalarCompactTrialMap g₀ φ hφ hφc))

include hg hlt hKD in
private lemma coefficient_bound : ∃ N : ℝ, 1 ≤ N ∧
    ∀ (t : Icc lo hi) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)),
      ‖scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f‖ ≤ N * ‖f‖ := by
  obtain ⟨L, B, N, hN, _, _, _, hdata, _⟩ :=
    scalarFiniteL2Source g₀ hg hlt hKD hb φ hφ hφc hJ
  have hL (t : Icc lo hi) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
      L t f = scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t f := by
    ext w
    exact ((hdata t f).2.2.2.2.2.2.1 w).2.1.trans
      (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc t f w).2.symm
  refine ⟨N, hN, fun t f => ?_⟩
  have he := (hdata t f).2.2.1
  simp only [hL] at he
  rw [← scalarFiniteL2SourceCoefficient_forcing] at he
  rw [← he]
  exact (hdata t f).2.1


private def timeCoefficient
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (r : ℝ) : W :=
  scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ (projIcc lo hi hlt.le r) (F r)

include hg hKD in
private lemma time_coefficient_memLp
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi))) :
    MemLp (timeCoefficient g₀ hlt hb φ hφ hφc hJ F) 2 (volume.restrict (Icc lo hi)) := by
  obtain ⟨N, _, hN⟩ := coefficient_bound g₀ hg hlt hKD hb φ hφ hφc hJ
  have hc := scalarFiniteL2SourceCoefficient_continuous g₀ g hb hg hKD φ hφ hφc hJ
  have hm := hc.comp_aestronglyMeasurable
      ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable F))
  exact (Lp.memLp F).of_le_mul hm (ae_of_all _ (fun r => hN _ _))

include hg hKD in
private lemma time_coefficient_integrable
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi))) :
    Integrable (timeCoefficient g₀ hlt hb φ hφ hφc hJ F) (volume.restrict (Icc lo hi)) :=
  MemLp.integrable (by norm_num) (time_coefficient_memLp g₀ hg hlt hKD hb φ hφ hφc hJ F)

include hg hKD hb in
omit [I.Boundaryless] in
private lemma physical_source_integrable
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi))) :
    let Hsrc := fun r => ∫ x, (F r x)^2
      ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r).val)
    Integrable Hsrc (volume.restrict (Icc lo hi)) ∧
      (∫ r, Hsrc r ∂volume.restrict (Icc lo hi)) ≤
        Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2 := by
  intro Hsrc
  have hm0 := (scalarL2MetricFamilyMass_continuous g₀ g hb hg hKD).comp_aestronglyMeasurable
    ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk
      ((Lp.aestronglyMeasurable F).prodMk (Lp.aestronglyMeasurable F)))
  have he (r : ℝ) : scalarL2MetricFamilyMass g₀ g hb
      (projIcc lo hi hlt.le r) (F r) (F r) = Hsrc r := by
    simpa only [Hsrc, pow_two] using
      (scalarL2MetricFamilyMass_pair g₀ g hb (projIcc lo hi hlt.le r) (F r) (F r)).2
  have hm : AEStronglyMeasurable Hsrc (volume.restrict (Icc lo hi)) :=
    hm0.congr (ae_of_all _ he)
  have hn (r : ℝ) : 0 ≤ Hsrc r := integral_nonneg fun _ => sq_nonneg _
  have hbnd (r : ℝ) : Hsrc r ≤ Real.sqrt (C ^ Module.finrank ℝ E) * ‖F r‖^2 := by
    let τ := projIcc lo hi hlt.le r
    have hv := volumeMeasure_le g₀ (g τ.val)
      (lt_of_lt_of_le zero_lt_one (hb τ.val τ.property).1)
      (fun x v => ((hb τ.val τ.property).2 x (mem_univ x) v).2)
    have hh := integral_mono_measure hv (ae_of_all _ (fun x => sq_nonneg (F r x)))
      ((Lp.memLp (F r)).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
    have hb0 : (∫ x, (F r x)^2 ∂riemannianVolumeMeasure I M g₀) = ‖F r‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using lp_square (F r)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      smul_eq_mul, hb0] using hh
  have hdom := ((Lp.memLp F).norm.integrable_sq).const_mul
    (Real.sqrt (C ^ Module.finrank ℝ E))
  have hi : Integrable Hsrc (volume.restrict (Icc lo hi)) :=
    hdom.mono' hm (ae_of_all _ (fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn r)]
      exact hbnd r))
  refine ⟨hi, (integral_mono hi hdom hbnd).trans_eq ?_⟩
  rw [integral_const_mul, lp_square]


/-- The literal finite Duhamel trajectory for the original Bochner L²-in-time source. -/
def scalarFiniteL2ForcedEvolution
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u : W) (t : ℝ) : W :=
  scalarFinitePropagator g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
      s (projIcc lo hi hlt.le t) u +
    ∫ r in s.val..t, scalarFinitePropagator g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ (projIcc lo hi hlt.le r)
      (projIcc lo hi hlt.le t) (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)

private lemma propagator_bound : ∃ R : ℝ, 0 < R ∧ ∀ s t : Icc lo hi,
    ‖(scalarFinitePropagator g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ s t).toContinuousLinearMap‖ ≤ R := by
  have hc := (scalarFinitePropagator_continuous g₀ hg hlt hKD hb
    (scalarCompactTrialMap g₀ φ hφ hφc) hJ).1
  obtain ⟨R, hR, hbnd⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  exact ⟨R, hR, fun s t => hbnd _ (mem_range_self (s, t))⟩

private lemma propagator_deriv (q : Icc lo hi) (t : ℝ) (ht : t ∈ Icc lo hi) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
    HasDerivWithinAt (fun r => (P q (projIcc lo hi hlt.le r)).toContinuousLinearMap)
      ((-scalarFiniteEvolution g₀ g hb J hJ ⟨t, ht⟩).comp
        (P q (projIcc lo hi hlt.le t)).toContinuousLinearMap) (Icc lo hi) t := by
  intro J P
  apply operator_deriv_of_apply
  intro w
  exact (scalarFinitePropagator_solution g₀ hg hlt hKD hb J hJ q w).2.2.1 t ht

private lemma propagator_ac (q : Icc lo hi) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
    AbsolutelyContinuousOnInterval
      (fun r => (P q (projIcc lo hi hlt.le r)).toContinuousLinearMap) lo hi ∧
    AbsolutelyContinuousOnInterval
      (fun r => (P (projIcc lo hi hlt.le r) q).toContinuousLinearMap) lo hi := by
  intro J P
  let A := scalarFiniteEvolution g₀ g hb J hJ
  have hA : Continuous (fun r : ℝ => A (projIcc lo hi hlt.le r)) :=
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2.comp continuous_projIcc
  have hP : Continuous (fun r : ℝ => (P q (projIcc lo hi hlt.le r)).toContinuousLinearMap) :=
    (scalarFinitePropagator_continuous g₀ hg hlt hKD hb J hJ).1.comp
      (continuous_const.prodMk (continuous_projIcc (h := hlt.le)))
  have hPi : Continuous (fun r : ℝ => (P q (projIcc lo hi hlt.le r)).symm.toContinuousLinearMap) :=
    (scalarFinitePropagator_continuous g₀ hg hlt hKD hb J hJ).2.comp
      (continuous_const.prodMk (continuous_projIcc (h := hlt.le)))
  constructor
  · apply ac_of_deriv hlt.le (f' := fun r => (-A (projIcc lo hi hlt.le r)).comp
      (P q (projIcc lo hi hlt.le r)).toContinuousLinearMap)
    · intro t ht
      simpa only [projIcc_of_mem _ ht] using
        propagator_deriv g₀ hg hlt hKD hb φ hφ hφc hJ q t ht
    · exact (hA.neg.clm_comp hP).continuousOn
  · have hac : AbsolutelyContinuousOnInterval
        (fun r => (P q (projIcc lo hi hlt.le r)).symm.toContinuousLinearMap) lo hi := by
      apply ac_of_deriv hlt.le (f' := fun r =>
        (P q (projIcc lo hi hlt.le r)).symm.toContinuousLinearMap.comp
          (A (projIcc lo hi hlt.le r)))
      · intro t ht
        have hd := inverse_operator_deriv
          (propagator_deriv g₀ hg hlt hKD hb φ hφ hφc hJ q t ht)
        simpa only [projIcc_of_mem _ ht] using hd
      · exact (hPi.clm_comp hA).continuousOn
    simpa only [P, scalarFinitePropagator_symm] using hac

private lemma kernel_integrable
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (q : Icc lo hi) :
    Integrable (fun r => scalarFinitePropagator g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ (projIcc lo hi hlt.le r) q
        (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)) (volume.restrict (Icc lo hi)) := by
  let P := scalarFinitePropagator g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
  let b := timeCoefficient g₀ hlt hb φ hφ hφc hJ F
  have hbint := time_coefficient_integrable g₀ hg hlt hKD hb φ hφ hφc hJ F
  have hc : Continuous (fun r : ℝ => (P (projIcc lo hi hlt.le r) q).toContinuousLinearMap) :=
    (scalarFinitePropagator_continuous g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ).1.comp
        ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)
  obtain ⟨R, _, hR⟩ := propagator_bound g₀ hg hlt hKD hb φ hφ hφc hJ
  have hev : Continuous (fun p : (W →L[ℝ] W) × W => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (hbint.norm.const_mul R).mono'
    (hev.comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk hbint.1))
  exact ae_of_all _ fun r => ((P (projIcc lo hi hlt.le r) q).toContinuousLinearMap.le_opNorm
    (b r)).trans (mul_le_mul_of_nonneg_right (hR _ _) (norm_nonneg _))

private lemma kernel_intervalIntegrable
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s t q : Icc lo hi) :
    IntervalIntegrable (fun r => scalarFinitePropagator g₀ hg hlt hKD hb
      (scalarCompactTrialMap g₀ φ hφ hφc) hJ (projIcc lo hi hlt.le r) q
        (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)) volume s.val t.val := by
  apply (intervalIntegrable_iff').mpr
  apply IntegrableOn.mono_set (kernel_integrable g₀ hg hlt hKD hb φ hφ hφc hJ F q)
  simpa only [uIcc_of_le hlt.le] using uIcc_subset_uIcc
    (show s.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using s.property)
    (show t.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using t.property)


private lemma duhamel_base
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s q : Icc lo hi) (u : W) (t : ℝ) (ht : t ∈ Icc lo hi) :
    let P := scalarFinitePropagator g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
    scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u t =
      P q (projIcc lo hi hlt.le t) (P s q u + ∫ r in s.val..t,
        P (projIcc lo hi hlt.le r) q (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)) := by
  intro P
  have hc (a b c : Icc lo hi) (w : W) : P b c (P a b w) = P a c w :=
    congrArg (fun L : W ≃L[ℝ] W => L w)
      (scalarFinitePropagator_trans g₀ hg hlt hKD hb
        (scalarCompactTrialMap g₀ φ hφ hφc) hJ a b c)
  change P s (projIcc lo hi hlt.le t) u + _ = P q (projIcc lo hi hlt.le t) _
  rw [map_add, hc]
  congr 1
  change _ = (P q (projIcc lo hi hlt.le t)).toContinuousLinearMap _
  rw [← (P q (projIcc lo hi hlt.le t)).toContinuousLinearMap.intervalIntegral_comp_comm
    (kernel_intervalIntegrable g₀ hg hlt hKD hb φ hφ hφc hJ F s ⟨t, ht⟩ q)]
  apply intervalIntegral.integral_congr
  intro r _
  exact (hc (projIcc lo hi hlt.le r) q (projIcc lo hi hlt.le t)
    (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)).symm

/-- The actual rough-source trajectory starts at the prescribed finite vector. -/
theorem scalarFiniteL2ForcedEvolution_initial
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u : W) :
    scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u s.val = u := by
  simp only [scalarFiniteL2ForcedEvolution, intervalIntegral.integral_same, add_zero,
    projIcc_of_mem _ s.property, scalarFinitePropagator_refl, ContinuousLinearEquiv.refl_apply]

/-- Actual integrable forcing gives absolute continuity on the entire closed time slab. -/
theorem scalarFiniteL2ForcedEvolution_absolutelyContinuous
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u : W) :
    AbsolutelyContinuousOnInterval
      (scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u) lo hi := by
  let P := scalarFinitePropagator g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
  let k := fun r => P (projIcc lo hi hlt.le r) s (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)
  have hk : IntervalIntegrable k volume lo hi :=
    kernel_intervalIntegrable g₀ hg hlt hKD hb φ hφ hφc hJ F
      ⟨lo, left_mem_Icc.mpr hlt.le⟩ ⟨hi, right_mem_Icc.mpr hlt.le⟩ s
  have hy := (ac_const u lo hi).add (ac_primitive hk
    (show s.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using s.property))
  have hp := (propagator_ac g₀ hg hlt hKD hb φ hφ hφc hJ s).1
  have hac := ac_apply (fun w =>
    (ContinuousLinearMap.apply ℝ W w).lipschitzWith.comp_absolutelyContinuousOnInterval hp) hy
  apply hac.congr
  intro t ht
  have ht' : t ∈ Icc lo hi := by simpa only [uIcc_of_le hlt.le] using ht
  have he := duhamel_base g₀ hg hlt hKD hb φ hφ hφc hJ F s s u t ht'
  change P s (projIcc lo hi hlt.le t) (u + ∫ r in s.val..t, k r) = _
  simpa only [scalarFinitePropagator_refl, ContinuousLinearEquiv.refl_apply] using he.symm


private lemma ae_interior : ∀ᵐ t ∂volume.restrict (Icc lo hi), t ∈ Ioo lo hi := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ lo by
      rw [ae_iff]; simp,
    show ∀ᵐ t : ℝ, t ≠ hi by
      rw [ae_iff]; simp] with t hl hh ht
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hl), lt_of_le_of_ne ht.2 hh⟩

/-- The rough-source trajectory has the genuine forced derivative almost everywhere in time. -/
theorem scalarFiniteL2ForcedEvolution_ae_hasDerivAt
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u : W) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let A := scalarFiniteEvolution g₀ g hb J hJ
    let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u
    ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt U
      (-(A (projIcc lo hi hlt.le t)) (U t) + scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
          (projIcc lo hi hlt.le t) (F t)) t := by
  intro J A U
  change ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt U
    (-(A (projIcc lo hi hlt.le t)) (U t) + timeCoefficient g₀ hlt hb φ hφ hφc hJ F t) t
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  let k := fun r => P (projIcc lo hi hlt.le r) s (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)
  have hk : IntervalIntegrable k volume lo hi :=
    kernel_intervalIntegrable g₀ hg hlt hKD hb φ hφ hφc hJ F
      ⟨lo, left_mem_Icc.mpr hlt.le⟩ ⟨hi, right_mem_Icc.mpr hlt.le⟩ s
  filter_upwards [ae_restrict_of_ae hk.ae_hasDerivAt_integral, ae_interior (lo := lo) (hi := hi)]
    with t hprim hti
  have ht : t ∈ Icc lo hi := ⟨hti.1.le, hti.2.le⟩
  have hs : s.val ∈ uIcc lo hi := by simpa only [uIcc_of_le hlt.le] using s.property
  have hdu := (propagator_deriv g₀ hg hlt hKD hb φ hφ hφc hJ s t ht).hasDerivAt
    (Icc_mem_nhds hti.1 hti.2)
  have hdy := (hasDerivAt_const t u).add
    (hprim (by simpa only [uIcc_of_le hlt.le] using ht) s.val hs)
  have hd := hdu.clm_apply hdy
  have he : (fun r => (P s (projIcc lo hi hlt.le r)).toContinuousLinearMap
      (u + ∫ z in s.val..r, k z)) =ᶠ[𝓝 t] U := by
    filter_upwards [Icc_mem_nhds hti.1 hti.2] with r hr
    have h := duhamel_base g₀ hg hlt hKD hb φ hφ hφc hJ F s s u r hr
    simpa only [scalarFinitePropagator_refl, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.coe_coe, P, J, k, U] using h.symm
  have hd' := hd.congr_of_eventuallyEq he.symm
  have hc : (P s (projIcc lo hi hlt.le t)).toContinuousLinearMap (k t) =
      timeCoefficient g₀ hlt hb φ hφ hφc hJ F t := by
    have h := congrArg (fun L : W ≃L[ℝ] W =>
      L (timeCoefficient g₀ hlt hb φ hφ hφc hJ F t))
      (scalarFinitePropagator_trans g₀ hg hlt hKD hb J hJ
        (projIcc lo hi hlt.le t) s (projIcc lo hi hlt.le t))
    simpa only [ContinuousLinearEquiv.trans_apply, scalarFinitePropagator_refl,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.coe_coe, P, k] using h
  have hv : (P s (projIcc lo hi hlt.le t)).toContinuousLinearMap
      (u + ∫ z in s.val..t, k z) = U t := he.self_of_nhds
  simp only [zero_add] at hd'
  change HasDerivAt U (-(A ⟨t, ht⟩)
    ((P s (projIcc lo hi hlt.le t)).toContinuousLinearMap
      (u + ∫ z in s.val..t, k z)) +
    (P s (projIcc lo hi hlt.le t)).toContinuousLinearMap (k t)) t at hd'
  rw [hv, hc] at hd'
  simpa only [projIcc_of_mem _ ht] using hd'


private lemma coefficient_pair (t : Icc lo hi)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) (w : W) :
    scalarMetricFamilyMass g₀ g hb t
      (scalarCompactTrialMap g₀ φ hφ hφc
        (scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ t f))
      (scalarCompactTrialMap g₀ φ hφ hφc w) =
        ∫ x, f x * scalarCompactTrialFunction φ w x
          ∂riemannianVolumeMeasure I M (g t.val) := by
  rw [scalarFiniteL2SourceCoefficient_forcing, scalarFiniteForcing_pair]
  exact (scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc t f w).2

/-- The original rough spatial source gives the actual physical mass-energy equation. -/
theorem scalarFiniteL2ForcedEvolution_physical
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u : W) (t : ℝ) (ht : t ∈ Icc lo hi) (w : W) :
    let J := scalarCompactTrialMap g₀ φ hφ hφc
    let A := scalarFiniteEvolution g₀ g hb J hJ
    let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u
    Integrable (fun x => F t x * scalarCompactTrialFunction φ w x)
      (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le t)
      (J (-(A (projIcc lo hi hlt.le t)) (U t) +
        scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
          (projIcc lo hi hlt.le t) (F t))) (J w) +
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le t) (J (U t)) (J w) =
        ∫ x, F t x * scalarCompactTrialFunction φ w x
          ∂riemannianVolumeMeasure I M (g t) := by
  intro J A U
  refine ⟨(scalarFiniteL2SourceLoad_pair g₀ g hb φ hφ hφc ⟨t, ht⟩ (F t) w).1, ?_⟩
  simp only [map_add, add_apply, map_neg, neg_apply, A, J,
    scalarFiniteEvolution_pair, coefficient_pair, projIcc_of_mem _ ht]
  ring

include hg hKD in
private lemma homogeneous_ac_zero (s : Icc lo hi) (d : ℝ → W)
    (hdac : AbsolutelyContinuousOnInterval d lo hi) (hds : d s.val = 0)
    (hdd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt d
      (-(scalarFiniteEvolution g₀ g hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
        (projIcc lo hi hlt.le t)) (d t)) t) : EqOn d 0 (Icc lo hi) := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let A := scalarFiniteEvolution g₀ g hb J hJ
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  let Z := fun t => P (projIcc lo hi hlt.le t) s (d t)
  have hZac : AbsolutelyContinuousOnInterval Z lo hi := by
    apply ac_apply (F := fun t => (P (projIcc lo hi hlt.le t) s).toContinuousLinearMap)
    · intro w
      exact (ContinuousLinearMap.apply ℝ W w).lipschitzWith.comp_absolutelyContinuousOnInterval
        (propagator_ac g₀ hg hlt hKD hb φ hφ hφc hJ s).2
    · exact hdac
  have hz : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt Z 0 t := by
    filter_upwards [hdd, ae_interior (lo := lo) (hi := hi)] with t hdt hti
    have ht : t ∈ Icc lo hi := ⟨hti.1.le, hti.2.le⟩
    have hpi := (inverse_operator_deriv
      (propagator_deriv g₀ hg hlt hKD hb φ hφ hφc hJ s t ht)).hasDerivAt
        (Icc_mem_nhds hti.1 hti.2)
    simp only [scalarFinitePropagator_symm] at hpi
    have hh := hpi.clm_apply hdt
    convert hh using 1
    · rfl
    · change (0 : W) = P (projIcc lo hi hlt.le t) s
        (A ⟨t, ht⟩ (d t)) + P (projIcc lo hi hlt.le t) s
          (-(A (projIcc lo hi hlt.le t)) (d t))
      simp only [projIcc_of_mem _ ht, map_neg, add_neg_cancel]
  have hz' : ∀ᵐ t : ℝ, t ∈ uIcc lo hi → HasDerivAt Z 0 t := by
    simpa only [uIcc_of_le hlt.le] using (ae_restrict_iff' measurableSet_Icc).mp hz
  obtain ⟨z, hzconst⟩ := hZac.const_of_ae_hasDerivAt_zero hz'
  have hs : s.val ∈ uIcc lo hi := by simpa only [uIcc_of_le hlt.le] using s.property
  have hzs : Z s.val = 0 := by
    simp only [Z, hds, map_zero]
  intro t ht
  have hzt : Z t = 0 := (hzconst t (by simpa only [uIcc_of_le hlt.le] using ht)).trans
    ((hzconst s.val hs).symm.trans hzs)
  have he : d t = 0 := (P (projIcc lo hi hlt.le t) s).injective
    (hzt.trans (map_zero _).symm)
  exact he


/-- Uniqueness holds in the actual absolutely continuous physical variational class. -/
theorem scalarFiniteL2ForcedEvolution_unique
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s : Icc lo hi) (u : W) (V : ℝ → W)
    (hV : AbsolutelyContinuousOnInterval V lo hi) (hVs : V s.val = u)
    (hdV : ∀ᵐ t ∂volume.restrict (Icc lo hi), ∃ v' : W, HasDerivAt V v' t ∧ ∀ w : W,
      scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le t)
        (scalarCompactTrialMap g₀ φ hφ hφc v') (scalarCompactTrialMap g₀ φ hφ hφc w) +
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le t)
        (scalarCompactTrialMap g₀ φ hφ hφc (V t)) (scalarCompactTrialMap g₀ φ hφ hφc w) =
          ∫ x, F t x * scalarCompactTrialFunction φ w x
            ∂riemannianVolumeMeasure I M (g t)) :
    EqOn V (scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u)
      (Icc lo hi) := by
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let A := scalarFiniteEvolution g₀ g hb J hJ
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  let U := scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u
  have hd : ∀ᵐ t ∂volume.restrict (Icc lo hi), HasDerivAt V
      (-(A (projIcc lo hi hlt.le t)) (V t) +
        timeCoefficient g₀ hlt hb φ hφ hφc hJ F t) t := by
    filter_upwards [hdV, ae_interior (lo := lo) (hi := hi)] with t hv hti
    have ht : t ∈ Icc lo hi := ⟨hti.1.le, hti.2.le⟩
    obtain ⟨v', hv', hp⟩ := hv
    have he : v' = -(A (projIcc lo hi hlt.le t)) (V t) +
        timeCoefficient g₀ hlt hb φ hφ hφc hJ F t := by
      apply (scalarFiniteMassEquiv g₀ g hb J hJ (projIcc lo hi hlt.le t)).injective
      change scalarFiniteMassMap g₀ g hb J (projIcc lo hi hlt.le t) v' =
        scalarFiniteMassMap g₀ g hb J (projIcc lo hi hlt.le t) _
      apply ext_inner_right ℝ
      intro w
      simp only [scalarFiniteMassMap_pair]
      simp only [map_add, add_apply, map_neg, neg_apply,
        A, J, scalarFiniteEvolution_pair, timeCoefficient, coefficient_pair,
        projIcc_of_mem _ ht]
      have hw := hp w
      simp only [projIcc_of_mem _ ht] at hw
      linarith
    simpa only [he] using hv'
  have hz := homogeneous_ac_zero g₀ hg hlt hKD hb φ hφ hφc hJ s
    (fun t => V t - U t)
    (hV.sub (scalarFiniteL2ForcedEvolution_absolutelyContinuous
      g₀ hg hlt hKD hb φ hφ hφc hJ F s u))
    (by simp only [U, hVs, scalarFiniteL2ForcedEvolution_initial, sub_self]) (by
      filter_upwards [hd, scalarFiniteL2ForcedEvolution_ae_hasDerivAt
        g₀ hg hlt hKD hb φ hφ hφc hJ F s u] with t hv hu
      have hh := hv.sub hu
      convert hh using 1
      simp only [map_sub, U, A, J, timeCoefficient]
      abel)
  intro t ht
  exact sub_eq_zero.mp (hz ht)


private lemma lp_l1_bound {V α : Type*} [NormedAddCommGroup V]
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (F : Lp V 2 μ) :
    (∫ t, ‖F t‖ ∂μ) ≤ ‖F‖ * ‖(memLp_const (p := 2) (μ := μ) (1 : ℝ)).toLp (fun _ => 1)‖ := by
  let f : Lp ℝ 2 μ := (Lp.memLp F).norm.toLp (fun t => ‖F t‖)
  let e : Lp ℝ 2 μ := (memLp_const (p := 2) (μ := μ) (1 : ℝ)).toLp (fun _ => 1)
  have he : (∫ t, ‖F t‖ ∂μ) = ⟪f, e⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp F).norm.coeFn_toLp,
      (memLp_const (p := 2) (μ := μ) (1 : ℝ)).coeFn_toLp] with t ht ht'
    change ‖F t‖ = e t * f t
    rw [ht, ht', one_mul]
  have hn : ‖f‖ = ‖F‖ := by
    change ‖(Lp.memLp F).norm.toLp (fun t => ‖F t‖)‖ = ‖F‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable F), Lp.norm_def]
  rw [he]
  exact (real_inner_le_norm f e).trans_eq (by rw [hn])

include hlt in
private lemma interval_norm_le_slab {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (hf : Integrable f (volume.restrict (Icc lo hi)))
    (s t : Icc lo hi) : ‖∫ r in s.val..t.val, f r‖ ≤
      ∫ r, ‖f r‖ ∂volume.restrict (Icc lo hi) := by
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  apply integral_mono_measure (Measure.restrict_mono ?_ le_rfl)
    (ae_of_all _ (fun _ => norm_nonneg _)) hf.norm
  exact (uIoc_subset_uIcc).trans (by
    simpa only [uIcc_of_le hlt.le] using uIcc_subset_uIcc
      (show s.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using s.property)
      (show t.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using t.property))

private lemma trajectory_bound : ∃ N : ℝ, 1 ≤ N ∧
    ∀ (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
      (s t : Icc lo hi) (u : W),
      ‖scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u t.val‖ ≤
        N * (‖u‖ + ‖F‖) := by
  obtain ⟨R, hR, hRb⟩ := propagator_bound g₀ hg hlt hKD hb φ hφ hφc hJ
  obtain ⟨Q, hQ, hQb⟩ := coefficient_bound g₀ hg hlt hKD hb φ hφ hφc hJ
  let K := ‖(memLp_const (p := 2) (μ := volume.restrict (Icc lo hi))
    (1 : ℝ)).toLp (fun _ => 1)‖
  let N := max 1 (max R (R * Q * K))
  refine ⟨N, le_max_left _ _, fun F s t u => ?_⟩
  let P := scalarFinitePropagator g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
  let k := fun r => P (projIcc lo hi hlt.le r) t (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)
  have hk := kernel_integrable g₀ hg hlt hKD hb φ hφ hφc hJ F t
  have hkb (r : ℝ) : ‖k r‖ ≤ (R * Q) * ‖F r‖ := by
    calc
      _ ≤ R * ‖timeCoefficient g₀ hlt hb φ hφ hφc hJ F r‖ :=
        ((P (projIcc lo hi hlt.le r) t).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hRb _ _) (norm_nonneg _))
      _ ≤ R * (Q * ‖F r‖) := mul_le_mul_of_nonneg_left (hQb _ _) hR.le
      _ = _ := (mul_assoc _ _ _).symm
  have hint : ‖∫ r in s.val..t.val, k r‖ ≤ R * Q * K * ‖F‖ := by
    calc
      _ ≤ ∫ r, ‖k r‖ ∂volume.restrict (Icc lo hi) := interval_norm_le_slab hlt hk s t
      _ ≤ ∫ r, (R * Q) * ‖F r‖ ∂volume.restrict (Icc lo hi) :=
        integral_mono hk.norm ((MemLp.integrable (by norm_num) (Lp.memLp F)).norm.const_mul _) hkb
      _ = (R * Q) * ∫ r, ‖F r‖ ∂volume.restrict (Icc lo hi) := integral_const_mul _ _
      _ ≤ (R * Q) * (‖F‖ * K) := mul_le_mul_of_nonneg_left
        (lp_l1_bound (volume.restrict (Icc lo hi)) F) (mul_nonneg hR.le (by linarith))
      _ = _ := by ring
  have hu : ‖P s t u‖ ≤ R * ‖u‖ :=
    ((P s t).toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hRb _ _) (norm_nonneg _))
  have hRN : R ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hKN : R * Q * K ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  change ‖P s (projIcc lo hi hlt.le t.val) u + _‖ ≤ _
  rw [projIcc_of_mem _ t.property]
  exact (norm_add_le _ _).trans ((add_le_add hu hint).trans (by
    nlinarith [mul_le_mul_of_nonneg_right hRN (norm_nonneg u),
      mul_le_mul_of_nonneg_right hKN (norm_nonneg F)]))

private lemma trajectory_sub
    (F G : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (s t : Icc lo hi) (u v : W) :
    scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u t.val -
      scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ G s v t.val =
    scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ (F - G) s (u - v) t.val := by
  let P := scalarFinitePropagator g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
  have hsub : (∫ r in s.val..t.val, P (projIcc lo hi hlt.le r) t
      (timeCoefficient g₀ hlt hb φ hφ hφc hJ (F - G) r)) =
      (∫ r in s.val..t.val, P (projIcc lo hi hlt.le r) t
        (timeCoefficient g₀ hlt hb φ hφ hφc hJ F r)) -
      (∫ r in s.val..t.val, P (projIcc lo hi hlt.le r) t
        (timeCoefficient g₀ hlt hb φ hφ hφc hJ G r)) := by
    rw [← intervalIntegral.integral_sub
      (kernel_intervalIntegrable g₀ hg hlt hKD hb φ hφ hφc hJ F s t t)
      (kernel_intervalIntegrable g₀ hg hlt hKD hb φ hφ hφc hJ G s t t)]
    apply intervalIntegral.integral_congr_ae_restrict
    have hs : uIoc s.val t.val ⊆ Icc lo hi := uIoc_subset_uIcc.trans (by
      simpa only [uIcc_of_le hlt.le] using uIcc_subset_uIcc
        (show s.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using s.property)
        (show t.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using t.property))
    filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) (Lp.coeFn_sub F G)] with r hr
    simp only [timeCoefficient, hr, Pi.sub_apply, map_sub, P]
  simp only [scalarFiniteL2ForcedEvolution, projIcc_of_mem _ t.property, map_sub]
  change P s t u + _ - (P s t v + _) = P s t u - P s t v + _
  rw [hsub]
  abel

/-- One geometry-dependent constant controls the entire slab for all native L² sources. -/
theorem scalarFiniteL2ForcedEvolution_stability : ∃ N : ℝ, 1 ≤ N ∧
    ∀ (F G : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
      (s t : Icc lo hi) (u v : W),
      ‖scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u t.val -
        scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ G s v t.val‖ ≤
          N * (‖u - v‖ + ‖F - G‖) := by
  obtain ⟨N, hN, hbnd⟩ := trajectory_bound g₀ hg hlt hKD hb φ hφ hφc hJ
  refine ⟨N, hN, fun F G s t u v => ?_⟩
  rw [trajectory_sub g₀ hg hlt hKD hb φ hφ hφc hJ]
  exact hbnd _ _ _ _


/-- Whole native source and initial-data sequences give uniform slab convergence. -/
theorem scalarFiniteL2ForcedEvolution_tendsto
    (Fₙ : ℕ → Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (uₙ : ℕ → W) (u : W) (s : Icc lo hi)
    (hF : Tendsto Fₙ atTop (𝓝 F)) (hu : Tendsto uₙ atTop (𝓝 u)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : Icc lo hi,
      ‖scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ (Fₙ n) s (uₙ n) t.val -
        scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u t.val‖ ≤ ε := by
  obtain ⟨N, _, hN⟩ := scalarFiniteL2ForcedEvolution_stability g₀ hg hlt hKD hb φ hφ hφc hJ
  have ht : Tendsto (fun n => N * (‖uₙ n - u‖ + ‖Fₙ n - F‖)) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero, mul_zero] using
      (show Tendsto (fun _ : ℕ => N) atTop (𝓝 N) from tendsto_const_nhds).mul
        ((hu.sub_const u).norm.add (hF.sub_const F).norm)
  intro ε hε
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn
  intro t
  exact (hN (Fₙ n) F s t (uₙ n) u).trans hn.le

/-- A native time representative agreeing with a load curve gives the existing Duhamel path. -/
theorem scalarFiniteL2ForcedEvolution_eq_forced
    (f : Icc lo hi → Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc lo hi)))
    (hF : (F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => f (projIcc lo hi hlt.le r))) (s : Icc lo hi) (u : W) :
    EqOn (scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb φ hφ hφc hJ F s u)
      (scalarFiniteForcedEvolution g₀ hg hlt hKD hb (scalarCompactTrialMap g₀ φ hφ hφc) hJ
        (fun t => scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc t (f t)) s u) (Icc lo hi) := by
  intro t ht
  simp only [scalarFiniteL2ForcedEvolution, scalarFiniteForcedEvolution]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  have hs : uIoc s.val t ⊆ Icc lo hi := uIoc_subset_uIcc.trans (by
    simpa only [uIcc_of_le hlt.le] using uIcc_subset_uIcc
      (show s.val ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using s.property)
      (show t ∈ uIcc lo hi by simpa only [uIcc_of_le hlt.le] using ht))
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hF] with r hr
  dsimp only [timeCoefficient]
  rw [hr]
  rfl


/-- The complete finite physical rough-source evolution, with produced integrability,
absolute continuity, variational uniqueness and uniform whole-sequence stability. -/
theorem scalarFiniteL2ForcedEvolution_spec :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L₀ := Lp ℝ 2 μ₀
  let ν := volume.restrict (Icc lo hi)
  let Tsrc := Lp L₀ 2 ν
  let pTime := projIcc lo hi hlt.le
  let J := scalarCompactTrialMap g₀ φ hφ hφc
  let raw := scalarCompactTrialFunction φ
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  let A := scalarFiniteEvolution g₀ g hb J hJ
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  let load := scalarFiniteL2SourceLoad g₀ g hb φ hφ hφc
  let B := scalarFiniteL2SourceCoefficient g₀ g hb φ hφ hφc hJ
  let b := fun (F : Tsrc) (r : ℝ) => B (pTime r) (F r)
  let Hsrc := fun (F : Tsrc) (r : ℝ) =>
    ∫ x, (F r x)^2 ∂riemannianVolumeMeasure I M (g (pTime r).val)
  let U := fun (F : Tsrc) (s : Icc lo hi) (u : W) (t : ℝ) =>
    P s (pTime t) u + ∫ r in s.val..t, P (pTime r) (pTime t) (b F r)
  ∃ N : ℝ, 1 ≤ N ∧
    (∀ F : Tsrc,
      MemLp (b F) 2 ν ∧ Integrable (b F) ν ∧
      Integrable (Hsrc F) ν ∧
      (∫ r, Hsrc F r ∂ν) ≤ Real.sqrt (C ^ Module.finrank ℝ E) * ‖F‖^2 ∧
      (∀ s t : Icc lo hi,
        IntervalIntegrable (fun r => P (pTime r) t (b F r)) volume s.val t.val) ∧
      ∀ (s : Icc lo hi) (u : W),
        AbsolutelyContinuousOnInterval (U F s u) lo hi ∧
        U F s u s.val = u ∧
        (∀ᵐ t ∂ν, HasDerivAt (U F s u)
          (-(A (pTime t)) (U F s u t) + b F t) t) ∧
        (∀ᵐ t ∂ν, ∀ w : W,
          Integrable (fun x => F t x * raw w x)
            (riemannianVolumeMeasure I M (g t)) ∧
          m (pTime t) (J (-(A (pTime t)) (U F s u t) + b F t)) (J w) +
            e (pTime t) (J (U F s u t)) (J w) =
              ∫ x, F t x * raw w x ∂riemannianVolumeMeasure I M (g t)) ∧
        (∀ V : ℝ → W, AbsolutelyContinuousOnInterval V lo hi → V s.val = u →
          (∀ᵐ t ∂ν, ∃ v' : W, HasDerivAt V v' t ∧ ∀ w : W,
            m (pTime t) (J v') (J w) + e (pTime t) (J (V t)) (J w) =
              ∫ x, F t x * raw w x ∂riemannianVolumeMeasure I M (g t)) →
          EqOn V (U F s u) (Icc lo hi)) ∧
        (∀ O : Set M, (∀ w : W, J w ∈ scalarRelativeFormDomain g₀ O) →
          ∀ t ∈ Icc lo hi, J (U F s u t) ∈ scalarRelativeFormDomain g₀ O)) ∧
    (∀ (F G : Tsrc) (s t : Icc lo hi) (u v : W),
      ‖U F s u t.val - U G s v t.val‖ ≤ N * (‖u - v‖ + ‖F - G‖)) ∧
    (∀ (Fₙ : ℕ → Tsrc) (F : Tsrc) (uₙ : ℕ → W) (u : W) (s : Icc lo hi),
      Tendsto Fₙ atTop (𝓝 F) → Tendsto uₙ atTop (𝓝 u) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : Icc lo hi,
        ‖U (Fₙ n) s (uₙ n) t.val - U F s u t.val‖ ≤ ε) ∧
    (∀ (f : Icc lo hi → L₀) (_hf : Continuous f) (F : Tsrc),
      (F : ℝ → L₀) =ᵐ[ν] (fun r => f (pTime r)) →
      ∀ (s : Icc lo hi) (u : W),
        EqOn (U F s u)
          (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ
            (fun t => load t (f t)) s u) (Icc lo hi)) := by
  dsimp only
  obtain ⟨N, hN, hstab⟩ := scalarFiniteL2ForcedEvolution_stability
    g₀ hg hlt hKD hb φ hφ hφc hJ
  refine ⟨N, hN, ?_, hstab, ?_, ?_⟩
  · intro F
    have hphys := physical_source_integrable g₀ hg hlt hKD hb F
    refine ⟨time_coefficient_memLp g₀ hg hlt hKD hb φ hφ hφc hJ F,
      time_coefficient_integrable g₀ hg hlt hKD hb φ hφ hφc hJ F,
      hphys.1, hphys.2, ?_, ?_⟩
    · intro s t
      exact kernel_intervalIntegrable g₀ hg hlt hKD hb φ hφ hφc hJ F s t t
    · intro s u
      refine ⟨scalarFiniteL2ForcedEvolution_absolutelyContinuous
        g₀ hg hlt hKD hb φ hφ hφc hJ F s u,
        scalarFiniteL2ForcedEvolution_initial g₀ hg hlt hKD hb φ hφ hφc hJ F s u,
        scalarFiniteL2ForcedEvolution_ae_hasDerivAt
          g₀ hg hlt hKD hb φ hφ hφc hJ F s u, ?_, ?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        intro w
        exact scalarFiniteL2ForcedEvolution_physical g₀ hg hlt hKD hb φ hφ hφc hJ F s u t ht w
      · exact scalarFiniteL2ForcedEvolution_unique g₀ hg hlt hKD hb φ hφ hφc hJ F s u
      · intro O hO t _ht
        exact hO _
  · exact scalarFiniteL2ForcedEvolution_tendsto g₀ hg hlt hKD hb φ hφ hφc hJ
  · intro f _hf F hF s u
    exact scalarFiniteL2ForcedEvolution_eq_forced g₀ hg hlt hKD hb φ hφ hφc hJ f F hF s u

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
