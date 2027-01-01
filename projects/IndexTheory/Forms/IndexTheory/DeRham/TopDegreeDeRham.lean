import IndexTheory.Integration.ClosedStokes
import IndexTheory.Topology.DeRhamClass
import IndexTheory.DeRham.SimplexStokes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Top-degree de Rham cohomology and integration

* `integralDeRham g o : H^{n+1}_{dR}(M) →ₗ[ℝ] ℝ`: integration of top forms descends to de Rham
  cohomology of a compact oriented boundaryless manifold (closed Stokes); its value on the class
  of a closed form is the integral; it is surjective when `M` is nonempty (the metric volume
  form has positive integral); it is injective exactly when every top form with zero integral
  is exact (`integralDeRham_injective_iff`), and then it is a linear isomorphism
  (`deRhamCohomologyTopEquivOfExact`).
* The analytic heart of injectivity, the **compactly supported Poincaré lemma in top degree** on
  a box: in function form (`hasCompactDivergenceRep_of_integral_eq_zero`: a smooth function
  with compact support in `(a, b)^n` and integral zero is `∑ᵢ ∂ᵢ Gᵢ` with smooth `Gᵢ` compactly
  supported in the box) and for model forms (`exists_extDeriv_eq_of_integral_eq_zero`: such a
  top form on `ℝ^{k+1}` is `extDeriv η` with `η` smooth and compactly supported in the box).
* The gluing step as an abstract lemma (`mem_range_of_integral_eq_zero_of_cover`) and its
  application `integralDeRham_injective_of_cover` / `deRhamCohomologyTopEquivOfCover`: given a
  spanning family of pieces with the local Poincaré property and a connected overlap graph,
  integration is an isomorphism; `integralDeRham_injective_of_openCover` /
  `deRhamCohomologyTopEquivOfOpenCover` derive the cover hypotheses (partition of unity, bump
  forms with positive integral on overlaps, the connectedness chain) for any open cover of a
  connected compact `M`, leaving only the local Poincaré property on the cover members
  (the transfer of the box lemma through a chart), which is not done here.
-/

noncomputable section

namespace IndexTheory.DeRham

section CompactPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- Differentiation under the integral sign over a compact interval. -/
theorem hasFDerivAt_setIntegral_Icc {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (φ : X × ℝ → F) (hφ : ContDiff ℝ ∞ φ) (x₀ : X) :
    HasFDerivAt (fun x => ∫ t in Icc a b, φ (x, t))
      (∫ t in Icc a b, (fderiv ℝ φ (x₀, t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x₀ := by
  have hφc : Continuous φ := hφ.continuous
  have hdφ : Continuous (fun p : X × ℝ => (fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ X ℝ)) :=
    (hφ.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := a) (b := b))
    ).exists_bound_of_continuousOn hdφ.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Icc a b)) (F := fun x t => φ (x, t))
    (F' := fun x t => (fderiv ℝ φ (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ))
    (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hφc.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · exact (hφc.comp (Continuous.prodMk continuous_const continuous_id)).integrableOn_Icc
  · exact (hdφ.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => ?_
    exact hC (x, t) ⟨hx, ht⟩
  · exact integrable_const C
  · refine Eventually.of_forall fun t x _ => ?_
    exact ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left x t)

/-- Smoothness of a parametric integral over a compact interval. -/
theorem contDiff_setIntegral_Icc {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : ℝ) (φ : X × ℝ → F) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => ∫ t in Icc a b, φ (x, t)) := by
  rw [contDiff_infty]
  intro N
  induction N generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x₀ =>
      (hasFDerivAt_setIntegral_Icc a b φ hφ x₀).continuousAt
  | succ N ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x₀ => (hasFDerivAt_setIntegral_Icc a b φ hφ x₀).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    have hfd : fderiv ℝ (fun x => ∫ t in Icc a b, φ (x, t)) =
        fun x => ∫ t in Icc a b, (fderiv ℝ φ (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ) := by
      funext x₀
      exact (hasFDerivAt_setIntegral_Icc a b φ hφ x₀).fderiv
    rw [hfd]
    exact ih (fun p => (fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ X ℝ))
      ((hφ.fderiv_right (by simp)).clm_comp contDiff_const)

/-- Smoothness of a parametric primitive `(x, t) ↦ ∫ s in a..t, h (x, s)`. -/
theorem contDiff_parametric_primitive {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (a : ℝ) (h : X × ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun p : X × ℝ => ∫ s in a..p.2, h (p.1, s)) := by
  have heq : (fun p : X × ℝ => ∫ s in a..p.2, h (p.1, s)) =
      fun p => (p.2 - a) * ∫ u in Icc (0 : ℝ) 1, h (p.1, (p.2 - a) * u + a) := by
    funext p
    have h1 := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun s => h (p.1, s)) (p.2 - a) a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h1
    rw [← h1, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [heq]
  refine (contDiff_snd.sub contDiff_const).mul ?_
  exact contDiff_setIntegral_Icc 0 1 (fun q : (X × ℝ) × ℝ => h (q.1.1, (q.1.2 - a) * q.2 + a))
    (hh.comp (contDiff_fst.fst.prodMk
      (((contDiff_fst.snd.sub contDiff_const).mul contDiff_snd).add contDiff_const)))

/-- Splitting off the first coordinate: Fubini on `ℝ^{n+1} = ℝ × ℝ^n`. -/
theorem integral_fin_succ_cons {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Integrable f) :
    ∫ x, f x = ∫ y : Fin n → ℝ, ∫ t : ℝ, f (Fin.cons t y : Fin (n + 1) → ℝ) := by
  have hem : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
      (volume : Measure (ℝ × (Fin n → ℝ))) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
  rw [← hem.integral_comp']
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (hem.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  rw [Measure.volume_eq_prod, integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change f (Fin.insertNth 0 t y) = f (Fin.cons t y)
  rw [Fin.insertNth_zero']

theorem hasDerivAt_line {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → ℝ}
    {x : X} (hG : DifferentiableAt ℝ G x) (v : X) :
    HasDerivAt (fun s : ℝ => G (x + s • v)) (fderiv ℝ G x v) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hG' : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hG.hasFDerivAt
  exact hG'.comp_hasDerivAt 0 h1

theorem contDiff_finCons {n : ℕ} :
    ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact contDiff_snd
  · simp only [Fin.cons_succ]
    exact (contDiff_apply ℝ ℝ j).comp contDiff_fst

theorem contDiff_finTail {n : ℕ} :
    ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ => (Fin.tail x : Fin n → ℝ)) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ

/-- The open box `(a, b)^n`. -/
abbrev openBox (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  univ.pi fun _ => Ioo a b

/-- `f` is a divergence `∑ᵢ ∂ᵢ Gᵢ` of smooth functions supported in a common compact subset of
the open box `(a, b)^n`. -/
def HasCompactDivergenceRep (a b : ℝ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (G : Fin n → (Fin n → ℝ) → ℝ) (K' : Set (Fin n → ℝ)), IsCompact K' ∧
    K' ⊆ openBox n a b ∧ (∀ i, ContDiff ℝ ∞ (G i)) ∧ (∀ i, Function.support (G i) ⊆ K') ∧
    ∀ x, f x = ∑ i, fderiv ℝ (G i) x (Pi.single i 1)

theorem hasCompactDivergenceRep_zero_dim (a b : ℝ) (f : (Fin 0 → ℝ) → ℝ)
    (hint : ∫ x, f x = 0) : HasCompactDivergenceRep a b 0 f := by
  refine ⟨Fin.elim0, ∅, isCompact_empty, empty_subset _, fun i => i.elim0, fun i => i.elim0,
    fun x => ?_⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac x :=
    Measure.pi_of_empty (fun _ => volume) x
  rw [hv, integral_dirac] at hint
  exact hint

theorem hasCompactDivergenceRep_succ {a b : ℝ} (hab : a < b) (n : ℕ)
    (ih : ∀ F : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ F → ∀ K : Set (Fin n → ℝ), IsCompact K →
      K ⊆ openBox n a b → Function.support F ⊆ K → ∫ y, F y = 0 →
        HasCompactDivergenceRep a b n F)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set (Fin (n + 1) → ℝ))
    (hK : IsCompact K) (hKB : K ⊆ openBox (n + 1) a b) (hsupp : Function.support f ⊆ K)
    (hint : ∫ x, f x = 0) : HasCompactDivergenceRep a b (n + 1) f := by
  set K0 : Set ℝ := (fun x : Fin (n + 1) → ℝ => x 0) '' K with hK0_def
  set KT : Set (Fin n → ℝ) := (fun x : Fin (n + 1) → ℝ => (Fin.tail x : Fin n → ℝ)) '' K
    with hKT_def
  have hK0 : IsCompact K0 := hK.image (continuous_apply 0)
  have hKT : IsCompact KT := hK.image contDiff_finTail.continuous
  have hK0I : K0 ⊆ Ioo a b := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKB hx 0 (mem_univ _)
  have hKTB : KT ⊆ openBox n a b := by
    rintro _ ⟨x, hx, rfl⟩ i _
    exact hKB hx i.succ (mem_univ _)
  have hfK : ∀ t y, f (Fin.cons t y : Fin (n + 1) → ℝ) ≠ 0 → t ∈ K0 ∧ y ∈ KT := by
    intro t y h
    have hm : (Fin.cons t y : Fin (n + 1) → ℝ) ∈ K := hsupp h
    exact ⟨⟨_, hm, by simp only [Fin.cons_zero]⟩, ⟨_, hm, by simp only [Fin.tail_cons]⟩⟩
  -- a bump function in the first coordinate with integral one
  set m : ℝ := (a + b) / 2 with hm
  set r : ℝ := (b - a) / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  let β : ContDiffBump m := ⟨r / 2, r, by linarith, by linarith⟩
  set e : ℝ → ℝ := β.normed volume with he_def
  have he_smooth : ContDiff ℝ ∞ e := β.contDiff_normed
  have he_int : ∫ t, e t = 1 := β.integral_normed
  have he_supp : ∀ t, e t ≠ 0 → t ∈ Icc (m - r) (m + r) := by
    intro t ht
    have h1 : t ∈ Metric.ball m r := by
      have h2 : t ∈ Function.support (β.normed volume) := ht
      rwa [β.support_normed_eq] at h2
    rw [Real.ball_eq_Ioo] at h1
    exact Ioo_subset_Icc_self h1
  -- a compact interval `[c, d] ⊂ (a, b)` containing all supports in the first coordinate
  set L : Set ℝ := K0 ∪ Icc (m - r) (m + r) with hL_def
  have hL : IsCompact L := hK0.union isCompact_Icc
  have hLne : L.Nonempty := ⟨m, Or.inr ⟨by linarith, by linarith⟩⟩
  have hLI : L ⊆ Ioo a b := union_subset hK0I fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set c := sInf L with hc_def
  set d := sSup L with hd_def
  have hLcd : L ⊆ Icc c d := fun t ht => ⟨csInf_le hL.bddBelow ht, le_csSup hL.bddAbove ht⟩
  have hac : a < c := (hLI (hL.sInf_mem hLne)).1
  have hdb : d < b := (hLI (hL.sSup_mem hLne)).2
  -- the fibre integral `F`
  have hfc : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => f (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) :=
    hf.comp contDiff_finCons
  set F : (Fin n → ℝ) → ℝ := fun y => ∫ t in Icc a b, f (Fin.cons t y : Fin (n + 1) → ℝ)
    with hF_def
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_setIntegral_Icc a b _ hfc
  have hF_eq : ∀ y, F y = ∫ t, f (Fin.cons t y : Fin (n + 1) → ℝ) := by
    intro y
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    by_contra hne
    exact ht (Ioo_subset_Icc_self (hK0I (hfK t y hne).1))
  have hF_supp : Function.support F ⊆ KT := by
    intro y hy
    by_contra hyK
    apply hy
    rw [hF_eq]
    have h0 : (fun t => f (Fin.cons t y : Fin (n + 1) → ℝ)) = fun _ => 0 := funext fun t => by
      by_contra hne
      exact hyK (hfK t y hne).2
    rw [h0, integral_zero]
  have hf_int : Integrable f :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => by
      by_contra h
      exact hx (hsupp h))
  have hF_int : ∫ y, F y = 0 := by
    simp only [hF_eq]
    rw [← integral_fin_succ_cons f hf_int]
    exact hint
  obtain ⟨G', K'', hK'', hK''B, hG'smooth, hG'supp, hG'eq⟩ :=
    ih F hF_smooth KT hKT hKTB hF_supp hF_int
  -- the fibrewise mean-zero function and its primitive
  set hf2 : (Fin n → ℝ) × ℝ → ℝ := fun p => f (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ) - F p.1 * e p.2
    with hf2_def
  have hf2_smooth : ContDiff ℝ ∞ hf2 :=
    hfc.sub ((hF_smooth.comp contDiff_fst).mul (he_smooth.comp contDiff_snd))
  have hf2_zero : ∀ y s, (s ∉ L ∨ y ∉ KT) → hf2 (y, s) = 0 := by
    intro y s hs
    have h1 : f (Fin.cons s y : Fin (n + 1) → ℝ) = 0 := by
      by_contra hne
      obtain ⟨h0, hT⟩ := hfK s y hne
      rcases hs with hs | hs
      · exact hs (Or.inl h0)
      · exact hs hT
    have h2 : F y * e s = 0 := by
      rcases hs with hs | hs
      · have h3 : e s = 0 := by
          by_contra hne
          exact hs (Or.inr (he_supp s hne))
        rw [h3, mul_zero]
      · have h3 : F y = 0 := by
          by_contra hne
          exact hs (hF_supp hne)
        rw [h3, zero_mul]
    show f (Fin.cons s y : Fin (n + 1) → ℝ) - F y * e s = 0
    rw [h1, h2, sub_zero]
  have hf2_cont : ∀ y, Continuous (fun s => hf2 (y, s)) := fun y =>
    hf2_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have he_ab : ∫ s in a..b, e s = 1 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc, ← he_int]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    by_contra hne
    exact ht (Ioo_subset_Icc_self (hLI (Or.inr (he_supp t hne))))
  have hf_ab : ∀ y, ∫ s in a..b, f (Fin.cons s y : Fin (n + 1) → ℝ) = F y := by
    intro y
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  have hf2_total : ∀ y, ∫ s in a..b, hf2 (y, s) = 0 := by
    intro y
    show ∫ s in a..b, (f (Fin.cons s y : Fin (n + 1) → ℝ) - F y * e s) = 0
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hf_ab, he_ab, mul_one,
      sub_self]
    · exact (hfc.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (continuous_const.mul he_smooth.continuous).intervalIntegrable _ _
  set G0 : (Fin n → ℝ) × ℝ → ℝ := fun p => ∫ s in a..p.2, hf2 (p.1, s) with hG0_def
  have hG0_smooth : ContDiff ℝ ∞ G0 := contDiff_parametric_primitive a hf2 hf2_smooth
  have hzero_on : ∀ y u v, (∀ s ∈ uIcc u v, hf2 (y, s) = 0) → ∫ s in u..v, hf2 (y, s) = 0 := by
    intro y u v h
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]
  have hG0_supp : ∀ y t, G0 (y, t) ≠ 0 → t ∈ Icc c d ∧ y ∈ KT := by
    intro y t hne
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra htc
      have htc : t < c := lt_of_not_ge htc
      apply hne
      show ∫ s in a..t, hf2 (y, s) = 0
      refine hzero_on y a t fun s hs => hf2_zero y s (Or.inl fun hsL => ?_)
      exact absurd (lt_of_le_of_lt hs.2 (max_lt hac htc)) (not_lt.2 (hLcd hsL).1)
    · by_contra htd
      have htd : d < t := lt_of_not_ge htd
      apply hne
      show ∫ s in a..t, hf2 (y, s) = 0
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hf2_cont y).intervalIntegrable a b)
        ((hf2_cont y).intervalIntegrable b t), hf2_total, zero_add]
      refine hzero_on y b t fun s hs => hf2_zero y s (Or.inl fun hsL => ?_)
      exact absurd (lt_of_lt_of_le (lt_min hdb htd) hs.1) (not_lt.2 (hLcd hsL).2)
    · by_contra hy
      apply hne
      show ∫ s in a..t, hf2 (y, s) = 0
      exact hzero_on y a t fun s _ => hf2_zero y s (Or.inr hy)
  have hG0x : ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ => G0 (Fin.tail x, x 0)) :=
    hG0_smooth.comp (contDiff_finTail.prodMk (contDiff_apply ℝ ℝ 0))
  have hGsx : ∀ j : Fin n,
      ContDiff ℝ ∞ (fun x : Fin (n + 1) → ℝ => G' j (Fin.tail x) * e (x 0)) := fun j =>
    ((hG'smooth j).comp contDiff_finTail).mul (he_smooth.comp (contDiff_apply ℝ ℝ 0))
  refine ⟨Fin.cons (fun x => G0 (Fin.tail x, x 0)) (fun j x => G' j (Fin.tail x) * e (x 0)),
    (fun p : (Fin n → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) '' ((KT ∪ K'') ×ˢ Icc c d),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hKT.union hK'').prod isCompact_Icc).image contDiff_finCons.continuous
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ i _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨lt_of_lt_of_le hac ht.1, lt_of_le_of_lt ht.2 hdb⟩
    · simp only [Fin.cons_succ]
      rcases hy with hy | hy
      · exact hKTB hy j (mem_univ _)
      · exact hK''B hy j (mem_univ _)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact hG0x
    · simp only [Fin.cons_succ]
      exact hGsx j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro x hx
      simp only [Fin.cons_zero] at hx
      obtain ⟨ht, hy⟩ := hG0_supp _ _ hx
      exact ⟨(Fin.tail x, x 0), ⟨Or.inl hy, ht⟩, Fin.cons_self_tail x⟩
    · intro x hx
      simp only [Fin.cons_succ] at hx
      have h1 : G' j (Fin.tail x) ≠ 0 := left_ne_zero_of_mul hx
      have h2 : e (x 0) ≠ 0 := right_ne_zero_of_mul hx
      exact ⟨(Fin.tail x, x 0), ⟨Or.inr (hG'supp j h1), hLcd (Or.inr (he_supp _ h2))⟩,
        Fin.cons_self_tail x⟩
  · intro x
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h0 : fderiv ℝ (fun x : Fin (n + 1) → ℝ => G0 (Fin.tail x, x 0)) x (Pi.single 0 1) =
        hf2 (Fin.tail x, x 0) := by
      have hd : HasDerivAt (fun s : ℝ => G0 (Fin.tail (x + s • Pi.single 0 1),
          (x + s • Pi.single 0 1 : Fin (n + 1) → ℝ) 0))
          (fderiv ℝ (fun x : Fin (n + 1) → ℝ => G0 (Fin.tail x, x 0)) x (Pi.single 0 1)) 0 :=
        hasDerivAt_line (hG0x.differentiable (by simp) x) _
      have hline : (fun s : ℝ => G0 (Fin.tail (x + s • Pi.single 0 1),
          (x + s • Pi.single 0 1 : Fin (n + 1) → ℝ) 0)) =
          fun s => ∫ u in a..(x 0 + s), hf2 (Fin.tail x, u) := by
        funext s
        have e1 : (Fin.tail (x + s • Pi.single 0 1) : Fin n → ℝ) = Fin.tail x := by
          funext i
          simp [Fin.tail]
        have e2 : (x + s • Pi.single 0 1 : Fin (n + 1) → ℝ) 0 = x 0 + s := by simp
        rw [e1, e2]
      rw [hline] at hd
      have hd2 : HasDerivAt (fun s : ℝ => ∫ u in a..(x 0 + s), hf2 (Fin.tail x, u))
          (hf2 (Fin.tail x, x 0)) 0 := by
        have h3 := ((hf2_cont (Fin.tail x)).integral_hasStrictDerivAt a (x 0 + 0)).hasDerivAt.comp
          (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
        simpa [Function.comp_def] using h3
      exact hd.unique hd2
    have hs : ∀ j : Fin n, fderiv ℝ (fun x : Fin (n + 1) → ℝ => G' j (Fin.tail x) * e (x 0)) x
        (Pi.single j.succ 1) = fderiv ℝ (G' j) (Fin.tail x) (Pi.single j 1) * e (x 0) := by
      intro j
      have hd : HasDerivAt (fun s : ℝ => G' j (Fin.tail (x + s • Pi.single j.succ 1)) *
          e ((x + s • Pi.single j.succ 1 : Fin (n + 1) → ℝ) 0))
          (fderiv ℝ (fun x : Fin (n + 1) → ℝ => G' j (Fin.tail x) * e (x 0)) x
            (Pi.single j.succ 1)) 0 :=
        hasDerivAt_line ((hGsx j).differentiable (by simp) x) _
      have hline : (fun s : ℝ => G' j (Fin.tail (x + s • Pi.single j.succ 1)) *
          e ((x + s • Pi.single j.succ 1 : Fin (n + 1) → ℝ) 0)) =
          fun s => G' j (Fin.tail x + s • Pi.single j 1) * e (x 0) := by
        funext s
        have e1 : (Fin.tail (x + s • Pi.single j.succ 1) : Fin n → ℝ) =
            Fin.tail x + s • Pi.single j 1 := by
          funext i
          simp [Fin.tail, Pi.single_apply]
        have e2 : (x + s • Pi.single j.succ 1 : Fin (n + 1) → ℝ) 0 = x 0 := by
          simp
        rw [e1, e2]
      rw [hline] at hd
      exact hd.unique ((hasDerivAt_line (((hG'smooth j).differentiable (by simp)) (Fin.tail x))
        (Pi.single j 1)).mul_const (e (x 0)))
    rw [h0, Finset.sum_congr rfl fun j _ => hs j, ← Finset.sum_mul, ← hG'eq (Fin.tail x)]
    show f x = f (Fin.cons (x 0) (Fin.tail x)) - F (Fin.tail x) * e (x 0) + F (Fin.tail x) * e (x 0)
    rw [Fin.cons_self_tail, sub_add_cancel]

/-- **Compactly supported Poincaré lemma in top degree on a box**, function form: a smooth
function with compact support in the open box `(a, b)^n` and integral zero is a divergence
`∑ᵢ ∂ᵢ Gᵢ` of smooth functions with compact support in the box. -/
theorem hasCompactDivergenceRep_of_integral_eq_zero {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hKB : K ⊆ openBox n a b) (hsupp : Function.support f ⊆ K) (hint : ∫ x, f x = 0) :
    HasCompactDivergenceRep a b n f := by
  induction n with
  | zero => exact hasCompactDivergenceRep_zero_dim a b f hint
  | succ n ih => exact hasCompactDivergenceRep_succ hab n ih f hf K hK hKB hsupp hint

end CompactPoincare

section ModelForms

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The constant `k`-form `dx₀ ∧ ⋯ ∧ dxⱼ^ ∧ ⋯ ∧ dx_k` on `ℝ^{k+1}` (the `j`-th coordinate
omitted), built as the alternatization of `v ↦ ∏ₗ (v l) (j.succAbove l)`. -/
def coordFaceForm (k : ℕ) (j : Fin (k + 1)) : (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
      fun l => ContinuousLinearMap.proj (j.succAbove l))

theorem coordFaceForm_apply_removeNth (k : ℕ) (j i : Fin (k + 1)) :
    coordFaceForm k j (Fin.removeNth i (stdBasis (k + 1))) = if i = j then 1 else 0 := by
  rw [coordFaceForm, ContinuousMultilinearMap.alternatization_apply_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, Fin.removeNth, stdBasis, Pi.single_apply]
  split_ifs with hij
  · subst hij
    rw [Finset.sum_eq_single 1]
    · simp
    · intro σ _ hσ
      obtain ⟨l, hl⟩ : ∃ l, σ l ≠ l := by
        by_contra h
        push Not at h
        exact hσ (Equiv.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ l), smul_zero]
      rw [ite_eq_right]
      intro h
      exact hl (Fin.succAbove_right_injective h).symm
    · intro h
      exact absurd (Finset.mem_univ 1) h
  · refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    rw [Finset.prod_eq_zero (Finset.mem_univ l), smul_zero]
    rw [ite_eq_right]
    intro h
    rw [hl] at h
    exact Fin.succAbove_ne i (σ l) h.symm

/-- Two top-degree model forms on `ℝ^n` agreeing on the standard basis are equal. -/
theorem eq_of_apply_stdBasis {n : ℕ} {A B : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ}
    (h : A (stdBasis n) = B (stdBasis n)) : A = B := by
  have hbasis : ⇑(Pi.basisFun ℝ (Fin n)) = stdBasis n := by
    funext m
    rw [Pi.basisFun_apply]
    rfl
  have hA := A.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n))
  have hB := B.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n))
  ext v
  have hA' := congrArg (fun f => f v) hA
  have hB' := congrArg (fun f => f v) hB
  simp only [AlternatingMap.smul_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
    hbasis] at hA' hB'
  rw [hA', hB', h]

/-- **Compactly supported Poincaré lemma in top degree on a box**, for model forms: a smooth
top form on `ℝ^{k+1}` with compact support in the open box `(a, b)^{k+1}` and integral zero is
the exterior derivative of a smooth `k`-form with compact support in the box. -/
theorem exists_extDeriv_eq_of_integral_eq_zero {a b : ℝ} (hab : a < b) (k : ℕ)
    (ϖ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) (hϖ : ContDiff ℝ ∞ ϖ)
    (K : Set (Fin (k + 1) → ℝ)) (hK : IsCompact K) (hKB : K ⊆ openBox (k + 1) a b)
    (hsupp : Function.support ϖ ⊆ K) (hint : ∫ x, ϖ x (stdBasis (k + 1)) = 0) :
    ∃ (η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ)
      (K' : Set (Fin (k + 1) → ℝ)), ContDiff ℝ ∞ η ∧ IsCompact K' ∧
      K' ⊆ openBox (k + 1) a b ∧ Function.support η ⊆ K' ∧ extDeriv η = ϖ := by
  set f : (Fin (k + 1) → ℝ) → ℝ := fun x => ϖ x (stdBasis (k + 1)) with hf_def
  have hf : ContDiff ℝ ∞ f :=
    (ContinuousAlternatingMap.apply ℝ (Fin (k + 1) → ℝ) ℝ (stdBasis (k + 1))).contDiff.comp hϖ
  have hfsupp : Function.support f ⊆ K := by
    intro x hx
    apply hsupp
    intro h0
    apply hx
    show ϖ x (stdBasis (k + 1)) = 0
    rw [h0]
    rfl
  obtain ⟨G, K', hK', hK'B, hGs, hGsupp, hGeq⟩ :=
    hasCompactDivergenceRep_of_integral_eq_zero hab (k + 1) f hf K hK hKB hfsupp hint
  set η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
    fun z => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ) * G j z) • coordFaceForm k j with hη_def
  have hηs : ContDiff ℝ ∞ η :=
    ContDiff.sum fun j _ => (contDiff_const.mul (hGs j)).smul contDiff_const
  have hηval : ∀ z (i : Fin (k + 1)),
      η z (Fin.removeNth i (stdBasis (k + 1))) = (-1 : ℝ) ^ (i : ℕ) * G i z := by
    intro z i
    simp only [hη_def, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      coordFaceForm_apply_removeNth, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨η, K', hηs, hK', hK'B, ?_, ?_⟩
  · intro z hz
    by_contra hzK
    apply hz
    simp only [hη_def]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hG0 : G j z = 0 := by
      by_contra hne
      exact hzK (hGsupp j hne)
    rw [hG0, mul_zero, zero_smul]
  · funext x
    apply eq_of_apply_stdBasis
    rw [extDeriv_apply_stdBasis isOpen_univ (hηs.contDiffOn.of_le (by simp)) (mem_univ x),
      show ϖ x (stdBasis (k + 1)) = f x from rfl, hGeq x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun : (fun z => η z (Fin.removeNth j (stdBasis (k + 1)))) =
        fun z => (-1 : ℝ) ^ (j : ℕ) * G j z := funext fun z => hηval z j
    rw [hfun, fderiv_const_mul ((hGs j).differentiable (by simp) x)]
    rw [smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow]
    norm_num

end ModelForms

section Gluing

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (d : W →ₗ[ℝ] V) (J : V →ₗ[ℝ] ℝ) {ι : Type*} (S : ι → Submodule ℝ V)

/-- Two pieces `S i`, `S j` overlap if their intersection contains an element with nonzero
integral. -/
def PiecesOverlap (i j : ι) : Prop :=
  ∃ v ∈ S i ⊓ S j, J v ≠ 0

/-- Along a chain of overlapping pieces, elements of the end pieces with equal integrals differ
by an element of the range of `d`. -/
theorem sub_mem_range_of_reflTransGen
    (hlocal : ∀ i, ∀ v ∈ S i, J v = 0 → v ∈ LinearMap.range d) {i j : ι}
    (hij : Relation.ReflTransGen (PiecesOverlap J S) i j) :
    ∀ u ∈ S i, ∀ w ∈ S j, J u = J w → u - w ∈ LinearMap.range d := by
  induction hij with
  | refl =>
    intro u hu w hw huw
    exact hlocal i (u - w) (Submodule.sub_mem _ hu hw) (by rw [map_sub, huw, sub_self])
  | @tail j k _ hjk ih =>
    obtain ⟨v, hv, hJv⟩ := hjk
    intro u hu w hw huw
    set v' : V := (J u / J v) • v with hv'
    have hv'j : v' ∈ S j := Submodule.smul_mem _ _ (Submodule.mem_inf.1 hv).1
    have hv'k : v' ∈ S k := Submodule.smul_mem _ _ (Submodule.mem_inf.1 hv).2
    have hJv' : J v' = J u := by
      rw [hv', map_smul, smul_eq_mul, div_mul_cancel₀ _ hJv]
    have h1 := ih u hu v' hv'j hJv'.symm
    have h2 := hlocal k (v' - w) (Submodule.sub_mem _ hv'k hw)
      (by rw [map_sub, hJv', huw, sub_self])
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- **Gluing lemma.** Let `J : V → ℝ` vanish on the range of `d`. If `V` is spanned by pieces
`S i` on which every element with zero integral is in the range of `d`, and any two pieces are
joined by a chain of overlapping pieces, then every element with zero integral is in the range
of `d`. -/
theorem mem_range_of_integral_eq_zero_of_cover
    (hcover : ⨆ i, S i = ⊤)
    (hlocal : ∀ i, ∀ v ∈ S i, J v = 0 → v ∈ LinearMap.range d)
    (hconn : ∀ i j, Relation.ReflTransGen (PiecesOverlap J S) i j)
    (v : V) (hv : J v = 0) : v ∈ LinearMap.range d := by
  by_cases hall : ∀ i, ∀ u ∈ S i, J u = 0
  · have hmem : v ∈ ⨆ i, S i := by rw [hcover]; exact Submodule.mem_top
    refine Submodule.iSup_induction S (motive := fun x => x ∈ LinearMap.range d) hmem ?_ ?_ ?_
    · exact fun i x hx => hlocal i x hx (hall i x hx)
    · exact Submodule.zero_mem _
    · exact fun x y hx hy => Submodule.add_mem _ hx hy
  · push Not at hall
    obtain ⟨i₀, e, he, hJe⟩ := hall
    set e' : V := (J e)⁻¹ • e with he'
    have he'mem : e' ∈ S i₀ := Submodule.smul_mem _ _ he
    have hJe' : J e' = 1 := by rw [he', map_smul, smul_eq_mul, inv_mul_cancel₀ hJe]
    have hmem : v ∈ ⨆ i, S i := by rw [hcover]; exact Submodule.mem_top
    have key : v - J v • e' ∈ LinearMap.range d := by
      refine Submodule.iSup_induction S (motive := fun x => x - J x • e' ∈ LinearMap.range d) hmem
        ?_ ?_ ?_
      · intro i x hx
        exact sub_mem_range_of_reflTransGen d J S hlocal (hconn i i₀) x hx (J x • e')
          (Submodule.smul_mem _ _ he'mem) (by rw [map_smul, hJe', smul_eq_mul, mul_one])
      · simp
      · intro x y hx hy
        have h := Submodule.add_mem _ hx hy
        rw [map_add, add_smul]
        convert h using 1
        abel
    rwa [hv, zero_smul, sub_zero] at key

end Gluing

section GeomCover

open Manifold MeasureTheory Bundle Set Filter
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

theorem contMDiff_smoothScale_section (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (α : DifferentialForm I M k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (f x • α x)) := by
  intro x₀
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  rw [Bundle.Trivialization.contMDiffAt_section_iff e hx₀]
  have hs' : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (fun x => (e ⟨x, α x⟩).2) x₀ :=
    (Bundle.Trivialization.contMDiffAt_section_iff e hx₀).mp (α.contMDiff_toFun x₀)
  refine ((hf x₀).smul hs').congr_of_eventuallyEq ?_
  exact eventually_of_mem (e.open_baseSet.mem_nhds hx₀)
    (fun x hx => (e.linear ℝ hx).map_smul (f x) (α x))

/-- A differential form multiplied by a smooth function. -/
def smoothScaleForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : DifferentialForm I M k) :
    DifferentialForm I M k :=
  ⟨fun x => f x • α x, contMDiff_smoothScale_section f hf α⟩

theorem smoothScaleForm_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (α : DifferentialForm I M k) (x : M) : smoothScaleForm f hf α x = f x • α x :=
  rfl

/-- The closed support of a differential form. -/
def formTSupport (α : DifferentialForm I M k) : Set M :=
  closure {x | α x ≠ 0}

theorem formTSupport_smoothScaleForm_subset (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (α : DifferentialForm I M k) : formTSupport (smoothScaleForm f hf α) ⊆ tsupport f := by
  refine closure_mono fun x hx => ?_
  intro h0
  apply hx
  show f x • α x = 0
  rw [h0, zero_smul]

end Scale

section Bump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every nonempty open set carries a top form with closed support inside it and positive
integral (a bump function times the metric volume form). -/
theorem exists_form_formTSupport_subset_integral_pos (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) {W : Set M} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ α : DifferentialForm I M n, formTSupport α ⊆ W ∧ 0 < integralTopForm g o α := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨φ, -, hφW⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.1
    (hW.mem_nhds hc)
  have hφs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ : M → ℝ) := φ.contMDiff
  refine ⟨smoothScaleForm φ hφs (metricVolumeForm g o),
    (formTSupport_smoothScaleForm_subset _ hφs _).trans hφW, ?_⟩
  have hd : ∀ x, topFormDensity g o (smoothScaleForm φ hφs (metricVolumeForm g o)) x = φ x :=
    fun x => topFormDensity_eq_of_eq_smul g o _ x (φ x) (by
      rw [smoothScaleForm_apply, metricVolumeForm_apply])
  unfold integralTopForm
  simp only [hd]
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := c) hφs.continuous
    (HasCompactSupport.of_compactSpace _) (fun x => φ.nonneg) (by rw [φ.eq_one]; exact one_ne_zero)

end Bump

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

variable (I M k) in
/-- The forms whose closed support lies in `U`. -/
def formsSupportedIn (U : Set M) : Submodule ℝ (DifferentialForm I M k) where
  carrier := {α | formTSupport α ⊆ U}
  add_mem' {α β} hα hβ := by
    refine (closure_mono ?_).trans (closure_union.subset.trans (union_subset hα hβ))
    intro x hx
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    apply hx
    show α x + β x = 0
    rw [h.1, h.2, add_zero]
  zero_mem' := by
    show closure {x | (0 : DifferentialForm I M k) x ≠ 0} ⊆ U
    have h : {x | (0 : DifferentialForm I M k) x ≠ 0} = ∅ := by
      ext x
      simp
    rw [h, closure_empty]
    exact empty_subset _
  smul_mem' c α hα := by
    refine (closure_mono fun x hx => ?_).trans hα
    intro h0
    apply hx
    show c • α x = 0
    rw [h0, smul_zero]

theorem mem_formsSupportedIn {U : Set M} {α : DifferentialForm I M k} :
    α ∈ formsSupportedIn I M k U ↔ formTSupport α ⊆ U :=
  Iff.rfl

theorem differentialForm_finset_sum_apply {ι : Type*} (T : Finset ι)
    (β : ι → DifferentialForm I M k) (x : M) : (∑ i ∈ T, β i) x = ∑ i ∈ T, β i x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DifferentialForm.add_apply, ih]

/-- On a compact manifold, the forms supported in the members of an open cover span all forms
(partition of unity). -/
theorem iSup_formsSupportedIn_eq_top [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    {ι : Type*} (U : ι → Set M) (hUo : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ⨆ i, formsSupportedIn I M k (U i) = ⊤ := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUo
    (by rw [hcov])
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  set T := hfin.toFinset
  rw [eq_top_iff]
  intro α _
  have hα : α = ∑ i ∈ T, smoothScaleForm (ρ i) (ρ i).contMDiff α := by
    apply ContMDiffSection.ext
    intro x
    rw [differentialForm_finset_sum_apply]
    simp only [smoothScaleForm_apply]
    rw [← Finset.sum_smul]
    have h1 : ∑ i ∈ T, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_support_subset (fun i => ρ i x)]
      · exact ρ.sum_eq_one (mem_univ x)
      · intro i hi
        rw [Set.Finite.coe_toFinset]
        exact ⟨x, hi⟩
    rw [h1, one_smul]
  rw [hα]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  exact (formTSupport_smoothScaleForm_subset _ _ _).trans (hρ i)

/-- In a connected space, the intersection graph of an open cover by nonempty sets is
connected. -/
theorem reflTransGen_of_openCover {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    (hcov : ⋃ i, U i = univ) (R : ι → ι → Prop) (hR : ∀ i j, (U i ∩ U j).Nonempty → R i j)
    (i j : ι) : Relation.ReflTransGen R i j := by
  by_contra hij
  set A := ⋃ (l : ι) (_ : Relation.ReflTransGen R i l), U l with hA_def
  set B := ⋃ (l : ι) (_ : ¬ Relation.ReflTransGen R i l), U l with hB_def
  have hA : IsOpen A := isOpen_iUnion fun l => isOpen_iUnion fun _ => hUo l
  have hB : IsOpen B := isOpen_iUnion fun l => isOpen_iUnion fun _ => hUo l
  have hAB : univ ⊆ A ∪ B := by
    intro x _
    have hx : x ∈ ⋃ l, U l := by rw [hcov]; exact mem_univ x
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    by_cases h : Relation.ReflTransGen R i l
    · exact Or.inl (mem_iUnion₂.2 ⟨l, h, hl⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨l, h, hl⟩)
  have hAne : (univ ∩ A).Nonempty :=
    ⟨(hUne i).some, mem_univ _, mem_iUnion₂.2 ⟨i, Relation.ReflTransGen.refl, (hUne i).some_mem⟩⟩
  have hBne : (univ ∩ B).Nonempty :=
    ⟨(hUne j).some, mem_univ _, mem_iUnion₂.2 ⟨j, hij, (hUne j).some_mem⟩⟩
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_univ A B hA hB hAB hAne hBne
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxA
  obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hxB
  exact hm (hl.tail (hR l m ⟨x, hxl, hxm⟩))

end Cover

end GeomCover

section TopIntegral

open Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {n : ℕ}

omit [Nontrivial E] [T2Space M] [CompactSpace M] in
/-- Every top-degree form is closed: an `(n+2)`-form on an `(n+1)`-dimensional manifold
vanishes. -/
theorem exteriorDerivative_eq_zero_of_top (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M (n + 1)) : exteriorDerivative α = 0 := by
  ext x v
  have hdim : Module.finrank ℝ (TangentSpace I x) = n + 1 := o.dimension_eq
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have h2 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at h2
    omega
  exact (exteriorDerivative α x).toAlternatingMap.map_linearDependent v hv

variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))

/-- Integration of top forms as a linear map. -/
def integralTopFormLinear : DifferentialForm I M (n + 1) →ₗ[ℝ] ℝ where
  toFun := integralTopForm g o
  map_add' := integralTopForm_add_of_compactSpace g o
  map_smul' r α := by
    rw [integralTopForm_smul, smul_eq_mul, RingHom.id_apply]

omit [I.Boundaryless] in
theorem integralTopFormLinear_apply (α : DifferentialForm I M (n + 1)) :
    integralTopFormLinear g o α = integralTopForm g o α :=
  rfl

/-- A closed top form with zero de Rham class has zero integral (Stokes). -/
theorem integralTopForm_eq_zero_of_closedFormToDeRham_eq_zero
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker)
    (h : closedFormToDeRham (n + 1) α = 0) :
    integralTopForm g o (α : DifferentialForm I M (n + 1)) = 0 := by
  obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff n α 0).1 (by rw [h, map_zero])
  have hα : (α : DifferentialForm I M (n + 1)) = exteriorDerivative γ := by
    rw [hγ, ZeroMemClass.coe_zero, sub_zero]
  rw [hα]
  exact integralTopForm_exteriorDerivative_eq_zero g o γ

/-- Integration descends to top-degree de Rham cohomology. -/
def integralDeRham : deRhamCohomology (IM := I) (M := M) (n + 1) →ₗ[ℝ] ℝ :=
  (LinearMap.ker (closedFormToDeRham (I := I) (M := M) (n + 1))).liftQ
      ((integralTopFormLinear g o) ∘ₗ
        (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker.subtype)
      (fun α hα => LinearMap.mem_ker.2
        (integralTopForm_eq_zero_of_closedFormToDeRham_eq_zero g o α (LinearMap.mem_ker.1 hα))) ∘ₗ
    ((closedFormToDeRham (n + 1)).quotKerEquivOfSurjective
      (closedFormToDeRham_surjective (n + 1))).symm.toLinearMap

/-- The value of the integration map on the class of a closed form is its integral. -/
theorem integralDeRham_closedFormToDeRham
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker) :
    integralDeRham g o (closedFormToDeRham (n + 1) α) =
      integralTopForm g o (α : DifferentialForm I M (n + 1)) := by
  rw [integralDeRham, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The integral of the metric volume form is the (positive) total volume. -/
theorem integralTopForm_metricVolumeForm :
    integralTopForm g o (metricVolumeForm g o) =
      (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ := by
  have h1 : ∀ x, topFormDensity g o (metricVolumeForm g o) x = 1 := fun x => by
    rw [topFormDensity_volumeForm]
    rfl
  unfold integralTopForm
  simp only [h1, integral_const, smul_eq_mul, mul_one]

omit [I.Boundaryless] in
theorem integralTopForm_metricVolumeForm_pos [Nonempty M] :
    0 < integralTopForm g o (metricVolumeForm g o) := by
  rw [integralTopForm_metricVolumeForm]
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  rw [measureReal_def]
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty)
    (isCompact_univ.measure_lt_top).ne

/-- On a nonempty compact oriented manifold, integration is onto `ℝ`. -/
theorem integralDeRham_surjective [Nonempty M] :
    Function.Surjective (integralDeRham (I := I) (M := M) g o) := by
  intro r
  set c := integralTopForm g o (metricVolumeForm g o)
  have hc : c ≠ 0 := (integralTopForm_metricVolumeForm_pos g o).ne'
  let η : DifferentialForm I M (n + 1) := (r / c) • metricVolumeForm g o
  have hη : η ∈ (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker :=
    LinearMap.mem_ker.2 (exteriorDerivative_eq_zero_of_top o η)
  refine ⟨closedFormToDeRham (n + 1) ⟨η, hη⟩, ?_⟩
  rw [integralDeRham_closedFormToDeRham]
  change integralTopForm g o ((r / c) • metricVolumeForm g o) = r
  rw [integralTopForm_smul]
  exact div_mul_cancel₀ r hc

/-- Integration on top-degree cohomology is injective exactly when every top form with zero
integral is exact. -/
theorem integralDeRham_injective_iff :
    Function.Injective (integralDeRham (I := I) (M := M) g o) ↔
      ∀ α : DifferentialForm I M (n + 1), integralTopForm g o α = 0 →
        ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α := by
  constructor
  · intro hinj α hα
    have hαk : α ∈ (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker :=
      LinearMap.mem_ker.2 (exteriorDerivative_eq_zero_of_top o α)
    have h0 : closedFormToDeRham (n + 1) ⟨α, hαk⟩ = closedFormToDeRham (n + 1) 0 := by
      apply hinj
      rw [integralDeRham_closedFormToDeRham, map_zero, map_zero]
      exact hα
    obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff n _ _).1 h0
    exact ⟨γ, by rw [hγ, ZeroMemClass.coe_zero, sub_zero]⟩
  · intro h
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective (I := I) (M := M) (n + 1) x
    rw [integralDeRham_closedFormToDeRham] at hx
    obtain ⟨γ, hγ⟩ := h α hx
    rw [← map_zero (closedFormToDeRham (I := I) (M := M) (n + 1))]
    exact (closedFormToDeRham_eq_iff n α 0).2 ⟨γ, by rw [hγ, ZeroMemClass.coe_zero, sub_zero]⟩

/-- The isomorphism `H^{n+1}_{dR}(M) ≃ ℝ` given by integration, **assuming** the remaining
analytic input that every top form with zero integral is exact (the compactly supported
Poincaré lemma and the gluing argument on connected `M`, not yet formalized). -/
def deRhamCohomologyTopEquivOfExact [Nonempty M]
    (hexact : ∀ α : DifferentialForm I M (n + 1), integralTopForm g o α = 0 →
      ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α) :
    deRhamCohomology (IM := I) (M := M) (n + 1) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (integralDeRham g o)
    ⟨(integralDeRham_injective_iff g o).2 hexact, integralDeRham_surjective g o⟩

theorem deRhamCohomologyTopEquivOfExact_closedFormToDeRham [Nonempty M]
    (hexact : ∀ α : DifferentialForm I M (n + 1), integralTopForm g o α = 0 →
      ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker) :
    deRhamCohomologyTopEquivOfExact g o hexact (closedFormToDeRham (n + 1) α) =
      integralTopForm g o (α : DifferentialForm I M (n + 1)) :=
  integralDeRham_closedFormToDeRham g o α

/-- Injectivity of integration on top-degree cohomology from a cover of the top forms by pieces
(in the application: forms supported in chart boxes, via a partition of unity) on which the
compactly supported Poincaré lemma holds, with a connected overlap graph. -/
theorem integralDeRham_injective_of_cover {ι : Type*}
    (S : ι → Submodule ℝ (DifferentialForm I M (n + 1))) (hcover : ⨆ i, S i = ⊤)
    (hlocal : ∀ i, ∀ α ∈ S i, integralTopForm g o α = 0 →
      ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α)
    (hconn : ∀ i j, Relation.ReflTransGen (PiecesOverlap (integralTopFormLinear g o) S) i j) :
    Function.Injective (integralDeRham (I := I) (M := M) g o) := by
  refine (integralDeRham_injective_iff g o).2 fun α hα => ?_
  have h := mem_range_of_integral_eq_zero_of_cover
    (exteriorDerivativeLinearMap (IM := I) (M := M) n) (integralTopFormLinear g o) S hcover
    (fun i v hv hJ => by
      obtain ⟨γ, hγ⟩ := hlocal i v hv hJ
      exact LinearMap.mem_range.2 ⟨γ, hγ⟩)
    hconn α hα
  obtain ⟨γ, hγ⟩ := LinearMap.mem_range.1 h
  exact ⟨γ, hγ⟩

/-- The isomorphism `H^{n+1}_{dR}(M) ≃ ℝ` given by integration, from a cover as in
`integralDeRham_injective_of_cover`. -/
def deRhamCohomologyTopEquivOfCover [Nonempty M] {ι : Type*}
    (S : ι → Submodule ℝ (DifferentialForm I M (n + 1))) (hcover : ⨆ i, S i = ⊤)
    (hlocal : ∀ i, ∀ α ∈ S i, integralTopForm g o α = 0 →
      ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α)
    (hconn : ∀ i j, Relation.ReflTransGen (PiecesOverlap (integralTopFormLinear g o) S) i j) :
    deRhamCohomology (IM := I) (M := M) (n + 1) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (integralDeRham g o)
    ⟨integralDeRham_injective_of_cover g o S hcover hlocal hconn, integralDeRham_surjective g o⟩

theorem deRhamCohomologyTopEquivOfCover_closedFormToDeRham [Nonempty M] {ι : Type*}
    (S : ι → Submodule ℝ (DifferentialForm I M (n + 1))) (hcover : ⨆ i, S i = ⊤)
    (hlocal : ∀ i, ∀ α ∈ S i, integralTopForm g o α = 0 →
      ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α)
    (hconn : ∀ i j, Relation.ReflTransGen (PiecesOverlap (integralTopFormLinear g o) S) i j)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker) :
    deRhamCohomologyTopEquivOfCover g o S hcover hlocal hconn (closedFormToDeRham (n + 1) α) =
      integralTopForm g o (α : DifferentialForm I M (n + 1)) :=
  integralDeRham_closedFormToDeRham g o α

/-- **Reduction of the top-degree de Rham theorem to the local Poincaré lemma.** On a connected
compact oriented manifold, integration on `H^{n+1}_{dR}` is injective as soon as the local
statement holds on the members of some open cover by nonempty sets: every top form with closed
support in `U i` and integral zero is exact. (Partition of unity, bump forms on overlaps and the
connectedness chain are proved here; the local statement on chart boxes is the transfer of
`exists_extDeriv_eq_of_integral_eq_zero` through a chart, not done here.) -/
theorem integralDeRham_injective_of_openCover [ConnectedSpace M] {ι : Type*} (U : ι → Set M)
    (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty) (hcov : ⋃ i, U i = Set.univ)
    (hlocal : ∀ i (α : DifferentialForm I M (n + 1)), formTSupport α ⊆ U i →
      integralTopForm g o α = 0 → ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α) :
    Function.Injective (integralDeRham (I := I) (M := M) g o) :=
  integralDeRham_injective_of_cover g o (fun i => formsSupportedIn I M (n + 1) (U i))
    (iSup_formsSupportedIn_eq_top U hUo hcov)
    (fun i α hα hJ => hlocal i α hα hJ)
    (fun i j => reflTransGen_of_openCover U hUo hUne hcov _ (fun i j hij => by
      obtain ⟨α, hαW, hαpos⟩ :=
        exists_form_formTSupport_subset_integral_pos g o ((hUo i).inter (hUo j)) hij
      exact ⟨α, Submodule.mem_inf.2 ⟨hαW.trans Set.inter_subset_left,
        hαW.trans Set.inter_subset_right⟩, hαpos.ne'⟩) i j)

/-- The isomorphism `H^{n+1}_{dR}(M) ≃ ℝ` given by integration on a connected compact oriented
manifold, from the local Poincaré property on an open cover (see
`integralDeRham_injective_of_openCover`). -/
def deRhamCohomologyTopEquivOfOpenCover [ConnectedSpace M] {ι : Type*} (U : ι → Set M)
    (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty) (hcov : ⋃ i, U i = Set.univ)
    (hlocal : ∀ i (α : DifferentialForm I M (n + 1)), formTSupport α ⊆ U i →
      integralTopForm g o α = 0 → ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α) :
    deRhamCohomology (IM := I) (M := M) (n + 1) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (integralDeRham g o)
    ⟨integralDeRham_injective_of_openCover g o U hUo hUne hcov hlocal,
      integralDeRham_surjective g o⟩

theorem deRhamCohomologyTopEquivOfOpenCover_closedFormToDeRham [ConnectedSpace M] {ι : Type*}
    (U : ι → Set M) (hUo : ∀ i, IsOpen (U i)) (hUne : ∀ i, (U i).Nonempty)
    (hcov : ⋃ i, U i = Set.univ)
    (hlocal : ∀ i (α : DifferentialForm I M (n + 1)), formTSupport α ⊆ U i →
      integralTopForm g o α = 0 → ∃ γ : DifferentialForm I M n, exteriorDerivative γ = α)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) (n + 1)).ker) :
    deRhamCohomologyTopEquivOfOpenCover g o U hUo hUne hcov hlocal
        (closedFormToDeRham (n + 1) α) =
      integralTopForm g o (α : DifferentialForm I M (n + 1)) :=
  integralDeRham_closedFormToDeRham g o α

end TopIntegral

end IndexTheory.DeRham
