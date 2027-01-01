import Continuation.DiracH1GraphMollifier.DifferentiatedWeakEquation
import Continuation.DiracH2GraphMollifier.WeakCoefficientProduct
import Continuation.DiracWeakCutoff.WeakPartialAdd

/-! Ordered second differentiation of the genuine first-order weak equation.
The second derivatives are supplied weak jets of the original L2 entries.
No symmetry of rough mixed partials is assumed. -/

noncomputable section
namespace IndexTheory.Index.WeakJetLinear
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Subtract actual vector-valued L2 weak jets, after testing by every real
continuous linear functional. Integrability comes from the given L2 classes. -/
theorem sub (i : Fin d) {u v du dv : E → W}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hdu : MemLp du 2 volume) (hdv : MemLp dv 2 volume)
    (hwu : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (du x)) (fun x => L (u x)) Set.univ)
    (hwv : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (dv x)) (fun x => L (v x)) Set.univ) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (du x - dv x)) (fun x => L (u x - v x)) Set.univ := by
  intro L
  have hloc {f : E → W} (hf : MemLp f 2 volume) :
      LocallyIntegrable (fun x => L (f x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using
      (HermitianSectionH1.clm_memLp L hf).locallyIntegrable (by norm_num)
  have hneg : DeGiorgi.HasWeakPartialDeriv i
      (fun x => -L (dv x)) (fun x => -L (v x)) Set.univ := by
    intro φ hφ hc hs
    simpa only [neg_mul, integral_neg, neg_neg] using
      congrArg Neg.neg (hwv L φ hφ hc hs)
  have h := (hwu L).add_of_locallyIntegrable hneg
    (hloc hu) (hloc hv).neg (hloc hdu) (hloc hdv).neg
  simpa only [map_sub, sub_eq_add_neg, map_add, map_neg] using h

/-- Finite sums of actual vector-valued L2 weak jets use the public PC/GC
scalar weak-derivative API without replacing their representatives. -/
theorem sum {ι : Type*} [Fintype ι] (i : Fin d) {u du : ι → E → W}
    (hu : ∀ k, MemLp (u k) 2 volume) (hdu : ∀ k, MemLp (du k) 2 volume)
    (hw : ∀ k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (du k x)) (fun x => L (u k x)) Set.univ) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (∑ k, du k x)) (fun x => L (∑ k, u k x)) Set.univ := by
  intro L
  have hloc {f : E → W} (hf : MemLp f 2 volume) :
      LocallyIntegrable (fun x => L (f x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using
      (HermitianSectionH1.clm_memLp L hf).locallyIntegrable (by norm_num)
  have hsum (s : Finset ι) : DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (∑ k ∈ s, du k x)) (fun x => L (∑ k ∈ s, u k x)) Set.univ := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro φ hφ hc hs
      simp
    | @insert k s hk ih =>
      have h := (hw k L).add_of_locallyIntegrable ih
        (hloc (hu k)) (hloc (memLp_finsetSum s (fun k _ => hu k)))
        (hloc (hdu k)) (hloc (memLp_finsetSum s (fun k _ => hdu k)))
      simpa only [Finset.sum_insert hk, map_add] using h
  exact hsum Finset.univ

end IndexTheory.Index.WeakJetLinear

namespace IndexTheory.Index.SecondDifferentiatedWeakEquation
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open FirstOrderGraphMollification WeakCoefficientProduct
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- The actual first differentiated right-hand side, with its derivative
order encoded by `i`. -/
def firstRhs (i : Fin d) (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Fi : Lp W 2 (volume : Measure E)) : E → W := fun x =>
  Fi x - (∑ r, (fderiv ℝ (a r) x (dirs i)) (Uj r x)) -
    (fderiv ℝ b x (dirs i)) (U x)

/-- The outer `j` partial of `firstRhs i`: `Urj r` is the outer `j`
weak partial of `Uj r`. Neither order is silently interchanged. -/
def firstRhsPartial (i j : Fin d)
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Urj : Fin d → Lp V 2 (volume : Measure E))
    (Fij : Lp W 2 (volume : Measure E)) : E → W := fun x =>
  Fij x - (∑ r, (
    (fderiv ℝ (fun y => fderiv ℝ (a r) y (dirs i)) x (dirs j)) (Uj r x) +
      (fderiv ℝ (a r) x (dirs i)) (Urj r x))) -
    ((fderiv ℝ (fun y => fderiv ℝ b y (dirs i)) x (dirs j)) (U x) +
      (fderiv ℝ b x (dirs i)) (Uj j x))

/-- Both the original first differentiated source and its actual ordered
partial are L2; all coefficient bounds follow from smooth compact support. -/
theorem memLp_firstRhs_and_partial (i j : Fin d)
    (U : Lp V 2 (volume : Measure E)) (Uj Urj : Fin d → Lp V 2 (volume : Measure E))
    (Fi Fij : Lp W 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    MemLp (firstRhs i a b U Uj Fi) 2 volume ∧
      MemLp (firstRhsPartial i j a b U Uj Urj Fij) 2 volume := by
  have ha' (r : Fin d) : ContDiff ℝ ∞ (fun x => fderiv ℝ (a r) x (dirs i)) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hb' : ContDiff ℝ ∞ (fun x => fderiv ℝ b x (dirs i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hpa (r : Fin d) := memLp_coefficient_product_and_partial j (Uj r) (Urj r)
    (ha' r) ((hac r).fderiv_apply ℝ (dirs i))
  have hpb := memLp_coefficient_product_and_partial j U (Uj j)
    hb' (hbc.fderiv_apply ℝ (dirs i))
  exact ⟨((Lp.memLp Fi).sub (memLp_finsetSum Finset.univ
    (fun r _ => (hpa r).1))).sub hpb.1,
    ((Lp.memLp Fij).sub (memLp_finsetSum Finset.univ
      (fun r _ => (hpa r).2))).sub hpb.2⟩

/-- The actual weak partial of the differentiated source is its ordered
product-rule expression. The input hypotheses are only the displayed weak
jets of `U`, of its first jets, and of `Fi`. -/
theorem hasWeakPartialDeriv_firstRhs
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (i j : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj Urj : Fin d → Lp V 2 (volume : Measure E))
    (Fi Fij : Lp W 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hUj : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Urj r x)) (fun x => L (Uj r x)) Set.univ)
    (hFi : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fij x)) (fun x => L (Fi x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (firstRhsPartial i j a b U Uj Urj Fij x))
      (fun x => L (firstRhs i a b U Uj Fi x)) Set.univ := by
  have ha' (r : Fin d) : ContDiff ℝ ∞ (fun x => fderiv ℝ (a r) x (dirs i)) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hb' : ContDiff ℝ ∞ (fun x => fderiv ℝ b x (dirs i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hpa (r : Fin d) := memLp_coefficient_product_and_partial j (Uj r) (Urj r)
    (ha' r) ((hac r).fderiv_apply ℝ (dirs i))
  have hpb := memLp_coefficient_product_and_partial j U (Uj j)
    hb' (hbc.fderiv_apply ℝ (dirs i))
  have hsa := memLp_finsetSum Finset.univ (fun r _ => (hpa r).1)
  have hsda := memLp_finsetSum Finset.univ (fun r _ => (hpa r).2)
  have hwa := WeakJetLinear.sum j (fun r => (hpa r).1) (fun r => (hpa r).2)
    (fun r => hasWeakPartialDeriv_coefficient_product j (Uj r) (Urj r) (hUj r) (ha' r))
  have hwb := hasWeakPartialDeriv_coefficient_product j U (Uj j) hU hb'
  exact WeakJetLinear.sub j ((Lp.memLp Fi).sub hsa) hpb.1
    ((Lp.memLp Fij).sub hsda) hpb.2
    (WeakJetLinear.sub j (Lp.memLp Fi) hsa (Lp.memLp Fij) hsda hFi hwa) hwb

/-- Package the first source and its outer partial in ordinary L2, with
both exact representative formulas and the true weak derivative relation. -/
theorem exists_Lp_firstRhs_and_partial
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (i j : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj Urj : Fin d → Lp V 2 (volume : Measure E))
    (Fi Fij : Lp W 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ)
    (hUj : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Urj r x)) (fun x => L (Uj r x)) Set.univ)
    (hFi : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fij x)) (fun x => L (Fi x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ G Gj : Lp W 2 (volume : Measure E),
      (⇑G =ᵐ[volume] firstRhs i a b U Uj Fi) ∧
      (⇑Gj =ᵐ[volume] firstRhsPartial i j a b U Uj Urj Fij) ∧
      ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => L (Gj x)) (fun x => L (G x)) Set.univ := by
  obtain ⟨hp, hq⟩ := memLp_firstRhs_and_partial i j U Uj Urj Fi Fij ha hac hb hbc
  refine ⟨hp.toLp _, hq.toLp _, hp.coeFn_toLp, hq.coeFn_toLp, ?_⟩
  intro L
  apply (hasWeakPartialDeriv_firstRhs i j U Uj Urj Fi Fij hU hUj hFi ha hac hb hbc L).congr_ae
  · rw [Measure.restrict_univ]
    filter_upwards [hq.coeFn_toLp] with x hx
    exact congrArg L hx
  · rw [Measure.restrict_univ]
    filter_upwards [hp.coeFn_toLp] with x hx
    exact congrArg L hx

/-- The ordered second differentiated right-hand side. `Urr r s` means
the outer `s` derivative of the first `r` derivative. The commutator has
both `Urr r j` and `Urr i r`; they are not identified. -/
def secondRhs (i j : Fin d) (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Urr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fij : Lp W 2 (volume : Measure E)) : E → W := fun x =>
  firstRhsPartial i j a b U Uj (fun r => Urr r j) Fij x -
    (∑ r, (fderiv ℝ (a r) x (dirs j)) (Urr i r x)) -
    (fderiv ℝ b x (dirs j)) (Uj i x)

/-- Twice differentiate the actual first-order weak equation with the
supplied ordered weak L2 jets. The resulting source is a genuine L2 class
with its complete coefficient-commutator formula, and solves the equation
for the actual ordered second jet. No rough mixed-partial symmetry or
approximation premise is used. -/
theorem exists_Lp_twice_differentiated_rhs
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (i j : Fin d) (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E))
    (Urr : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (F Fi Fij : Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (Uj r x)) (fun x => L (U x)) Set.univ)
    (hUU : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv s
      (fun x => L (Urr r s x)) (fun x => L (Uj r x)) Set.univ)
    (hF : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Fi x)) (fun x => L (F x)) Set.univ)
    (hFi : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fij x)) (fun x => L (Fi x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hw : WeakEquation volume a b dirs U F) :
    ∃ H : Lp W 2 (volume : Measure E),
      (⇑H =ᵐ[volume] secondRhs i j a b U Uj Urr Fij) ∧
      WeakEquation volume a b dirs (Urr i j) H := by
  obtain ⟨G, Gj, hG, hGj, hGweak⟩ := exists_Lp_firstRhs_and_partial
    i j U Uj (fun r => Urr r j) Fi Fij (hU j) (fun r => hUU r j) hFi ha hac hb hbc
  have hwG : WeakEquation volume a b dirs (Uj i) G := by
    intro φ hφ hc
    rw [integral_congr_ae (hG.mono (fun x hx => congrArg (fun z => φ x • z) hx))]
    exact DifferentiatedWeakEquation.weakEquation_differentiated
      i U Uj F Fi hU hF ha hac hb hbc hw φ hφ hc
  obtain ⟨H, hH, hwH⟩ := DifferentiatedWeakEquation.exists_Lp_differentiated_rhs
    j (Uj i) (Urr i) G Gj (hUU i) hGweak ha hac hb hbc hwG
  refine ⟨H, ?_, hwH⟩
  filter_upwards [hH, hGj] with x hx hgx
  exact hx.trans (congrArg (fun y => y -
    (∑ r, (fderiv ℝ (a r) x (dirs j)) (Urr i r x)) -
    (fderiv ℝ b x (dirs j)) (Uj i x)) hgx)

end IndexTheory.Index.SecondDifferentiatedWeakEquation
