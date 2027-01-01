import IndexTheory.Index.FirstDifferentiatedRhsSecondJets

/-! Three ordered weak jets of the genuine first differentiated RHS. The lower
three L2 classes are those supplied by the existing compatible second-jet
producer. Only a fourth ordered input jet is used; no rough derivatives are
commuted and no fifth weak input derivative is required. -/
noncomputable section
namespace IndexTheory.Index.FirstDifferentiatedRhsThirdJets
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open WeakCoefficientProduct SecondDifferentiatedWeakEquation FirstDifferentiatedRhsSecondJets
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem weak_add (i : Fin d) {u v du dv : E → W}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hdu : MemLp du 2 volume) (hdv : MemLp dv 2 volume)
    (hwu : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (du x)) (fun x => L (u x)) Set.univ)
    (hwv : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (dv x)) (fun x => L (v x)) Set.univ) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (du x + dv x)) (fun x => L (u x + v x)) Set.univ := by
  intro L
  have hloc {f : E → W} (hf : MemLp f 2 volume) :
      LocallyIntegrable (fun x => L (f x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using
      (HermitianSectionH1.clm_memLp L hf).locallyIntegrable (by norm_num)
  simpa only [Pi.add_def, map_add] using
    (hwu L).add (hwv L) (hloc hu) (hloc hv) (hloc hdu) (hloc hdv)

/-- Eight ordered product terms, grouped as the two second product rules coming
from the first product rule. Jet indices are innermost first. -/
def thirdProduct (j k l : Fin d) (B : E → V →L[ℝ] W)
    (U Uj Uk Ul Ujk Ujl Ukl Ujkl : Lp V 2 (volume : Measure E)) : E → W := fun x =>
  secondProduct k l (fun y => fderiv ℝ B y (dirs j)) U Uk Ul Ukl x +
    secondProduct k l B Uj Ujk Ujl Ujkl x

/-- The literal eight-term expansion, including multiplicities when directions
coincide. No equality of mixed rough derivatives is used. -/
theorem thirdProduct_apply (j k l : Fin d) (B : E → V →L[ℝ] W)
    (U Uj Uk Ul Ujk Ujl Ukl Ujkl : Lp V 2 (volume : Measure E)) (x : E) :
    thirdProduct j k l B U Uj Uk Ul Ujk Ujl Ukl Ujkl x =
      ((fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ B y (dirs j)) z
          (dirs k)) x (dirs l)) (U x) +
        (fderiv ℝ (fun y => fderiv ℝ B y (dirs j)) x (dirs k)) (Ul x) +
        (fderiv ℝ (fun y => fderiv ℝ B y (dirs j)) x (dirs l)) (Uk x) +
        (fderiv ℝ B x (dirs j)) (Ukl x)) +
      ((fderiv ℝ (fun y => fderiv ℝ B y (dirs k)) x (dirs l)) (Uj x) +
        (fderiv ℝ B x (dirs k)) (Ujl x) +
        (fderiv ℝ B x (dirs l)) (Ujk x) + B x (Ujkl x)) := rfl

/-- Smooth compact coefficients give genuine L2 membership of the second and
third ordered product expressions for arbitrary L2 input jets. -/
theorem memLp_secondProduct_and_thirdProduct (j k l : Fin d)
    (U Uj Uk Ul Ujk Ujl Ukl Ujkl : Lp V 2 (volume : Measure E))
    {B : E → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    MemLp (secondProduct j k B U Uj Uk Ujk) 2 volume ∧
      MemLp (thirdProduct j k l B U Uj Uk Ul Ujk Ujl Ukl Ujkl) 2 volume := by
  have hBj : ContDiff ℝ ∞ (fun x => fderiv ℝ B x (dirs j)) :=
    (hB.fderiv_right (by simp)).clm_apply contDiff_const
  have hp := memLp_productPartial_and_secondProduct k l U Uk Ul Ukl hBj
    (hBc.fderiv_apply ℝ (dirs j))
  have hq := memLp_productPartial_and_secondProduct k l Uj Ujk Ujl Ujkl hB hBc
  refine ⟨?_, hp.2.add hq.2⟩
  refine MemLp.ae_eq ?_ (hp.1.add hq.1)
  filter_upwards [] with x
  simp only [Pi.add_apply, secondProduct, add_assoc]

/-- Differentiate the actual four-term second product. Only the four displayed
outer `l` weak links are used; none are obtained by commuting rough derivatives. -/
theorem hasWeakPartialDeriv_secondProduct
    [FiniteDimensional ℝ V] [CompleteSpace W] (j k l : Fin d)
    (U Uj Uk Ul Ujk Ujl Ukl Ujkl : Lp V 2 (volume : Measure E))
    (hUl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ul x)) (fun x => L (U x)) Set.univ)
    (hUjl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ujl x)) (fun x => L (Uj x)) Set.univ)
    (hUkl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ukl x)) (fun x => L (Uk x)) Set.univ)
    (hUjkl : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Ujkl x)) (fun x => L (Ujk x)) Set.univ)
    {B : E → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (thirdProduct j k l B U Uj Uk Ul Ujk Ujl Ukl Ujkl x))
      (fun x => L (secondProduct j k B U Uj Uk Ujk x)) Set.univ := by
  have hBj : ContDiff ℝ ∞ (fun x => fderiv ℝ B x (dirs j)) :=
    (hB.fderiv_right (by simp)).clm_apply contDiff_const
  have hp := memLp_productPartial_and_secondProduct k l U Uk Ul Ukl hBj
    (hBc.fderiv_apply ℝ (dirs j))
  have hq := memLp_productPartial_and_secondProduct k l Uj Ujk Ujl Ujkl hB hBc
  have hw := weak_add l hp.1 hq.1 hp.2 hq.2
    (hasWeakPartialDeriv_productPartial k l U Uk Ul Ukl hUl hUkl hBj
      (hBc.fderiv_apply ℝ (dirs j)))
    (hasWeakPartialDeriv_productPartial k l Uj Ujk Ujl Ujkl hUjl hUjkl hB hBc)
  simpa only [thirdProduct, secondProduct, add_assoc] using hw

/-- The ordered third partial of the genuine first differentiated RHS.
The principal products use exactly fourth input jets; the zero-order product
uses only third input jets. Coefficient derivatives reach order four. -/
def firstRhsThirdPartial (i j k l : Fin d)
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fijkl : Lp W 2 (volume : Measure E)) : E → W := fun x =>
  Fijkl x - (∑ r, thirdProduct j k l (fun y => fderiv ℝ (a r) y (dirs i))
    (U1 r) (U2 r j) (U2 r k) (U2 r l) (U3 r j k) (U3 r j l) (U3 r k l)
      (U4 r j k l) x) -
    thirdProduct j k l (fun y => fderiv ℝ b y (dirs i))
      U (U1 j) (U1 k) (U1 l) (U2 j k) (U2 j l) (U2 k l) (U3 j k l) x

/-- Both adjacent RHS expressions are L2 independently of any weak-chain or
PDE hypothesis. Compact coefficient derivatives provide all multiplication bounds. -/
theorem memLp_firstRhsSecondPartial_and_thirdPartial (i j k l : Fin d)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fijk Fijkl : Lp W 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    MemLp (firstRhsSecondPartial i j k a b U U1 U2 U3 Fijk) 2 volume ∧
      MemLp (firstRhsThirdPartial i j k l a b U U1 U2 U3 U4 Fijkl) 2 volume := by
  have ha' (r : Fin d) : ContDiff ℝ ∞ (fun x => fderiv ℝ (a r) x (dirs i)) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hb' : ContDiff ℝ ∞ (fun x => fderiv ℝ b x (dirs i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hpa (r : Fin d) := memLp_secondProduct_and_thirdProduct j k l
    (U1 r) (U2 r j) (U2 r k) (U2 r l) (U3 r j k) (U3 r j l) (U3 r k l)
      (U4 r j k l) (ha' r) ((hac r).fderiv_apply ℝ (dirs i))
  have hpb := memLp_secondProduct_and_thirdProduct j k l
    U (U1 j) (U1 k) (U1 l) (U2 j k) (U2 j l) (U2 k l) (U3 j k l)
    hb' (hbc.fderiv_apply ℝ (dirs i))
  exact ⟨((Lp.memLp Fijk).sub (memLp_finsetSum Finset.univ
    (fun r _ => (hpa r).1))).sub hpb.1,
    ((Lp.memLp Fijkl).sub (memLp_finsetSum Finset.univ
      (fun r _ => (hpa r).2))).sub hpb.2⟩

/-- The third ordered weak partial of the actual first differentiated RHS.
The only fourth rough derivatives are the explicit links from `U3` to `U4`. -/
theorem hasWeakPartialDeriv_firstRhsSecondPartial
    [FiniteDimensional ℝ V] [CompleteSpace W] (i j k l : Fin d)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fijk Fijkl : Lp W 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U1 l x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U2 r l x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r s (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U3 r s l x)) (fun x => L (U2 r s x)) Set.univ)
    (hU3 : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U4 r j k l x)) (fun x => L (U3 r j k x)) Set.univ)
    (hFijk : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Fijkl x)) (fun x => L (Fijk x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (firstRhsThirdPartial i j k l a b U U1 U2 U3 U4 Fijkl x))
      (fun x => L (firstRhsSecondPartial i j k a b U U1 U2 U3 Fijk x)) Set.univ := by
  have ha' (r : Fin d) : ContDiff ℝ ∞ (fun x => fderiv ℝ (a r) x (dirs i)) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hb' : ContDiff ℝ ∞ (fun x => fderiv ℝ b x (dirs i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hpa (r : Fin d) := memLp_secondProduct_and_thirdProduct j k l
    (U1 r) (U2 r j) (U2 r k) (U2 r l) (U3 r j k) (U3 r j l) (U3 r k l)
      (U4 r j k l) (ha' r) ((hac r).fderiv_apply ℝ (dirs i))
  have hpb := memLp_secondProduct_and_thirdProduct j k l
    U (U1 j) (U1 k) (U1 l) (U2 j k) (U2 j l) (U2 k l) (U3 j k l)
    hb' (hbc.fderiv_apply ℝ (dirs i))
  have hsa := memLp_finsetSum Finset.univ (fun r _ => (hpa r).1)
  have hsda := memLp_finsetSum Finset.univ (fun r _ => (hpa r).2)
  have hwa := WeakJetLinear.sum l (fun r => (hpa r).1) (fun r => (hpa r).2)
    (fun r => hasWeakPartialDeriv_secondProduct j k l
      (U1 r) (U2 r j) (U2 r k) (U2 r l) (U3 r j k) (U3 r j l) (U3 r k l)
      (U4 r j k l) (hU1 r) (hU2 r j) (hU2 r k) (hU3 r)
      (ha' r) ((hac r).fderiv_apply ℝ (dirs i)))
  have hwb := hasWeakPartialDeriv_secondProduct j k l
    U (U1 j) (U1 k) (U1 l) (U2 j k) (U2 j l) (U2 k l) (U3 j k l)
    hU (hU1 j) (hU1 k) (hU2 j k) hb' (hbc.fderiv_apply ℝ (dirs i))
  exact WeakJetLinear.sub l ((Lp.memLp Fijk).sub hsa) hpb.1
    ((Lp.memLp Fijkl).sub hsda) hpb.2
    (WeakJetLinear.sub l (Lp.memLp Fijk) hsa (Lp.memLp Fijkl) hsda hFijk hwa) hwb

/-- ONE compatible L2 first RHS with all three ordered weak-jet families.
`G`, `G1`, and `G2` are reused from the existing second-jet producer; only `G3`
is newly constructed by `MemLp.toLp`. All four AE formulas are retained. -/
theorem exists_firstRhs_third_weak_jets
    [FiniteDimensional ℝ V] [CompleteSpace W] (i : Fin d)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fi : Lp W 2 (volume : Measure E))
    (Fij : Fin d → Lp W 2 (volume : Measure E))
    (Fijk : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (Fijkl : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 r j x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 r j k x)) (fun x => L (U2 r j x)) Set.univ)
    (hU3 : ∀ r j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U4 r j k l x)) (fun x => L (U3 r j k x)) Set.univ)
    (hFi : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fij j x)) (fun x => L (Fi x)) Set.univ)
    (hFij : ∀ j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Fijk j k x)) (fun x => L (Fij j x)) Set.univ)
    (hFijk : ∀ j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (Fijkl j k l x)) (fun x => L (Fijk j k x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ (G : Lp W 2 (volume : Measure E))
      (G1 : Fin d → Lp W 2 (volume : Measure E))
      (G2 : Fin d → Fin d → Lp W 2 (volume : Measure E))
      (G3 : Fin d → Fin d → Fin d → Lp W 2 (volume : Measure E)),
      (⇑G =ᵐ[volume] firstRhs i a b U U1 Fi) ∧
      (∀ j, ⇑(G1 j) =ᵐ[volume] firstRhsPartial i j a b U U1 (fun r => U2 r j) (Fij j)) ∧
      (∀ j k, ⇑(G2 j k) =ᵐ[volume] firstRhsSecondPartial i j k a b U U1 U2 U3 (Fijk j k)) ∧
      (∀ j k l, ⇑(G3 j k l) =ᵐ[volume]
        firstRhsThirdPartial i j k l a b U U1 U2 U3 U4 (Fijkl j k l)) ∧
      (∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun x => L (G1 j x)) (fun x => L (G x)) Set.univ) ∧
      (∀ j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun x => L (G2 j k x)) (fun x => L (G1 j x)) Set.univ) ∧
      (∀ j k l (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun x => L (G3 j k l x)) (fun x => L (G2 j k x)) Set.univ) := by
  obtain ⟨G, G1, G2, hG, hG1, hG2, hw1, hw2⟩ :=
    exists_firstRhs_second_weak_jets i U U1 U2 U3 Fi Fij Fijk
      hU hU1 hU2 hFi hFij ha hac hb hbc
  have hG3 (j k l : Fin d) := (memLp_firstRhsSecondPartial_and_thirdPartial i j k l
    U U1 U2 U3 U4 (Fijk j k) (Fijkl j k l) ha hac hb hbc).2
  refine ⟨G, G1, G2, fun j k l => (hG3 j k l).toLp _,
    hG, hG1, hG2, fun j k l => (hG3 j k l).coeFn_toLp, hw1, hw2, ?_⟩
  intro j k l L
  apply (hasWeakPartialDeriv_firstRhsSecondPartial i j k l U U1 U2 U3 U4
    (Fijk j k) (Fijkl j k l) (hU l) (fun r => hU1 r l)
    (fun r s => hU2 r s l) (fun r => hU3 r j k l) (hFijk j k l)
    ha hac hb hbc L).congr_ae
  · rw [Measure.restrict_univ]
    filter_upwards [hG2 j k] with x hx
    exact congrArg L hx.symm
  · rw [Measure.restrict_univ]
    filter_upwards [(hG3 j k l).coeFn_toLp] with x hx
    exact congrArg L hx.symm

end IndexTheory.Index.FirstDifferentiatedRhsThirdJets
