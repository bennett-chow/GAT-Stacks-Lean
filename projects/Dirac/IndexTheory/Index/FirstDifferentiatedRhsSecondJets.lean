import IndexTheory.Index.SecondDifferentiatedWeakEquation
import IndexTheory.Index.WeakCoefficientProduct

/-! Two ordered weak jets of the genuine first differentiated right-hand side.
All classes use the same Euclidean volume. One fixed source and compatible
families of first and second partials are constructed by `MemLp.toLp`.
No weak equation, fourth input jet or symmetry of rough mixed partials is assumed. -/

noncomputable section
namespace IndexTheory.Index.FirstDifferentiatedRhsSecondJets
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open WeakCoefficientProduct SecondDifferentiatedWeakEquation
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

/-- The four-term ordered outer `k` derivative of the `j` product partial.
`Ujk` denotes the outer `k` weak partial of `Uj`; no other order is substituted. -/
def secondProduct (j k : Fin d) (B : E → V →L[ℝ] W)
    (U Uj Uk Ujk : Lp V 2 (volume : Measure E)) : E → W := fun x =>
  (fderiv ℝ (fun y => fderiv ℝ B y (dirs j)) x (dirs k)) (U x) +
    (fderiv ℝ B x (dirs j)) (Uk x) +
    (fderiv ℝ B x (dirs k)) (Uj x) + B x (Ujk x)

/-- Compact smooth coefficients give actual L2 membership of both the first
product partial and its full four-term second product expression. -/
theorem memLp_productPartial_and_secondProduct (j k : Fin d)
    (U Uj Uk Ujk : Lp V 2 (volume : Measure E))
    {B : E → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    MemLp (fun x => (fderiv ℝ B x (dirs j)) (U x) + B x (Uj x)) 2 volume ∧
      MemLp (secondProduct j k B U Uj Uk Ujk) 2 volume := by
  have hBj : ContDiff ℝ ∞ (fun x => fderiv ℝ B x (dirs j)) :=
    (hB.fderiv_right (by simp)).clm_apply contDiff_const
  have hp := memLp_coefficient_product_and_partial k U Uk hBj
    (hBc.fderiv_apply ℝ (dirs j))
  have hq := memLp_coefficient_product_and_partial k Uj Ujk hB hBc
  refine ⟨hp.1.add hq.1, ?_⟩
  refine MemLp.ae_eq ?_ (hp.2.add hq.2)
  filter_upwards [] with x
  simp only [Pi.add_apply, secondProduct, add_assoc]

/-- Differentiate the genuine first weak product partial once more. Only
`D_k U = Uk` and `D_k Uj = Ujk` are used; no mixed-partial equality is required. -/
theorem hasWeakPartialDeriv_productPartial
    [FiniteDimensional ℝ V] [CompleteSpace W] (j k : Fin d)
    (U Uj Uk Ujk : Lp V 2 (volume : Measure E))
    (hUk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Uk x)) (fun x => L (U x)) Set.univ)
    (hUjk : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Ujk x)) (fun x => L (Uj x)) Set.univ)
    {B : E → V →L[ℝ] W} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (secondProduct j k B U Uj Uk Ujk x))
      (fun x => L ((fderiv ℝ B x (dirs j)) (U x) + B x (Uj x))) Set.univ := by
  have hBj : ContDiff ℝ ∞ (fun x => fderiv ℝ B x (dirs j)) :=
    (hB.fderiv_right (by simp)).clm_apply contDiff_const
  have hp := memLp_coefficient_product_and_partial k U Uk hBj
    (hBc.fderiv_apply ℝ (dirs j))
  have hq := memLp_coefficient_product_and_partial k Uj Ujk hB hBc
  have h := weak_add k hp.1 hq.1 hp.2 hq.2
    (hasWeakPartialDeriv_coefficient_product k U Uk hUk hBj)
    (hasWeakPartialDeriv_coefficient_product k Uj Ujk hUjk hB)
  simpa only [secondProduct, add_assoc] using h

/-- The outer `k` partial of `firstRhsPartial i j`. Expanding `secondProduct`
gives the four required principal terms with coefficient orders `ijk`, `ij`,
`ik`, `i`, and the corresponding four zero-order terms. -/
def firstRhsSecondPartial (i j k : Fin d)
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fijk : Lp W 2 (volume : Measure E)) : E → W := fun x =>
  Fijk x - (∑ r, secondProduct j k (fun y => fderiv ℝ (a r) y (dirs i))
    (U1 r) (U2 r j) (U2 r k) (U3 r j k) x) -
    secondProduct j k (fun y => fderiv ℝ b y (dirs i)) U (U1 j) (U1 k) (U2 j k) x

/-- Both the existing first source partial and its new ordered second partial
are L2 without any weak-equation or derivative-chain premise. -/
theorem memLp_firstRhsPartial_and_secondPartial (i j k : Fin d)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fij Fijk : Lp W 2 (volume : Measure E))
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    MemLp (firstRhsPartial i j a b U U1 (fun r => U2 r j) Fij) 2 volume ∧
      MemLp (firstRhsSecondPartial i j k a b U U1 U2 U3 Fijk) 2 volume := by
  have ha' (r : Fin d) : ContDiff ℝ ∞ (fun x => fderiv ℝ (a r) x (dirs i)) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hb' : ContDiff ℝ ∞ (fun x => fderiv ℝ b x (dirs i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hpa (r : Fin d) := memLp_productPartial_and_secondProduct j k
    (U1 r) (U2 r j) (U2 r k) (U3 r j k) (ha' r) ((hac r).fderiv_apply ℝ (dirs i))
  have hpb := memLp_productPartial_and_secondProduct j k U (U1 j) (U1 k) (U2 j k)
    hb' (hbc.fderiv_apply ℝ (dirs i))
  exact ⟨((Lp.memLp Fij).sub (memLp_finsetSum Finset.univ
    (fun r _ => (hpa r).1))).sub hpb.1,
    ((Lp.memLp Fijk).sub (memLp_finsetSum Finset.univ
      (fun r _ => (hpa r).2))).sub hpb.2⟩

/-- The genuine ordered second weak partial of the first differentiated RHS.
All rough weak derivatives used are explicitly supplied in their original order. -/
theorem hasWeakPartialDeriv_firstRhsPartial
    [FiniteDimensional ℝ V] [CompleteSpace W] (i j k : Fin d)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fij Fijk : Lp W 2 (volume : Measure E))
    (hU : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U1 k x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U2 r k x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 r j k x)) (fun x => L (U2 r j x)) Set.univ)
    (hFij : ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Fijk x)) (fun x => L (Fij x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (firstRhsSecondPartial i j k a b U U1 U2 U3 Fijk x))
      (fun x => L (firstRhsPartial i j a b U U1 (fun r => U2 r j) Fij x)) Set.univ := by
  have ha' (r : Fin d) : ContDiff ℝ ∞ (fun x => fderiv ℝ (a r) x (dirs i)) :=
    ((ha r).fderiv_right (by simp)).clm_apply contDiff_const
  have hb' : ContDiff ℝ ∞ (fun x => fderiv ℝ b x (dirs i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hpa (r : Fin d) := memLp_productPartial_and_secondProduct j k
    (U1 r) (U2 r j) (U2 r k) (U3 r j k) (ha' r) ((hac r).fderiv_apply ℝ (dirs i))
  have hpb := memLp_productPartial_and_secondProduct j k U (U1 j) (U1 k) (U2 j k)
    hb' (hbc.fderiv_apply ℝ (dirs i))
  have hsa := memLp_finsetSum Finset.univ (fun r _ => (hpa r).1)
  have hsda := memLp_finsetSum Finset.univ (fun r _ => (hpa r).2)
  have hwa := WeakJetLinear.sum k (fun r => (hpa r).1) (fun r => (hpa r).2)
    (fun r => hasWeakPartialDeriv_productPartial j k (U1 r) (U2 r j) (U2 r k)
      (U3 r j k) (hU1 r) (hU2 r) (ha' r) ((hac r).fderiv_apply ℝ (dirs i)))
  have hwb := hasWeakPartialDeriv_productPartial j k U (U1 j) (U1 k) (U2 j k)
    hU (hU1 j) hb' (hbc.fderiv_apply ℝ (dirs i))
  exact WeakJetLinear.sub k ((Lp.memLp Fij).sub hsa) hpb.1
    ((Lp.memLp Fijk).sub hsda) hpb.2
    (WeakJetLinear.sub k (Lp.memLp Fij) hsa (Lp.memLp Fijk) hsda hFij hwa) hwb

/-- ONE compatible L2 source and its full two ordered weak-jet families.
The fixed formula is used for each `toLp`, so the source cannot vary with
which outer derivative is being checked. -/
theorem exists_firstRhs_second_weak_jets
    [FiniteDimensional ℝ V] [CompleteSpace W] (i : Fin d)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (Fi : Lp W 2 (volume : Measure E))
    (Fij : Fin d → Lp W 2 (volume : Measure E))
    (Fijk : Fin d → Fin d → Lp W 2 (volume : Measure E))
    (hU : ∀ r (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv r
      (fun x => L (U1 r x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ r j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 r j x)) (fun x => L (U1 r x)) Set.univ)
    (hU2 : ∀ r j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 r j k x)) (fun x => L (U2 r j x)) Set.univ)
    (hFi : ∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Fij j x)) (fun x => L (Fi x)) Set.univ)
    (hFij : ∀ j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (Fijk j k x)) (fun x => L (Fij j x)) Set.univ)
    {a : Fin d → E → V →L[ℝ] W} (ha : ∀ r, ContDiff ℝ ∞ (a r))
    (hac : ∀ r, HasCompactSupport (a r))
    {b : E → V →L[ℝ] W} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ (G : Lp W 2 (volume : Measure E))
      (G1 : Fin d → Lp W 2 (volume : Measure E))
      (G2 : Fin d → Fin d → Lp W 2 (volume : Measure E)),
      (⇑G =ᵐ[volume] firstRhs i a b U U1 Fi) ∧
      (∀ j, ⇑(G1 j) =ᵐ[volume] firstRhsPartial i j a b U U1 (fun r => U2 r j) (Fij j)) ∧
      (∀ j k, ⇑(G2 j k) =ᵐ[volume] firstRhsSecondPartial i j k a b U U1 U2 U3 (Fijk j k)) ∧
      (∀ j (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun x => L (G1 j x)) (fun x => L (G x)) Set.univ) ∧
      (∀ j k (L : W →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun x => L (G2 j k x)) (fun x => L (G1 j x)) Set.univ) := by
  have hG := (memLp_firstRhs_and_partial i i U U1 (fun r => U2 r i) Fi (Fij i)
    ha hac hb hbc).1
  have hG1 (j : Fin d) := (memLp_firstRhs_and_partial i j U U1
    (fun r => U2 r j) Fi (Fij j) ha hac hb hbc).2
  have hG2 (j k : Fin d) := (memLp_firstRhsPartial_and_secondPartial i j k
    U U1 U2 U3 (Fij j) (Fijk j k) ha hac hb hbc).2
  refine ⟨hG.toLp _, fun j => (hG1 j).toLp _, fun j k => (hG2 j k).toLp _,
    hG.coeFn_toLp, fun j => (hG1 j).coeFn_toLp, fun j k => (hG2 j k).coeFn_toLp, ?_, ?_⟩
  · intro j L
    apply (hasWeakPartialDeriv_firstRhs i j U U1 (fun r => U2 r j) Fi (Fij j)
      (hU j) (fun r => hU1 r j) (hFi j) ha hac hb hbc L).congr_ae
    · rw [Measure.restrict_univ]
      filter_upwards [hG.coeFn_toLp] with x hx
      exact congrArg L hx.symm
    · rw [Measure.restrict_univ]
      filter_upwards [(hG1 j).coeFn_toLp] with x hx
      exact congrArg L hx.symm
  · intro j k L
    apply (hasWeakPartialDeriv_firstRhsPartial i j k U U1 U2 U3 (Fij j) (Fijk j k)
      (hU k) (fun r => hU1 r k) (fun r => hU2 r j k) (hFij j k) ha hac hb hbc L).congr_ae
    · rw [Measure.restrict_univ]
      filter_upwards [(hG1 j).coeFn_toLp] with x hx
      exact congrArg L hx.symm
    · rw [Measure.restrict_univ]
      filter_upwards [(hG2 j k).coeFn_toLp] with x hx
      exact congrArg L hx.symm

end IndexTheory.Index.FirstDifferentiatedRhsSecondJets
