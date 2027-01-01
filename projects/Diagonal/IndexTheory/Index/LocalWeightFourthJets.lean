import IndexTheory.Index.LocalWeightThirdJets

/-! Four compatible ordered weak jets of a locally smooth scalar weight
acting on an actual L2 class. Only ordered input jets through four are used;
no global smoothness of the original weight or fifth weak derivative is assumed. -/
noncomputable section
namespace IndexTheory.Index.LocalWeightFourthJets
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
variable {d : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

omit [FiniteDimensional ℝ V] in
private theorem weak_partial_add
    (i : Fin d) (A Ai B Bi : Lp V 2 (volume : Measure E))
    (hA : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Ai x)) (fun x => L (A x)) Set.univ)
    (hB : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (Bi x)) (fun x => L (B x)) Set.univ) :
    ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((Ai + Bi) x)) (fun x => L ((A + B) x)) Set.univ := by
  intro L
  have hloc (Z : Lp V 2 (volume : Measure E)) :
      LocallyIntegrable (fun x => L (Z x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ, Function.comp_def] using
      (HermitianSectionH1.clm_memLp L (Lp.memLp Z)).locallyIntegrable (by norm_num)
  have h := (hA L).add (hB L) (hloc A) (hloc B) (hloc Ai) (hloc Bi)
  apply h.congr_ae
  · simp only [Measure.restrict_univ]
    filter_upwards [Lp.coeFn_add A B] with x hx
    change L (A x) + L (B x) = L ((A + B) x)
    rw [hx, Pi.add_apply, map_add]
  · simp only [Measure.restrict_univ]
    filter_upwards [Lp.coeFn_add Ai Bi] with x hx
    change L (Ai x) + L (Bi x) = L ((Ai + Bi) x)
    rw [hx, Pi.add_apply, map_add]

/-- The sixteen ordered terms in the fourth product jet. Indices are innermost
first; repeated directions retain all multiplicities. -/
def fourthProduct (i j k l : Fin d) (w : E → ℝ)
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E)) : E → V := fun x =>
  fderiv ℝ (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ w y (dirs i))
    z (dirs j)) t (dirs k)) x (dirs l) • U x +
  fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) z (dirs j))
    x (dirs k) • U1 l x +
  fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) z (dirs j))
    x (dirs l) • U1 k x +
  fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs j) • U2 k l x +
  fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) z (dirs k))
    x (dirs l) • U1 j x +
  fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs k) • U2 j l x +
  fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs l) • U2 j k x +
  fderiv ℝ w x (dirs i) • U3 j k l x +
  fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ w y (dirs j)) z (dirs k))
    x (dirs l) • U1 i x +
  fderiv ℝ (fun y => fderiv ℝ w y (dirs j)) x (dirs k) • U2 i l x +
  fderiv ℝ (fun y => fderiv ℝ w y (dirs j)) x (dirs l) • U2 i k x +
  fderiv ℝ w x (dirs j) • U3 i k l x +
  fderiv ℝ (fun y => fderiv ℝ w y (dirs k)) x (dirs l) • U2 i j x +
  fderiv ℝ w x (dirs k) • U3 i j l x +
  fderiv ℝ w x (dirs l) • U3 i j k x + w x • U4 i j k l x

/-- ONE compatible weighted value and ordered weak jets through four, retaining
all lower formulas, the explicit sixteen-term fourth formula and common AE
support. The original weight is assumed smooth only on the given open set. -/
theorem exists_weighted_fourth_jets
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (hU : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 i j x)) (fun x => L (U1 i x)) Set.univ)
    (hU2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (U2 i j x)) Set.univ)
    (hU3 : ∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
      (fun x => L (U4 i j k l x)) (fun x => L (U3 i j k x)) Set.univ)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) :
    ∃ P : Lp V 2 (volume : Measure E),
      ∃ Q1 : Fin d → Lp V 2 (volume : Measure E),
      ∃ Q2 : Fin d → Fin d → Lp V 2 (volume : Measure E),
      ∃ Q3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E),
      ∃ Q4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E),
      (⇑P =ᵐ[volume] fun x => w x • U x) ∧
      (∀ i, ⇑(Q1 i) =ᵐ[volume] fun x =>
        fderiv ℝ w x (dirs i) • U x + w x • U1 i x) ∧
      (∀ i j, ⇑(Q2 i j) =ᵐ[volume] fun x =>
        fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs j) • U x +
        fderiv ℝ w x (dirs i) • U1 j x +
        fderiv ℝ w x (dirs j) • U1 i x + w x • U2 i j x) ∧
      (∀ i j k, ⇑(Q3 i j k) =ᵐ[volume] fun x =>
        fderiv ℝ (fun z => fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) z (dirs j))
          x (dirs k) • U x +
        fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs j) • U1 k x +
        fderiv ℝ (fun y => fderiv ℝ w y (dirs i)) x (dirs k) • U1 j x +
        fderiv ℝ w x (dirs i) • U2 j k x +
        fderiv ℝ (fun y => fderiv ℝ w y (dirs j)) x (dirs k) • U1 i x +
        fderiv ℝ w x (dirs j) • U2 i k x +
        fderiv ℝ w x (dirs k) • U2 i j x + w x • U3 i j k x) ∧
      (∀ i j k l, ⇑(Q4 i j k l) =ᵐ[volume] fourthProduct i j k l w U U1 U2 U3 U4) ∧
      (∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
        (fun x => L (Q1 i x)) (fun x => L (P x)) Set.univ) ∧
      (∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun x => L (Q2 i j x)) (fun x => L (Q1 i x)) Set.univ) ∧
      (∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun x => L (Q3 i j k x)) (fun x => L (Q2 i j x)) Set.univ) ∧
      (∀ i j k l (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv l
        (fun x => L (Q4 i j k l x)) (fun x => L (Q3 i j k x)) Set.univ) ∧
      (∀ᵐ x ∂volume, x ∉ K → P x = 0) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → Q1 i x = 0) ∧
      (∀ i j, ∀ᵐ x ∂volume, x ∉ K → Q2 i j x = 0) ∧
      (∀ i j k, ∀ᵐ x ∂volume, x ∉ K → Q3 i j k x = 0) ∧
      (∀ i j k l, ∀ᵐ x ∂volume, x ∉ K → Q4 i j k l x = 0) := by
  obtain ⟨P, Q1, Q2, Q3, hP, hQ1, hQ2, hQ3, hwP, hw1, hw2, hsP, hs1, hs2, hs3⟩ :=
    LocalWeightThirdJets.exists_weighted_third_jets U U1 U2 U3 hU hU1 hU2
      hK hΩ hKΩ hUs hw
  have hUis (i : Fin d) : ∀ᵐ x ∂volume, x ∉ K → U1 i x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial i U (U1 i) (hU i) hK.isClosed hUs
  have hwi (i : Fin d) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (dirs i)) Ω :=
    (hw.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  choose A A1 A2 A3 hA hA1 hA2 hA3 hAw hA1w hA2w hAK hA1K hA2K hA3K using fun i =>
    LocalWeightThirdJets.exists_weighted_third_jets U U1 U2 U3 hU hU1 hU2
      hK hΩ hKΩ hUs (hwi i)
  choose B B1 B2 B3 hB hB1 hB2 hB3 hBw hB1w hB2w hBK hB1K hB2K hB3K using fun i =>
    LocalWeightThirdJets.exists_weighted_third_jets (U1 i) (U2 i) (U3 i) (U4 i)
      (hU1 i) (hU2 i) (hU3 i) hK hΩ hKΩ (hUis i) hw
  have heq (i j k : Fin d) : Q3 i j k = A2 i j k + B2 i j k := by
    apply Lp.ext
    filter_upwards [hQ3 i j k, hA2 i j k, hB2 i j k,
      Lp.coeFn_add (A2 i j k) (B2 i j k)] with x hq ha hb hs
    rw [hq, hs, Pi.add_apply, ha, hb]
    simp only [add_assoc]
  refine ⟨P, Q1, Q2, Q3, (fun i j k l => A3 i j k l + B3 i j k l),
    hP, hQ1, hQ2, hQ3, ?_, hwP, hw1, hw2, ?_, hsP, hs1, hs2, hs3, ?_⟩
  · intro i j k l
    filter_upwards [Lp.coeFn_add (A3 i j k l) (B3 i j k l), hA3 i j k l, hB3 i j k l]
      with x hs ha hb
    rw [hs, Pi.add_apply, ha, hb]
    simp only [fourthProduct, add_assoc]
  · intro i j k l L
    simpa only [heq i j k] using
      weak_partial_add l (A2 i j k) (A3 i j k l) (B2 i j k) (B3 i j k l)
        (hA2w i j k l) (hB2w i j k l) L
  · intro i j k l
    filter_upwards [Lp.coeFn_add (A3 i j k l) (B3 i j k l), hA3K i j k l, hB3K i j k l]
      with x hs ha hb
    intro hx
    rw [hs, Pi.add_apply, ha hx, hb hx, add_zero]

end IndexTheory.Index.LocalWeightFourthJets
