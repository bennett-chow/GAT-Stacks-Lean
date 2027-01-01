import IndexTheory.Index.SpinorWeightedH2Preparation4

/-! Compatible actual ordered weighted jets through order three. The original
weight need only be smooth near the common compact support; all Lp realizations
and weak derivative links are constructed from the existing second-jet producer.
No permutation of rough derivatives or fourth derivative is used. -/
noncomputable section
namespace IndexTheory.Index.LocalWeightThirdJets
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

/-- A single compatible weighted value and all ordered weak jets through order
three, with their actual eight-term product formula and the original support. -/
theorem exists_weighted_third_jets
    (U : Lp V 2 (volume : Measure E))
    (U1 : Fin d → Lp V 2 (volume : Measure E))
    (U2 : Fin d → Fin d → Lp V 2 (volume : Measure E))
    (U3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E))
    (hU : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 i j x)) (fun x => L (U1 i x)) Set.univ)
    (hU2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (U2 i j x)) Set.univ)
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) :
    ∃ P : Lp V 2 (volume : Measure E),
      ∃ Q1 : Fin d → Lp V 2 (volume : Measure E),
      ∃ Q2 : Fin d → Fin d → Lp V 2 (volume : Measure E),
      ∃ Q3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure E),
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
      (∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
        (fun x => L (Q1 i x)) (fun x => L (P x)) Set.univ) ∧
      (∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
        (fun x => L (Q2 i j x)) (fun x => L (Q1 i x)) Set.univ) ∧
      (∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
        (fun x => L (Q3 i j k x)) (fun x => L (Q2 i j x)) Set.univ) ∧
      (∀ᵐ x ∂volume, x ∉ K → P x = 0) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → Q1 i x = 0) ∧
      (∀ i j, ∀ᵐ x ∂volume, x ∉ K → Q2 i j x = 0) ∧
      (∀ i j k, ∀ᵐ x ∂volume, x ∉ K → Q3 i j k x = 0) := by
  obtain ⟨P, Q1, Q2, hPeq, hQ1eq, hQ2eq, hPweak, hQ1weak, hPK, hQ1K, hQ2K⟩ :=
    LocalWeightSecondJets.exists_weighted_second_jets U U1 U2 hU hU1 hK hΩ hKΩ hUs hw
  have hUis (i : Fin d) : ∀ᵐ x ∂volume, x ∉ K → U1 i x = 0 :=
    WeakPartialSupport.ae_zero_off_closed_of_weak_partial i U (U1 i) (hU i) hK.isClosed hUs
  have hwi (i : Fin d) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (dirs i)) Ω :=
    (hw.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  choose A A1 A2 hA hA1 hA2 hAw hA1w hAK hA1K hA2K using fun i =>
    LocalWeightSecondJets.exists_weighted_second_jets U U1 U2 hU hU1
      hK hΩ hKΩ hUs (hwi i)
  choose B B1 B2 hB hB1 hB2 hBw hB1w hBK hB1K hB2K using fun i =>
    LocalWeightSecondJets.exists_weighted_second_jets (U1 i) (U2 i) (U3 i)
      (hU1 i) (hU2 i) hK hΩ hKΩ (hUis i) hw
  have hQ2 (i j : Fin d) : Q2 i j = A1 i j + B1 i j := by
    apply Lp.ext
    filter_upwards [hQ2eq i j, hA1 i j, hB1 i j, Lp.coeFn_add (A1 i j) (B1 i j)]
      with x hq ha hb hs
    rw [hq, hs, Pi.add_apply, ha, hb]
    simp only [add_assoc]
  refine ⟨P, Q1, Q2, (fun i j k => A2 i j k + B2 i j k),
    hPeq, hQ1eq, hQ2eq, ?_, hPweak, hQ1weak, ?_, hPK, hQ1K, hQ2K, ?_⟩
  · intro i j k
    filter_upwards [Lp.coeFn_add (A2 i j k) (B2 i j k), hA2 i j k, hB2 i j k]
      with x hs ha hb
    rw [hs, Pi.add_apply, ha, hb]
    simp only [add_assoc]
  · intro i j k L
    simpa only [hQ2 i j] using
      weak_partial_add k (A1 i j) (A2 i j k) (B1 i j) (B2 i j k)
        (hA1w i j k) (hB1w i j k) L
  · intro i j k
    filter_upwards [Lp.coeFn_add (A2 i j k) (B2 i j k), hA2K i j k, hB2K i j k]
      with x hs ha hb
    intro hx
    rw [hs, Pi.add_apply, ha hx, hb hx, add_zero]

end IndexTheory.Index.LocalWeightThirdJets
