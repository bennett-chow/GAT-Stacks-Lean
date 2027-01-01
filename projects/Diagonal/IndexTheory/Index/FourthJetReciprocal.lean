import IndexTheory.Index.FourthJetScalarMultiplier
import IndexTheory.Index.LocalWeightFourthJets

/-! Actual reciprocal cancellation through ordered fourth weak jets, followed
by convergence for the same original family. No higher domain is assumed. -/
noncomputable section
namespace IndexTheory.Index.FourthJetReciprocal
open MeasureTheory Filter Set FourthJetScalarMultiplier
open FourthMatrixProduct (directional orderedJets)
open scoped ENNReal Topology ContDiff
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem weak_partial_unique (i : Fin d)
    (U A B : Lp V 2 (volume : Measure D))
    (hA : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (A x)) (fun x => L (U x)) Set.univ)
    (hB : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (B x)) (fun x => L (U x)) Set.univ) : A = B := by
  let b := Module.finBasis ℝ V
  let L (j : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
    (b.coord j).toContinuousLinearMap
  have hloc (j) (Z : Lp V 2 (volume : Measure D)) :
      LocallyIntegrable (fun x => L j (Z x)) (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ, Function.comp_def] using
      (HermitianSectionH1.clm_memLp (L j) (Lp.memLp Z)).locallyIntegrable (by norm_num)
  have hc (j) : (fun x => L j (A x)) =ᵐ[volume] fun x => L j (B x) := by
    simpa only [Measure.restrict_univ] using
      (hA (L j)).ae_eq isOpen_univ (hB (L j)) (hloc j A) (hloc j B)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hc] with x hx
  apply b.ext_elem
  intro j
  exact hx j

/-- The compact reciprocal recovers the actual fourth weak jet. Only equality
of the weighted VALUE is supplied: all derivative identities follow from the
actual weak chains and finite-dimensional weak-derivative uniqueness. -/
theorem inverseExtension_fourthJet_ae
    (U WU : Lp V 2 (volume : Measure D))
    (U1 WU1 : Fin d → Lp V 2 (volume : Measure D))
    (U2 WU2 : Fin d → Fin d → Lp V 2 (volume : Measure D))
    (U3 WU3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure D))
    (U4 WU4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure D))
    (hU : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 i j x)) (fun x => L (U1 i x)) Set.univ)
    (hU2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (U2 i j x)) Set.univ)
    (hU3 : ∀ i j k t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U4 i j k t x)) (fun x => L (U3 i j k x)) Set.univ)
    (hW : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (WU1 i x)) (fun x => L (WU x)) Set.univ)
    (hW1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WU2 i j x)) (fun x => L (WU1 i x)) Set.univ)
    (hW2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (WU3 i j k x)) (fun x => L (WU2 i j x)) Set.univ)
    (hW3 : ∀ i j k t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (WU4 i j k t x)) (fun x => L (WU3 i j k x)) Set.univ)
    {K Ω : Set D} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {weight : D → ℝ} (hw : ContDiffOn ℝ ∞ weight Ω)
    (hpos : ∀ x ∈ Ω, 0 < weight x)
    (hWU : (⇑WU : D → V) =ᵐ[volume] fun x => weight x • U x) :
    let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
    ∀ i j k t, fourthProduct r (dirs i) (dirs j) (dirs k) (dirs t)
      ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k), ⇑(WU2 i j),
        ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k), ⇑(WU1 t),
        ⇑(WU2 i t), ⇑(WU2 j t), ⇑(WU2 k t), ⇑(WU3 i j t),
        ⇑(WU3 i k t), ⇑(WU3 j k t), ⇑(WU4 i j k t)] =ᵐ[volume] ⇑(U4 i j k t) := by
  let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
  have hr : ContDiff ℝ ∞ r := CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ
    (hw.inv fun x hx => (hpos x hx).ne')
  have hWs : ∀ᵐ x ∂volume, x ∉ K → WU x = 0 := by
    filter_upwards [hWU,hUs] with x he hs
    intro hx
    rw [he,hs hx,smul_zero]
  obtain ⟨R,R1,R2,R3,R4,hReq,_,_,_,hR4eq,hRw,hR1w,hR2w,hR3w,_,_,_,_,_⟩ :=
    LocalWeightFourthJets.exists_weighted_fourth_jets WU WU1 WU2 WU3 WU4 hW hW1 hW2 hW3
      hK hΩ hKΩ hWs hr.contDiffOn
  have hR : R = U := by
    apply Lp.ext
    filter_upwards [hReq,hWU,hUs] with x he hwx hs
    rw [he,hwx]
    by_cases hx : x ∈ K
    · change CoefficientExtension.compactExtension hK hΩ hKΩ
        (fun x => (weight x)⁻¹) x • (weight x • U x) = U x
      rw [(CoefficientExtension.compactExtension_eventuallyEq hK hΩ hKΩ
        (fun x => (weight x)⁻¹)).self_of_nhdsSet hx,
        smul_smul,inv_mul_cancel₀ (hpos x (hKΩ hx)).ne',one_smul]
    · rw [hs hx,smul_zero,smul_zero]
  have h1 (i) : R1 i = U1 i :=
    weak_partial_unique i U (R1 i) (U1 i) (by simpa only [hR] using hRw i) (hU i)
  have h2 (i j) : R2 i j = U2 i j :=
    weak_partial_unique j (U1 i) (R2 i j) (U2 i j)
      (by simpa only [h1 i] using hR1w i j) (hU1 i j)
  have h3 (i j k) : R3 i j k = U3 i j k :=
    weak_partial_unique k (U2 i j) (R3 i j k) (U3 i j k)
      (by simpa only [h2 i j] using hR2w i j k) (hU2 i j k)
  have h4 (i j k t) : R4 i j k t = U4 i j k t :=
    weak_partial_unique t (U3 i j k) (R4 i j k t) (U4 i j k t)
      (by simpa only [h3 i j k] using hR3w i j k t) (hU3 i j k t)
  dsimp only
  intro i j k t
  filter_upwards [hR4eq i j k t] with x hx
  rw [h4 i j k t] at hx
  simpa [FourthJetScalarMultiplier.fourthProduct,
    FourthJetScalarMultiplier.withoutFirst, FourthJetScalarMultiplier.withFirst,
    ThirdJetScalarMultiplier.thirdProduct, FourthMatrixProduct.directional,
    ThirdMatrixProduct.directional, LocalWeightFourthJets.fourthProduct, add_assoc] using hx.symm

/-- Reciprocal multiplication recovers convergence to the original actual fourth
weak jet from all sixteen weighted limits, using weak uniqueness rather than an
assumed inverse-derivative formula. -/
theorem tendsto_inverseExtension_fourthJet
    (U WU : Lp V 2 (volume : Measure D))
    (U1 WU1 : Fin d → Lp V 2 (volume : Measure D))
    (U2 WU2 : Fin d → Fin d → Lp V 2 (volume : Measure D))
    (U3 WU3 : Fin d → Fin d → Fin d → Lp V 2 (volume : Measure D))
    (U4 WU4 : Fin d → Fin d → Fin d → Fin d → Lp V 2 (volume : Measure D))
    (hU : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (U1 i x)) (fun x => L (U x)) Set.univ)
    (hU1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (U2 i j x)) (fun x => L (U1 i x)) Set.univ)
    (hU2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (U3 i j k x)) (fun x => L (U2 i j x)) Set.univ)
    (hU3 : ∀ i j k t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (U4 i j k t x)) (fun x => L (U3 i j k x)) Set.univ)
    (hW : ∀ i (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (WU1 i x)) (fun x => L (WU x)) Set.univ)
    (hW1 : ∀ i j (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (WU2 i j x)) (fun x => L (WU1 i x)) Set.univ)
    (hW2 : ∀ i j k (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv k
      (fun x => L (WU3 i j k x)) (fun x => L (WU2 i j x)) Set.univ)
    (hW3 : ∀ i j k t (L : V →L[ℝ] ℝ), DeGiorgi.HasWeakPartialDeriv t
      (fun x => L (WU4 i j k t x)) (fun x => L (WU3 i j k x)) Set.univ)
    {K Ω : Set D} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hUs : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {weight : D → ℝ} (hw : ContDiffOn ℝ ∞ weight Ω)
    (hpos : ∀ x ∈ Ω, 0 < weight x)
    (hWU : (⇑WU : D → V) =ᵐ[volume] fun x => weight x • U x)
    (i j k t : Fin d) {α : Type*} {l : Filter α} {s : α → D → V}
    (hs : ∀ᶠ n in l, ContDiff ℝ ∞ (s n) ∧
      ∀ p, MemLp (orderedJets (dirs i) (dirs j) (dirs k) (dirs t) (s n) p) 2 volume)
    (hlim : ∀ p, Tendsto (fun n => eLpNorm
      (orderedJets (dirs i) (dirs j) (dirs k) (dirs t) (s n) p -
        ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k), ⇑(WU2 i j),
        ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k), ⇑(WU1 t),
        ⇑(WU2 i t), ⇑(WU2 j t), ⇑(WU2 k t), ⇑(WU3 i j t),
        ⇑(WU3 i k t), ⇑(WU3 j k t), ⇑(WU4 i j k t)] p) 2 volume) l (𝓝 0)) :
    let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
    Tendsto (fun n => eLpNorm
      (directional (dirs t) (directional (dirs k) (directional (dirs j) (directional (dirs i)
        (fun x => r x • s n x)))) - ⇑(U4 i j k t)) 2 volume) l (𝓝 0) := by
  let r := CoefficientExtension.compactExtension hK hΩ hKΩ (fun x => (weight x)⁻¹)
  have hr : ContDiff ℝ ∞ r := CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ
    (hw.inv fun x hx => (hpos x hx).ne')
  have hc : HasCompactSupport r :=
    CoefficientExtension.hasCompactSupport_compactExtension hK hΩ hKΩ _
  let W : Fin 16 → D → V := ![⇑WU, ⇑(WU1 i), ⇑(WU1 j), ⇑(WU1 k), ⇑(WU2 i j),
        ⇑(WU2 i k), ⇑(WU2 j k), ⇑(WU3 i j k), ⇑(WU1 t),
        ⇑(WU2 i t), ⇑(WU2 j t), ⇑(WU2 k t), ⇑(WU3 i j t),
        ⇑(WU3 i k t), ⇑(WU3 j k t), ⇑(WU4 i j k t)]
  have hWmem : ∀ p, MemLp (W p) 2 volume := by
    intro p
    fin_cases p <;> exact Lp.memLp _
  have hh := tendsto_fourthJet_smul_eLpNorm volume hr hc (dirs i) (dirs j) (dirs k) (dirs t)
    hWmem hs hlim
  have he := inverseExtension_fourthJet_ae U WU U1 WU1 U2 WU2 U3 WU3 U4 WU4
    hU hU1 hU2 hU3 hW hW1 hW2 hW3 hK hΩ hKΩ hUs hw hpos hWU i j k t
  exact hh.congr fun _ => eLpNorm_congr_ae (EventuallyEq.rfl.sub he)


end IndexTheory.Index.FourthJetReciprocal
