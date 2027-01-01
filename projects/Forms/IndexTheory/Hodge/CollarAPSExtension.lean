import IndexTheory.Hodge.CollarGluingMinus

/-!
# Smooth extension of APS-harmonic neck data across the boundary

The allowed spectral modes of a negative-chirality Dirac solution extend smoothly past the
finite end of a product neck. Their exponentially damped coefficients give a genuine smooth
form tuple, solve the Dirac equation on the extended collar, and agree with the original
solution on an interior overlap.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section NeckSeries

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

/-- The base time `t₀ = -5ε/8` of the neck series. -/
private def baseTime (S : IsoElongation C g o) : ℝ := -(5 * S.ε / 8)

omit [CompactSpace Y] in
private theorem baseTime_mem (S : IsoElongation C g o) : S.baseTime ∈ Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ) :=
  ⟨by unfold baseTime; linarith [S.ε_pos], by unfold baseTime; linarith [S.ε_pos]⟩

/-- Even coefficients of the neck series `nE(t₀) β(t) e^{-λ(t - t₀)}`. -/
private def evenCoeff (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) (t : ℝ) : ℝ :=
  S.nE f i S.baseTime * (seriesStart S.ε (t - S.baseTime) *
    Real.exp (-evenSigEigenvalue h oY i * (t - S.baseTime)))

/-- Odd coefficients of the neck series. -/
private def oddCoeff (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) (t : ℝ) : ℝ :=
  S.nO f i S.baseTime * (seriesStart S.ε (t - S.baseTime) *
    Real.exp (-evenSigEigenvalue h oY i * (t - S.baseTime)))

private theorem contDiff_evenCoeff (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) :
    ContDiff ℝ ∞ (S.evenCoeff f i) :=
  contDiff_const.mul (((contDiff_seriesStart S.ε).comp (contDiff_id.sub contDiff_const)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private theorem contDiff_oddCoeff (S : IsoElongation C g o) (f : TupM) (i : evenSigIdx h oY) :
    ContDiff ℝ ∞ (S.oddCoeff f i) :=
  contDiff_const.mul (((contDiff_seriesStart S.ε).comp (contDiff_id.sub contDiff_const)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private theorem coeffRapid_evenCoeff (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    CoeffRapid (S.evenCoeff f) (evenSigEigenvalue h oY) Set.univ := by
  have hδ : (0 : ℝ) < -S.baseTime := by unfold baseTime; linarith [S.ε_pos]
  have e : ∀ i, S.nE f i S.baseTime = inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
      (neckEvenSlices S.c (neckCut S.ε (-S.baseTime)) (S.tsupport_cut_src hδ) f S.baseTime)) :=
    fun i => S.nE_eq f i hδ (le_of_eq (neg_neg _).symm)
  exact coeffRapid_cutoff_exp h oY (fun i => S.nE f i S.baseTime) (fun i => -evenSigEigenvalue h oY i)
    ((contDiff_seriesStart S.ε).comp (contDiff_id.sub contDiff_const)) (u₀ := S.baseTime)
    (fun u hu => seriesStart_of_neg S.ε_pos (by simp only [id]; linarith))
    (fun i hci => by
      by_contra hn
      have hlt : evenSigEigenvalue h oY i < 0 := by linarith [not_le.mp hn]
      exact hci (S.neckCoef_eq_zero hf hDf i (hAPS i hlt) S.baseTime_mem).1)
    (fun i => by rw [abs_neg])
    (fun N => by
      simp only [e]
      exact summable_evenCoef_mul_pow h oY _ N)

private theorem coeffRapid_oddCoeff (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    CoeffRapid (S.oddCoeff f) (evenSigEigenvalue h oY) Set.univ := by
  have hδ : (0 : ℝ) < -S.baseTime := by unfold baseTime; linarith [S.ε_pos]
  have e : ∀ i, S.nO f i S.baseTime = inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
      (neckOddSlices S.c h oY (neckCut S.ε (-S.baseTime)) (S.tsupport_cut_src hδ) f S.baseTime)) :=
    fun i => S.nO_eq f i hδ (le_of_eq (neg_neg _).symm)
  exact coeffRapid_cutoff_exp h oY (fun i => S.nO f i S.baseTime) (fun i => -evenSigEigenvalue h oY i)
    ((contDiff_seriesStart S.ε).comp (contDiff_id.sub contDiff_const)) (u₀ := S.baseTime)
    (fun u hu => seriesStart_of_neg S.ε_pos (by simp only [id]; linarith))
    (fun i hci => by
      by_contra hn
      have hlt : evenSigEigenvalue h oY i < 0 := by linarith [not_le.mp hn]
      exact hci (S.neckCoef_eq_zero hf hDf i (hAPS i hlt) S.baseTime_mem).2)
    (fun i => by rw [abs_neg])
    (fun N => by
      simp only [e]
      exact summable_evenCoef_mul_pow h oY _ N)

/-- **The neck series of a K-side solution** `W ∈ Ω⁻(Y × ℝ)` (neck coordinate `t`), defined for
all `t` (it extends `f` across `∂K`). -/
def apsNeckExtension (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  minusOfTuple h oY (eoTuple h oY (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
    (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS))

theorem apsNeckExtension_mem_minus (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f) :
    S.apsNeckExtension hf hDf hAPS ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus :=
  minusOfTuple_mem_minus h oY _

/-- `W` solves `D = 0` for `t > t₀ + ε/64`. -/
theorem dirac_apsNeckExtension (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {t : ℝ} (ht : -(39 * S.ε / 64) < t) (y : Y) :
    let D := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
      (S.apsNeckExtension hf hDf hAPS)
    D.1 (y, t) = 0 ∧ D.2.1 (y, t) = 0 ∧ D.2.2.1 (y, t) = 0 ∧ D.2.2.2.1 (y, t) = 0 ∧
      D.2.2.2.2 (y, t) = 0 := by
  have htBase : S.baseTime + S.ε / 64 < t := by unfold baseTime; linarith
  have hev : ∀ᶠ r in nhds t, seriesStart S.ε (r - S.baseTime) = 1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds htBase) fun r hr =>
      seriesStart_eq_one S.ε_pos (by have : S.baseTime + S.ε / 64 < r := hr; linarith)
  have hst : seriesStart S.ε (t - S.baseTime) = 1 := seriesStart_eq_one S.ε_pos (by unfold baseTime; linarith)
  have hdA : ∀ i, HasDerivAt (S.evenCoeff f i) (-evenSigEigenvalue h oY i * S.evenCoeff f i t) t := by
    intro i
    have h1 : HasDerivAt (fun r => S.nE f i S.baseTime *
        Real.exp (-evenSigEigenvalue h oY i * (r - S.baseTime)))
        (S.nE f i S.baseTime * (Real.exp (-evenSigEigenvalue h oY i * (t - S.baseTime)) *
          (-evenSigEigenvalue h oY i * 1))) t :=
      (((hasDerivAt_id t).sub_const _).const_mul _).exp.const_mul _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with r hr
      unfold evenCoeff
      rw [hr, one_mul]
    · unfold evenCoeff
      rw [hst]
      ring
  have hdB : ∀ i, HasDerivAt (S.oddCoeff f i) (-evenSigEigenvalue h oY i * S.oddCoeff f i t) t := by
    intro i
    have h1 : HasDerivAt (fun r => S.nO f i S.baseTime *
        Real.exp (-evenSigEigenvalue h oY i * (r - S.baseTime)))
        (S.nO f i S.baseTime * (Real.exp (-evenSigEigenvalue h oY i * (t - S.baseTime)) *
          (-evenSigEigenvalue h oY i * 1))) t :=
      (((hasDerivAt_id t).sub_const _).const_mul _).exp.const_mul _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with r hr
      unfold oddCoeff
      rw [hr, one_mul]
    · unfold oddCoeff
      rw [hst]
      ring
  exact eoMinus_dirac_eq_zero h oY (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
    (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS) hdA hdB y

/-- **The neck series agrees with the collar pullback of `f`** for `t₀ + ε/64 < t < 0`. -/
theorem apsNeckExtension_eq_collarPull (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) (hAPS : S.APSMinus f)
    {t δ : ℝ} (ht1 : -(39 * S.ε / 64) < t) (hδ : 0 < δ) (htδ : t ≤ -δ) (y : Y) :
    (S.apsNeckExtension hf hDf hAPS).1 (y, t) =
        collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.1 (y, t) ∧
      (S.apsNeckExtension hf hDf hAPS).2.1 (y, t) =
        collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.1 (y, t) ∧
      (S.apsNeckExtension hf hDf hAPS).2.2.1 (y, t) =
        collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.2.1 (y, t) ∧
      (S.apsNeckExtension hf hDf hAPS).2.2.2.1 (y, t) =
        collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.2.2.1 (y, t) ∧
      (S.apsNeckExtension hf hDf hAPS).2.2.2.2 (y, t) =
        collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.2.2.2 (y, t) := by
  have hJt : t ∈ Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ) :=
    ⟨by linarith [S.ε_pos], by linarith⟩
  have hst : seriesStart S.ε (t - S.baseTime) = 1 := seriesStart_eq_one S.ε_pos (by unfold baseTime; linarith)
  have hn1 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) (S.oddCoeff f)
    (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS)
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) (S.evenCoeff f)
    (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) (S.oddCoeff f)
    (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS)
  obtain ⟨s0, s1, s2, s3⟩ := slices_minusOfTuple h oY (eoTuple h oY (S.contDiff_evenCoeff f)
    (S.coeffRapid_evenCoeff hf hDf hAPS) (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS))
    hn1 hn2 hn3 t
  -- the coefficients agree
  have hcoef : ∀ j, inner ℝ (evenSigBasis h oY j) (evenFormToL2 h
      (neckEvenSlices S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f t)) = S.evenCoeff f j t ∧
      inner ℝ (evenSigBasis h oY j) (evenFormToL2 h
      (neckOddSlices S.c h oY (neckCut S.ε δ) (S.tsupport_cut_src hδ) f t)) = S.oddCoeff f j t := by
    intro j
    obtain ⟨e1, e2⟩ := S.neckCoef_exp hf hDf j S.baseTime_mem hJt
    refine ⟨?_, ?_⟩
    · rw [← S.nE_eq f j hδ htδ, e1]
      unfold evenCoeff
      rw [hst, one_mul]
      congr 2
      ring
    · rw [← S.nO_eq f j hδ htδ, e2]
      unfold oddCoeff
      rw [hst, one_mul]
      congr 2
      ring
  have hev : (slice t (eoTuple h oY (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
      (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS)).1,
      slice t (eoTuple h oY (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
      (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS)).2.2.1) =
      (slice t (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.1),
        slice t (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.2.1)) := by
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    have hc1 := (hcoef j).1
    unfold neckEvenSlices at hc1
    rw [map_sub, inner_sub_right, eoTuple_evenCoef, hc1, sub_self]
  have hod : (slice t (eoTuple h oY (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
      (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS)).2.1,
      slice t (eoTuple h oY (S.contDiff_evenCoeff f) (S.coeffRapid_evenCoeff hf hDf hAPS)
      (S.contDiff_oddCoeff f) (S.coeffRapid_oddCoeff hf hDf hAPS)).2.2.2) =
      (slice t (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.1),
        -slice t (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f.2.2.2.1)) := by
    apply (evenOddStar h oY).symm.injective
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    rw [map_sub, inner_sub_right, eoTuple_oddCoef]
    have := (hcoef j).2
    unfold neckOddSlices at this
    rw [this, sub_self]
  have hmem := collarPullT_mem_minus S.neck (tsupport_neckCut S.ε_pos hδ)
    (hχ := S.tsupport_cut_src hδ) hf
  have hτm := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).mem_minus.mp hmem
  exact eq_apply_of_slices_of_tau h oY (S.apsNeckExtension_mem_minus hf hDf hAPS)
    (m := collarPullT S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) f) t
    (fun y' => ⟨congrArg (fun X => X.1 (y', t)) hτm, congrArg (fun X => X.2.1 (y', t)) hτm,
      congrArg (fun X => X.2.2.1 (y', t)) hτm, congrArg (fun X => X.2.2.2.1 (y', t)) hτm,
      congrArg (fun X => X.2.2.2.2 (y', t)) hτm⟩)
    (s0.trans (congrArg Prod.fst hev)) (s1.trans (congrArg Prod.fst hod))
    (s2.trans (congrArg Prod.snd hev)) (neg_inj.mp (s3.trans (congrArg Prod.snd hod))) y

end IsoElongation

end NeckSeries

end IndexTheory

end
