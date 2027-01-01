/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassTrace
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.LipschitzMassInitialEnergy

/-! # Actual physical energy of the native weak vector solution -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

theorem exists_native_vector_energy
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let F := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
    let e := vectorMetricFamilyEnergy q g hb hA
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
      ∃ W : timeL2 (TensorH1Compl q 1 0) T, ‖W‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (W t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (W t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          let Energy := fun t => m (pt t) (W t) (W t)
          let Rate := fun t => -2 * e (pt t) (W t) (W t) -
            vectorL2ScalarForm (g (pt t)) (hSc (pt t) (pt t).property)
              (F (pt t) (j (W t))) (F (pt t) (j (W t)))
          Integrable Energy ν ∧ Integrable Rate ν ∧
          ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
            ContinuousOn E (Icc 0 T) ∧ E =ᵐ[ν] Energy ∧ E 0 = ‖u‖ ^ 2 ∧
            (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t) ∧
            (∀ᵐ t ∂ν, HasDerivAt E (Rate t) t) ∧
            (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
              E t - E s = ∫ r in s..t, Rate r) ∧
            (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
              Integrable (fun r => deriv η r * Energy r + η r * Rate r) ν ∧
              (∫ r, deriv η r * Energy r + η r * Rate r ∂ν) = η T * E T - η 0 * ‖u‖ ^ 2) ∧
            (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[ν] Energy → EqOn z E (Icc 0 T))
 := by
  intro q g ν pt m f j F e
  let J := vectorL2FamilyMass q g hb
  let R := vectorL2FamilyMassRate q g hb hR hSc
  have hv := reversed_vectorL2FamilyMass_variation S hS hT hKR hKS hreg hb hR hSc
  dsimp only at hv
  obtain ⟨L, hL, hbd⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  obtain ⟨LJ, hLJ, hLip⟩ := hv.2.2
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨LJ, zero_le_one.trans hLJ⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorL2FamilyMass_continuous q g hb hR hSc hg hreg hKR hKS
  have hRc (a b : TensorL2 1 0 q) : Continuous (fun t => R t a b) := by
    have hh := hc.2.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
    exact hh
  have hRb (t : Icc (0 : ℝ) T) : ‖R t‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hL)
    intro a b
    exact (hbd t a b).2.1
  have hsym (t : Icc (0 : ℝ) T) (a b : TensorL2 1 0 q) : J t a b = J t b a :=
    (hbd t a b).2.2.2.1
  have hpos (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q) : 0 ≤ J t a a := by
    change 0 ≤ ⟪F t a, F t a⟫_ℝ
    exact real_inner_self_nonneg
  have hzero (a b : TensorL2 1 0 q) : J ⟨0, le_rfl, hT.le⟩ a b = ⟪a, b⟫_ℝ := by
    refine (denseRange_compactTangentTensorL2 q).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    refine (denseRange_compactTangentTensorL2 q).induction_on b
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro V
    rw [(vectorL2FamilyMass_core q g hb hR hSc ⟨0, le_rfl, hT.le⟩ U V).2.2.1]
    have hh : ⟪(compactTangentTensorEquiv q U : TensorL2 1 0 q),
        (compactTangentTensorEquiv q V : TensorL2 1 0 q)⟫_ℝ =
        ∫ x, q.inner x (U.val x) (V.val x) ∂riemannianVolumeMeasure I M q :=
      inner_vectorCoreToTensor q (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support U V
    rw [hh]
    simp only [g, sub_zero, q]
  have hsame (t : Icc (0 : ℝ) T) (a b : TensorH1Compl q 1 0) :
      J t (j a) (j b) = m t a b := vectorL2FamilyMass_h1 q g hb hA t a b
  have hcancel (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) :
      2 * f t a a - R t (j a) (j a) = -2 * e t a a -
        vectorL2ScalarForm (g t) (hSc t t.property) (F t (j a)) (F t (j a)) := by
    have he := congrArg (fun K => K a)
      (vectorH1MetricEquiv_toL2 q (g t) (hb t t.property) (hA t t.property))
    change TensorH1ComplToTensorL2 (g t) 1 0
      (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a) = F t (j a) at he
    have hf : f t a a = vectorL2RicciForm (g t) (hR t t.property)
        (F t (j a)) (F t (j a)) - e t a a := by
      change vectorL2RicciForm (g t) (hR t t.property)
        (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))
        (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) - e t a a = _
      rw [he]
    have hr : R t (j a) (j a) = 2 * vectorL2RicciForm (g t) (hR t t.property)
        (F t (j a)) (F t (j a)) +
        vectorL2ScalarForm (g t) (hSc t t.property) (F t (j a)) (F t (j a)) := by
      simp [R, vectorL2FamilyMassRate, F, two_smul, two_mul]
    rw [hf, hr]
    ring
  have hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, -KS ≤ metricScalarAt (g t) x := by
    intro t ht x
    exact (abs_le.mp (hSc t ⟨ht.1, ht.2.le⟩ x)).1
  obtain ⟨A, hA1, hw⟩ := exists_native_vector_mass_trace S hS hT hKR hreg hscalar hb hA hR
  refine ⟨A, hA1, fun u => ?_⟩
  obtain ⟨W, hW, p, hp, hp', hp0⟩ := hw u
  refine ⟨W, hW, p, hp, hp', hp0, ?_⟩
  intro Energy Rate
  have hmass : p.toFun =ᵐ[ν] (fun t => (J (pt t) (j (W t))).comp j) := by
    filter_upwards [hp] with t ht
    rw [ht]
    ext b
    exact (hsame (pt t) (W t) b).symm
  obtain ⟨hIE, hIQ, EE, hAC, hEC, hEA, hED, hFTC, hTest, hUnique⟩ :=
    exists_weak_moving_mass_energy hT j J R hJ hRc (zero_le_one.trans hL) hRb
      hsym hv.2.1 W p hmass
  have heq (t : ℝ) : J (pt t) (j (W t)) (j (W t)) = Energy t := hsame _ _ _
  have hqa : (fun t => 2 * p.deriv t (W t) - R (pt t) (j (W t)) (j (W t))) =ᵐ[ν] Rate := by
    filter_upwards [hp'] with t ht
    rw [ht]
    exact hcancel (pt t) (W t)
  have hE : EE =ᵐ[ν] Energy := hEA.trans (ae_of_all _ heq)
  have hJB (t : Icc (0 : ℝ) T) : ‖J t - J ⟨0, le_rfl, hT.le⟩‖ ≤ LJ * (t : ℝ) := by
    simpa only [sub_zero, abs_of_nonneg t.property.1] using hLip ⟨0, le_rfl, hT.le⟩ t
  have hpz : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ u).comp j := by
    rw [p.toFun_zero, hp0]
    ext a
    exact (hzero u (j a)).symm
  obtain ⟨hinit, hnonneg⟩ := moving_mass_energy_initial_of_lipschitz hT j
    (denseRange_vectorH1ToL2 q) J hJ hsym hpos (zero_le_one.trans hLJ) hJB W p hmass
      u hpz EE hEC hEA
  have hinit' : EE 0 = ‖u‖ ^ 2 := by simpa only [hzero, real_inner_self_eq_norm_sq] using hinit
  refine ⟨hIE.congr (ae_of_all _ heq), hIQ.congr hqa, EE, hAC, hEC, hE, hinit', hnonneg,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [hED, hqa] with t ht he
    rwa [he] at ht
  · intro s hs t ht
    rw [hFTC s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) le_rfl) hqa
  · intro η hη
    obtain ⟨hI, hId⟩ := hTest η hη
    have he : (fun r => deriv η r * J (pt r) (j (W r)) (j (W r)) +
        η r * (2 * p.deriv r (W r) - R (pt r) (j (W r)) (j (W r)))) =ᵐ[ν]
        (fun r => deriv η r * Energy r + η r * Rate r) := by
      filter_upwards [hqa] with r hr
      rw [heq, hr]
    refine ⟨hI.congr he, ?_⟩
    rw [← integral_congr_ae he, hId, hinit']
  · intro z hz he
    exact hUnique z hz (he.trans (ae_of_all _ fun t => (heq t).symm))

end DifferentialGeometry.PDE.RicciFlow
