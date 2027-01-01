/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarMassTrace
import RicciFlow.Analysis.Sobolev.ScalarL2MassVariation
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.LipschitzMassInitialEnergy

/-! # Original reversed scalar physical energy and initial mass -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Construct the original physical scalar energy, exact rate and initial mass. -/
theorem exists_native_reversed_scalar_energy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    ∃ U : Lp (TensorH1Compl q 0 0) 2 (timeMeasure T),
      ‖U‖ ^ 2 ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
        (‖u‖ ^ 2 * Real.exp (KS * T)) ∧
      (∀ (b : TensorH1Compl q 0 0) (η : ℝ → ℝ), ContDiff ℝ 1 η → η T = 0 →
        Integrable (fun r => deriv η r * m (pt r) (U r) b) (timeMeasure T) ∧
        Integrable (fun r => η r * e (pt r) (U r) b) (timeMeasure T) ∧
        (∫ r, deriv η r * m (pt r) (U r) b - η r * e (pt r) (U r) b
          ∂timeMeasure T) = -η 0 * ⟪u, j b⟫_ℝ) ∧
      ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
        p.toFun =ᵐ[timeMeasure T] (fun t => m (pt t) (U t)) ∧
        p.deriv =ᵐ[timeMeasure T] (fun t => -e (pt t) (U t)) ∧
        p.initial = (innerSL ℝ u).comp j ∧
        let Energy := fun t => m (pt t) (U t) (U t)
        let Rate := fun t => -2 * e (pt t) (U t) (U t) -
          ∫ x, metricScalarAt (g (pt t)) x * (j (U t) x * j (U t) x)
            ∂riemannianVolumeMeasure I M (g (pt t))
        Integrable Energy (timeMeasure T) ∧ Integrable Rate (timeMeasure T) ∧
        ∃ EE : ℝ → ℝ, AbsolutelyContinuousOnInterval EE 0 T ∧
          ContinuousOn EE (Icc 0 T) ∧ EE =ᵐ[timeMeasure T] Energy ∧ EE 0 = ‖u‖ ^ 2 ∧
          (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ EE t) ∧
          (∀ᵐ t ∂timeMeasure T, HasDerivAt EE (Rate t) t) ∧
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
            EE t - EE s = ∫ r in s..t, Rate r) ∧
          (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
            Integrable (fun r => deriv η r * Energy r + η r * Rate r) (timeMeasure T) ∧
            (∫ r, deriv η r * Energy r + η r * Rate r ∂timeMeasure T) =
              η T * EE T - η 0 * ‖u‖ ^ 2) ∧
          (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[timeMeasure T] Energy →
            EqOn z EE (Icc 0 T)) := by
  intro q g pt m e j
  let ν := timeMeasure T
  let J := scalarL2MetricFamilyMass q g hb
  obtain ⟨R, hRval, hsame, hRc, _hftc, hderiv, L, hL, hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨L, zero_le_one.trans hL⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hRcont (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      Continuous (fun t => R t a b) :=
    hRc.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
  have hRb (t : Icc (0 : ℝ) T) : ‖R t‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hL)
    intro a b
    exact (hbd t a b).2.1
  have hsym (t : Icc (0 : ℝ) T) (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J t a b = J t b a := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t a b).2,
      (scalarL2MetricFamilyMass_pair q g hb t b a).2]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hpos (t : Icc (0 : ℝ) T) (a : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      0 ≤ J t a a := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t a a).2]
    exact integral_nonneg (fun x => mul_self_nonneg (a x))
  have hzero (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J ⟨0, le_rfl, hT.le⟩ a b = ⟪a, b⟫_ℝ := by
    rw [(scalarL2MetricFamilyMass_pair q g hb ⟨0, le_rfl, hT.le⟩ a b).2]
    simp only [g, sub_zero, q]
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  obtain ⟨U, hU, hweak, p, hp, hd, hp0⟩ :=
    exists_native_reversed_scalar_mass_trace S hS hT hKS hreg hb hSc u
  refine ⟨U, hU, hweak, p, hp, hd, hp0, ?_⟩
  intro Energy Rate
  have hmass : p.toFun =ᵐ[ν] (fun t => (J (pt t) (j (U t))).comp j) := by
    filter_upwards [hp] with t ht
    rw [ht]
    apply ContinuousLinearMap.ext
    intro b
    exact (hsame (pt t) (U t) b).symm
  obtain ⟨hIE, hIQ, EE, hAC, hEC, hEA, hED, hFTC, hTest, hUnique⟩ :=
    exists_weak_moving_mass_energy hT j J R hJ hRcont (zero_le_one.trans hL) hRb
      hsym hderiv U p hmass
  have heq (t : ℝ) : J (pt t) (j (U t)) (j (U t)) = Energy t := hsame _ _ _
  have hqa : (fun t => 2 * p.deriv t (U t) - R (pt t) (j (U t)) (j (U t))) =ᵐ[ν] Rate := by
    filter_upwards [hd] with t ht
    rw [ht, (hRval (pt t) (j (U t)) (j (U t))).2]
    change 2 * (-(e (pt t) (U t) (U t))) - _ = -2 * e (pt t) (U t) (U t) - _
    ring
  have hE : EE =ᵐ[ν] Energy := hEA.trans (ae_of_all _ heq)
  have hJB (t : Icc (0 : ℝ) T) : ‖J t - J ⟨0, le_rfl, hT.le⟩‖ ≤ L * (t : ℝ) := by
    simpa only [sub_zero, abs_of_nonneg t.property.1] using hLip ⟨0, le_rfl, hT.le⟩ t
  have hpz : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ u).comp j := by
    rw [p.toFun_zero, hp0]
    apply ContinuousLinearMap.ext
    intro a
    exact (hzero u (j a)).symm
  obtain ⟨hinit, hnonneg⟩ := moving_mass_energy_initial_of_lipschitz hT j
    (scalarH1ToL2_denseRange q) J hJ hsym hpos (zero_le_one.trans hL) hJB U p hmass
      u hpz EE hEC hEA
  have hinit' : EE 0 = ‖u‖ ^ 2 := by
    simpa only [hzero, real_inner_self_eq_norm_sq] using hinit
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
    have he : (fun r => deriv η r * J (pt r) (j (U r)) (j (U r)) +
        η r * (2 * p.deriv r (U r) - R (pt r) (j (U r)) (j (U r)))) =ᵐ[ν]
        (fun r => deriv η r * Energy r + η r * Rate r) := by
      filter_upwards [hqa] with r hr
      rw [heq, hr]
    refine ⟨hI.congr he, ?_⟩
    rw [← integral_congr_ae he, hId, hinit']
  · intro z hz he
    exact hUnique z hz (he.trans (ae_of_all _ fun t => (heq t).symm))

end DifferentialGeometry.PDE.RicciFlow
