/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassStrongInitialTrace

/-! # Native scalar physical representative and strong initial trace -/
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

private lemma scalar_mass_coercivity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖f‖ ^ 2 ≤
      scalarL2MetricFamilyMass q g hb t f f := by
  have hC : 0 < C := zero_lt_one.trans_le (hb t t.property).1
  have hV : 0 < Real.sqrt (C ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos hC _)
  have hμ : riemannianVolumeMeasure I M q ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) •
        riemannianVolumeMeasure I M (g t) :=
    volumeMeasure_le (g t) q hC
      (fun x v => ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2)
  have hf := (scalarL2MetricFamilyMass_pair q g hb t f f).1
  have hh := integral_mono_measure hμ (ae_of_all _ fun x => mul_self_nonneg (f x))
    (hf.smul_measure ENNReal.ofReal_ne_top)
  have hn : (∫ x, f x * f x ∂riemannianVolumeMeasure I M q) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    rfl
  rw [hn, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
    ← (scalarL2MetricFamilyMass_pair q g hb t f f).2] at hh
  exact (inv_mul_le_iff₀ hV).2 hh

/-- Construct the original all-clock scalar representative and its strong initial trace. -/
theorem exists_native_reversed_scalar_strong_initial_trace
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
    let J := scalarL2MetricFamilyMass q g hb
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
            EqOn z EE (Icc 0 T)) ∧
          ∃ v : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q),
            (fun t => v (pt t)) =ᵐ[timeMeasure T] (fun t => j (U t)) ∧
            (∀ t z, J t (v t) (j z) = p.toFun t z) ∧
            (∀ b, Continuous (fun t => J t (v t) b)) ∧
            (∀ b, Continuous (fun t => ⟪v t, b⟫_ℝ)) ∧
            (∀ t, J t (v t) (v t) ≤ EE t) ∧
            v ⟨0, le_rfl, hT.le⟩ = u ∧
            Tendsto v (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 u) ∧
            Tendsto (fun t => v (pt t)) (𝓝[Icc 0 T] 0) (𝓝 u) ∧
            (∀ w : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q),
              (∀ t z, J t (w t) (j z) = p.toFun t z) → w = v) := by
  intro q g pt m e j J
  obtain ⟨_R, _hRval, hsame, _hRc, _hftc, _hderiv, L, hL, _hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨L, zero_le_one.trans hL⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hsym (t : Icc (0 : ℝ) T) (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J t a b = J t b a := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t a b).2,
      (scalarL2MetricFamilyMass_pair q g hb t b a).2]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hzero (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J ⟨0, le_rfl, hT.le⟩ a b = ⟪a, b⟫_ℝ := by
    rw [(scalarL2MetricFamilyMass_pair q g hb ⟨0, le_rfl, hT.le⟩ a b).2]
    simp only [g, sub_zero, q]
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hco : ∀ t a, (Real.sqrt (C ^ Module.finrank ℝ E))⁻¹ * ‖a‖ ^ 2 ≤ J t a a :=
    scalar_mass_coercivity q g hb
  obtain ⟨U, hU, hweak, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique⟩ :=
    exists_native_reversed_scalar_energy S hS hT hKS hreg hb hSc u
  refine ⟨U, hU, hweak, p, hp, hd, hp0, hIE, hIR, EE, hAC, hEC, hEA, hE0,
    hn, hED, hFTC, hTest, hUnique, ?_⟩
  have hmass : p.toFun =ᵐ[timeMeasure T] (fun t => (J (pt t) (j (U t))).comp j) := by
    filter_upwards [hp] with t ht
    rw [ht]
    apply ContinuousLinearMap.ext
    intro b
    exact (hsame (pt t) (U t) b).symm
  have henergy : EE =ᵐ[timeMeasure T] (fun t => J (pt t) (j (U t)) (j (U t))) := by
    filter_upwards [hEA] with t ht
    exact ht.trans (hsame (pt t) (U t) (U t)).symm
  have hpz : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ u).comp j := by
    rw [p.toFun_zero, hp0]
    apply ContinuousLinearMap.ext
    intro b
    exact (hzero u (j b)).symm
  have hEz : EE 0 = J ⟨0, le_rfl, hT.le⟩ u u := by
    rw [hE0, hzero, real_inner_self_eq_norm_sq]
  exact moving_mass_strong_initial_trace hT j (scalarH1ToL2_denseRange q) J hJ hsym
    (inv_pos.2 (Real.sqrt_pos.2 (pow_pos hC _))) hco U p hmass u hpz EE hEC henergy hEz

end DifferentialGeometry.PDE.RicciFlow
