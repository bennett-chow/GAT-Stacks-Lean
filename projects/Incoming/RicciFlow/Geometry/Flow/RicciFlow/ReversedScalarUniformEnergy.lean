/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarGalerkin
import RicciFlow.Analysis.Parabolic.TimeSobolev.EnergyDissipationGronwall

/-! # Trial-independent physical energy of the reversed scalar adjoint -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow

private lemma memLp_slab {X : Type*} [NormedAddCommGroup X] {T : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc (0 : ℝ) T)) : MemLp f 2 (timeMeasure T) := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) A
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hA t ht

private lemma slab_integral {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    (∫ r, f r ∂timeMeasure T) = ∫ r in (0 : ℝ)..T, f r := by
  rw [timeMeasure, intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]

private lemma energy_bounds {T KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (Y d Q : ℝ → ℝ)
    (hY : ContinuousOn Y (Icc 0 T)) (hd : ContinuousOn d (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T))
    (hYn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Y t)
    (hdn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ d t)
    (hder : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt Y (Q t) (Icc 0 T) t)
    (hrate : ∀ t ∈ Icc (0 : ℝ) T, Q t + 2 * d t ≤ KS * Y t) :
    (∀ t ∈ Icc (0 : ℝ) T,
      Y t + 2 * (∫ r in (0 : ℝ)..t, d r) ≤ Y 0 * Real.exp (KS * t)) ∧
    (∫ r, Y r + d r ∂timeMeasure T) ≤ (T + 1 / 2) * (Y 0 * Real.exp (KS * T)) := by
  have hdi : Integrable d (timeMeasure T) := hd.integrableOn_Icc
  have hYi : Integrable Y (timeMeasure T) := hY.integrableOn_Icc
  have hQi : Integrable Q (timeMeasure T) := hQ.integrableOn_Icc
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Y t - Y 0 = ∫ r in (0 : ℝ)..t, Q r := by
    have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hY.mono hsub)
    · intro r hr
      exact (hder r ⟨hr.1.le, hr.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
    · exact (hQ.mono hsub).intervalIntegrable_of_Icc ht.1
  have hb := energy_and_dissipation_le_exp hT hKS Y d Q hY hdi hQi
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hdn t ht)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hrate t ht) hFTC
  refine ⟨hb, ?_⟩
  let A := Y 0 * Real.exp (KS * T)
  have hY0 : 0 ≤ Y 0 := hYn 0 ⟨le_rfl, hT.le⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Y t ≤ A := by
    have hi : 0 ≤ ∫ r in (0 : ℝ)..t, d r :=
      intervalIntegral.integral_nonneg ht.1 (fun r hr => hdn r ⟨hr.1, hr.2.trans ht.2⟩)
    have he : Y 0 * Real.exp (KS * t) ≤ A :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hKS)) hY0
    linarith [hb t ht]
  have hmass : (∫ r, Y r ∂timeMeasure T) ≤ T * A := by
    have hh := integral_mono_ae hYi (integrable_const A) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hpoint r hr)
    simpa only [timeMeasure, integral_const, measureReal_restrict_apply_univ,
      Real.volume_real_Icc, sub_zero, max_eq_left hT.le, smul_eq_mul] using hh
  have henergy : (∫ r, d r ∂timeMeasure T) ≤ A / 2 := by
    rw [slab_integral hT.le]
    linarith [hb T ⟨hT.le, le_rfl⟩, hYn T ⟨hT.le, le_rfl⟩]
  rw [integral_add hYi hdi]
  linarith

private lemma reference_bound {X : Type*} [NormedAddCommGroup X]
    {T L A : ℝ} (hL : 0 ≤ L) (f : ℝ → X) (hf : MemLp f 2 (timeMeasure T))
    (Y d : ℝ → ℝ) (hY : Integrable Y (timeMeasure T)) (hd : Integrable d (timeMeasure T))
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ^ 2 ≤ L * (Y t + d t))
    (hI : (∫ t, Y t + d t ∂timeMeasure T) ≤ A) :
    (∫ t, ‖f t‖ ^ 2 ∂timeMeasure T) ≤ L * A := by
  have hh := integral_mono_ae hf.norm.integrable_sq ((hY.add hd).const_mul L) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t ht)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hI hL)

private lemma rate_dissipation {y d r k : ℝ} (h : -k * y ≤ r) :
    -2 * d - r + 2 * d ≤ k * y := by linarith

private lemma diagonal_continuity {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    {A : K → X → X → ℝ} (hA : Continuous (fun p : K × (X × X) => A p.1 p.2.1 p.2.2))
    {p : ℝ → K} (hp : Continuous p) {f : ℝ → X} {S : Set ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun t => A (p t) (f t) (f t)) S :=
  hA.comp_continuousOn (hp.continuousOn.prodMk (hf.prodMk hf))

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma native_forms_continuity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
 :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    Continuous (fun p : K × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyMass q g hb p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyEnergy q g hb p.1 p.2.1 p.2.2) := by
  intro q g K
  let Drev : RealTimeInterval :=
    { carrier := {t : ℝ | c - t ∈ D.carrier}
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
      (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ht) (fun _ ht => ht)
  exact scalarMetricFamilyForms_continuous q hg hreg hb

private lemma native_curve_rate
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
    (f : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (hfc : ContinuousOn f (Icc (0 : ℝ) T))
 :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let j := scalarH1ToL2 q
    let rate := fun t => ∫ x, metricScalarAt (g t) x * (j (f t) x * j (f t) x)
      ∂riemannianVolumeMeasure I M (g t)
    ContinuousOn rate K ∧ (∀ t ∈ K, -KS * m (pt t) (f t) (f t) ≤ rate t) := by
  intro q g K pt m j rate
  obtain ⟨R, hR, hcompat, hRc, _hftc, _hRd, _hRb⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have heq (t : ℝ) (ht : t ∈ K) : R (pt t) (j (f t)) (j (f t)) = rate t := by
    simpa only [pt, projIcc_of_mem hT.le ht] using (hR ⟨t, ht⟩ (j (f t)) (j (f t))).2
  have hp : ContinuousOn (fun t => (pt t, (j (f t), j (f t)))) K :=
    (continuous_projIcc (h := hT.le)).continuousOn.prodMk
      ((j.continuous.comp_continuousOn hfc).prodMk (j.continuous.comp_continuousOn hfc))
  have hc : ContinuousOn (fun t => R (pt t) (j (f t)) (j (f t))) K :=
    hRc.comp_continuousOn hp
  refine ⟨hc.congr (fun t ht => (heq t ht).symm), ?_⟩
  intro t ht
  have hm := scalarL2MetricFamilyMass_pair q g hb (⟨t, ht⟩ : K) (j (f t)) (j (f t))
  have hri := (hR ⟨t, ht⟩ (j (f t)) (j (f t))).1
  have hy : m (pt t) (f t) (f t) = ∫ x, j (f t) x * j (f t) x
      ∂riemannianVolumeMeasure I M (g t) := by
    rw [← hm.2, hcompat]
    simp only [m, pt, projIcc_of_mem hT.le ht]
    rfl
  rw [hy, ← integral_const_mul]
  exact integral_mono (hm.1.const_mul (-KS)) hri
    (fun x => mul_le_mul_of_nonneg_right (abs_le.mp (hSc t ht x)).1 (mul_self_nonneg _))

private lemma transport_self_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q g : SmoothRiemannianMetric I M) {C : ℝ} (he : g = q)
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (a : TensorH1Compl q 0 0) :
    ⟪scalarH1ToL2 g (scalarH1MetricEquiv q g hb a),
      scalarH1ToL2 g (scalarH1MetricEquiv q g hb a)⟫_ℝ = ‖scalarH1ToL2 q a‖ ^ 2 := by
  subst g
  rw [scalarH1MetricEquiv_self]
  exact real_inner_self_eq_norm_sq _

private lemma native_initial_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (f : ℝ → TensorH1Compl (S.family.metric c) 0 0)
 :
    scalarMetricFamilyMass (S.family.metric c) (fun t => S.family.metric (c - t)) hb
      (projIcc 0 T hT.le 0) (f 0) (f 0) = ‖scalarH1ToL2 (S.family.metric c) (f 0)‖ ^ 2 := by
  rw [projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]
  exact transport_self_mass (S.family.metric c) (S.family.metric (c - 0))
    (congrArg S.family.metric (sub_zero c)) (hb 0 ⟨le_rfl, hT.le⟩) (f 0)


private lemma native_curve_energy_data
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
    (f : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (hfc : ContinuousOn f (Icc (0 : ℝ) T))
 :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let Y := fun t => m (pt t) (f t) (f t)
    let d := fun t => e (pt t) (f t) (f t)
    let Q := fun t => -2 * d t - (∫ x, metricScalarAt (g t) x * (j (f t) x * j (f t) x)
      ∂riemannianVolumeMeasure I M (g t))
    ContinuousOn Y K ∧ ContinuousOn d K ∧ ContinuousOn Q K ∧
      (∀ t ∈ K, 0 ≤ Y t) ∧ (∀ t ∈ K, 0 ≤ d t) ∧
      (∀ t ∈ K, Q t + 2 * d t ≤ KS * Y t) := by
  intro q g K pt m e j Y d Q
  have hd := native_forms_continuity S hS hreg hb
  have hYc : ContinuousOn Y K :=
    diagonal_continuity (A := fun t a b => m t a b) (p := pt) hd.1 continuous_projIcc hfc
  have hdc : ContinuousOn d K :=
    diagonal_continuity (A := fun t a b => e t a b) (p := pt) hd.2 continuous_projIcc hfc
  obtain ⟨hrc, hcurv⟩ := native_curve_rate S hS hT hKS hreg hb hSc f hfc
  have hQc : ContinuousOn Q K := (continuousOn_const.mul hdc).sub hrc
  have hYn (t : ℝ) (_ht : t ∈ K) : 0 ≤ Y t :=
    (scalarMetricFamilyForms_norm q g hb (pt t) (f t)).1
  have hdn (t : ℝ) (_ht : t ∈ K) : 0 ≤ d t :=
    (scalarMetricFamilyForms_norm q g hb (pt t) (f t)).2.1
  have hdr (t : ℝ) (ht : t ∈ K) : Q t + 2 * d t ≤ KS * Y t := by
    exact rate_dissipation (hcurv t ht)
  exact ⟨hYc, hdc, hQc, hYn, hdn, hdr⟩

private lemma native_curve_energy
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
    (f : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (hfc : ContinuousOn f (Icc (0 : ℝ) T))
    (hE : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => scalarMetricFamilyMass (S.family.metric c)
        (fun s => S.family.metric (c - s)) hb (projIcc 0 T hT.le r) (f r) (f r))
        (-2 * scalarMetricFamilyEnergy (S.family.metric c)
          (fun s => S.family.metric (c - s)) hb (projIcc 0 T hT.le t) (f t) (f t) -
          (∫ x, metricScalarAt (S.family.metric (c - t)) x *
            (scalarH1ToL2 (S.family.metric c) (f t) x *
              scalarH1ToL2 (S.family.metric c) (f t) x)
            ∂riemannianVolumeMeasure I M (S.family.metric (c - t)))) (Icc 0 T) t) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    (∀ t ∈ K, m (pt t) (f t) (f t) +
      2 * (∫ r in (0 : ℝ)..t, e (pt r) (f r) (f r)) ≤
        m (pt 0) (f 0) (f 0) * Real.exp (KS * t)) ∧
    (∫ r, m (pt r) (f r) (f r) + e (pt r) (f r) (f r) ∂timeMeasure T) ≤
      (T + 1 / 2) * (m (pt 0) (f 0) (f 0) * Real.exp (KS * T)) := by
  intro q g K pt m e
  obtain ⟨hYc, hdc, hQc, hYn, hdn, hdr⟩ :=
    native_curve_energy_data S hS hT hKS hreg hb hSc f hfc
  exact energy_bounds hT hKS _ _ _ hYc hdc hQc hYn hdn hE hdr


private lemma native_curve_bounds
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
    (f : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (hfc : ContinuousOn f (Icc (0 : ℝ) T))
    (hE : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => scalarMetricFamilyMass (S.family.metric c)
        (fun s => S.family.metric (c - s)) hb (projIcc 0 T hT.le r) (f r) (f r))
        (-2 * scalarMetricFamilyEnergy (S.family.metric c)
          (fun s => S.family.metric (c - s)) hb (projIcc 0 T hT.le t) (f t) (f t) -
          (∫ x, metricScalarAt (S.family.metric (c - t)) x *
            (scalarH1ToL2 (S.family.metric c) (f t) x *
              scalarH1ToL2 (S.family.metric c) (f t) x)
            ∂riemannianVolumeMeasure I M (S.family.metric (c - t)))) (Icc 0 T) t) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    MemLp f 2 (timeMeasure T) ∧
      Integrable (fun r => e (pt r) (f r) (f r)) (timeMeasure T) ∧
      (∀ t : K,
        m t (f t) (f t) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (f r) (f r)) ≤
            ‖j (f 0)‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
      ((∫ r, ‖f r‖ ^ 2 ∂timeMeasure T) ≤
        (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
          (‖j (f 0)‖ ^ 2 * Real.exp (KS * T))) := by
  intro q g K pt m e j
  let Y : ℝ → ℝ := fun t => m (pt t) (f t) (f t)
  let d : ℝ → ℝ := fun t => e (pt t) (f t) (f t)
  have hflp : MemLp f 2 (timeMeasure T) := memLp_slab hfc
  have hd := native_forms_continuity S hS hreg hb
  have hYc : ContinuousOn Y K :=
    diagonal_continuity (A := fun t a b => m t a b) (p := pt) hd.1 continuous_projIcc hfc
  have hdc : ContinuousOn d K :=
    diagonal_continuity (A := fun t a b => e t a b) (p := pt) hd.2 continuous_projIcc hfc
  have hbnd : (∀ t ∈ K, Y t + 2 * (∫ r in (0 : ℝ)..t, d r) ≤
      Y 0 * Real.exp (KS * t)) ∧
      (∫ r, Y r + d r ∂timeMeasure T) ≤ (T + 1 / 2) * (Y 0 * Real.exp (KS * T)) :=
    native_curve_energy S hS hT hKS hreg hb hSc f hfc hE
  have hzero : Y 0 = ‖j (f 0)‖ ^ 2 := native_initial_mass S hT hb f
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hC : 1 ≤ C := (hb 0 ⟨le_rfl, hT.le⟩).1
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hC)
  have hn (t : ℝ) (_ht : t ∈ K) : ‖f t‖ ^ 2 ≤ L * (Y t + d t) :=
    (scalarMetricFamilyForms_norm q g hb (pt t) (f t)).2.2.2.2
  have hnorm := reference_bound hL f hflp Y d hYc.integrableOn_Icc hdc.integrableOn_Icc
    hn hbnd.2
  refine ⟨hflp, hdc.integrableOn_Icc, ?_, ?_⟩
  · intro t
    have hh := hbnd.1 t t.property
    rw [hzero] at hh
    change m (pt t) (f t) (f t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), d r) ≤ _ at hh
    have he : pt (t : ℝ) = t := projIcc_of_mem hT.le t.property
    rw [he] at hh
    exact hh
  · rw [hzero] at hnorm
    simpa only [L, mul_assoc] using hnorm


/-- The same native scalar adjoint has physical mass, dissipation and H1 bounds
independent of the finite trial dimension and map. -/
theorem exists_reversed_scalarGalerkin_uniform_energy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (J : W →L[ℝ] TensorH1Compl (S.family.metric c) 0 0)
    (hJ : Function.Injective J) (v₀ : W) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    let pt : ℝ → K := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    ∃ γ : ℝ → W, γ 0 = v₀ ∧ ContinuousOn γ K ∧
      MemLp (fun t => J (γ t)) 2 (timeMeasure T) ∧
      Integrable (fun r => e (pt r) (J (γ r)) (J (γ r))) (timeMeasure T) ∧
      (∀ t : K,
        m t (J (γ t)) (J (γ t)) +
          2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (J (γ r)) (J (γ r))) ≤
            ‖j (J v₀)‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
      ((∫ r, ‖J (γ r)‖ ^ 2 ∂timeMeasure T) ≤
        (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
          (‖j (J v₀)‖ ^ 2 * Real.exp (KS * T))) ∧
      ∀ (t : ℝ) (_ht : t ∈ K), ∃ w : W,
        HasDerivWithinAt γ w K t ∧
        (∀ v : W,
          Integrable (fun x => metricScalarAt (g t) x * (j (J (γ t)) x * j (J v) x))
            (riemannianVolumeMeasure I M (g t)) ∧
          m (pt t) (J w) (J v) + e (pt t) (J (γ t)) (J v) +
            (∫ x, metricScalarAt (g t) x * (j (J (γ t)) x * j (J v) x)
              ∂riemannianVolumeMeasure I M (g t)) = 0) ∧
        (∀ v : W,
          HasDerivWithinAt (fun r => m (pt r) (J (γ r)) (J v))
            (-e (pt t) (J (γ t)) (J v)) K t) ∧
        HasDerivWithinAt (fun r => m (pt r) (J (γ r)) (J (γ r)))
          (-2 * e (pt t) (J (γ t)) (J (γ t)) -
            (∫ x, metricScalarAt (g t) x * (j (J (γ t)) x * j (J (γ t)) x)
              ∂riemannianVolumeMeasure I M (g t))) K t := by
  intro q g K pt m e j
  obtain ⟨γ, hγ0, hγc, hsol⟩ :=
    exists_reversed_scalarGalerkin_mass_dual S hS hT hKS hreg hb hSc J hJ v₀
  have hE (t : ℝ) (ht : t ∈ K) := (hsol t ht).choose_spec.2.2.2
  have hbnd := native_curve_bounds S hS hT hKS hreg hb hSc
    (fun t => J (γ t)) (J.continuous.comp_continuousOn hγc) hE
  refine ⟨γ, hγ0, hγc, hbnd.1, hbnd.2.1, ?_, ?_, hsol⟩
  · simpa only [hγ0] using hbnd.2.2.1
  · simpa only [hγ0] using hbnd.2.2.2

end DifferentialGeometry.PDE.RicciFlow
