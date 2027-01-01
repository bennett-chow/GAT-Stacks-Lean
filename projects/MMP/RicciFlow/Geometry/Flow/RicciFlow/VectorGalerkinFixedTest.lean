/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinDualTime

/-!
# Physical estimates for a fixed finite Galerkin test

The test stays in the evolving finite trial. Its physical mass and Dirichlet bounds
control its scalar pairing, without a norm bound on every vector of the trial.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Evaluation at one test uses only that test's physical mass and Dirichlet bounds. -/
theorem vectorGalerkinDualDerivative_apply_sq_le (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {K A C : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (u z : V) (hm : vectorGalerkinMass g J hJ z z ≤ A)
    (hH : vectorDirichletForm g J hJ z z ≤ C) :
    |vectorGalerkinDualDerivative g J hJ u z| ^ 2 ≤
      2 * K ^ 2 * A * vectorGalerkinMass g J hJ u u +
      2 * C * vectorDirichletForm g J hJ u u := by
  have hm0 : 0 ≤ vectorGalerkinMass g J hJ u u :=
    integral_nonneg fun x => metric_inner_self_nonneg g x (J u x)
  have hH0 : 0 ≤ vectorDirichletForm g J hJ u u := by
    rw [vectorDirichletForm_apply]
    exact integral_nonneg fun x => MetricFiberData.inner_nonneg _ _
  have hr := (integral_ricci_abs_sq_le g hRic J hJ u z).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg K) hm0))
  have hh := (vectorDirichletForm_abs_sq_le g J hJ u z).trans
    (mul_le_mul_of_nonneg_left hH hH0)
  rw [vectorGalerkinDualDerivative_apply]
  simp only [sq_abs] at hr hh ⊢
  nlinarith [sq_nonneg ((∫ x, ricciTensor g x (J u x) (J z x)
    ∂riemannianVolumeMeasure I M g) + vectorDirichletForm g J hJ u z)]

private theorem time_dual_ftc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {m d : ℝ → X} {T : ℝ}
    (hm : ContinuousOn m (Icc (0 : ℝ) T)) (hd : ContinuousOn d (Icc (0 : ℝ) T))
    (hder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt m (d t) (Ici (0 : ℝ)) t)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable d volume s t ∧ m t - m s = ∫ τ in s..t, d τ := by
  have hsub : uIcc s t ⊆ Icc (0 : ℝ) T := uIcc_subset_Icc hs ht
  have hi : IntervalIntegrable d volume s t := (hd.mono hsub).intervalIntegrable
  refine ⟨hi, (intervalIntegral.integral_eq_sub_of_hasDeriv_right (hm.mono hsub) ?_ hi).symm⟩
  intro x hx
  have hx0 : 0 ≤ x := (le_min hs.1 ht.1).trans hx.1.le
  have hxT : x < T := hx.2.trans_le (max_le hs.2 ht.2)
  exact (hder x ⟨hx0, hxT⟩).mono (fun y hy => hx0.trans hy.le)

private theorem time_dual_holder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {m d : ℝ → X} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hm : ContinuousOn m (Icc (0 : ℝ) T)) (hd : ContinuousOn d (Icc (0 : ℝ) T))
    (hder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt m (d t) (Ici (0 : ℝ)) t)
    (hb : (∫ τ in (0 : ℝ)..T, ‖d τ‖ ^ 2) ≤ R ^ 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖m t - m s‖ ≤ R * Real.sqrt |t - s| := by
  have hordered {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb' : b ∈ Icc (0 : ℝ) T)
      (hab : a ≤ b) : ‖m b - m a‖ ≤ R * Real.sqrt (b - a) := by
    have hdab := hd.mono (Icc_subset_Icc ha.1 hb'.2)
    have hcs := DifferentialGeometry.Analysis.integral_sq_le_measure_mul_integral_sq
      (ContinuousOn.memLp_restrict_compact (μ := volume) isCompact_Icc hdab 2).norm
    have hmeasure : (volume.restrict (Icc a b)).real univ = b - a := by
      rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [hmeasure, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hcs
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := d) hab
    rw [← (time_dual_ftc hm hd hder ha hb').2] at hnorm
    have hnonneg : 0 ≤ ∫ τ in a..b, ‖d τ‖ :=
      intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hnorm
    have hi : IntervalIntegrable (fun τ => ‖d τ‖ ^ 2) volume 0 T :=
      (hd.norm.pow 2).intervalIntegrable_of_Icc hT
    have hmono := intervalIntegral.integral_mono_interval ha.1 hab hb'.2
      (Eventually.of_forall fun τ => sq_nonneg ‖d τ‖) hi
    have hupper := hmono.trans hb
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]
    have hprod := mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr hab)
    nlinarith [hsq.trans hcs]
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hordered hs ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hordered ht hs hts

/-- A fixed native test has physical time-square and square-root continuity bounds.
    The arbitrary solution needs no injectivity or scalar lower-bound premise. -/
theorem IsReversedVectorGalerkinOn.fixed_test_time_bounds
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)}
    {c T K A C M0 E1 : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {γ : ℝ → V} (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    (z : V) (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM0 : 0 ≤ M0) (hE1 : 0 ≤ E1)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v)
    (hmass : ∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t) ≤ M0)
    (henergy : IntervalIntegrable (fun t =>
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) volume 0 T)
    (henergy_bound : (∫ t in (0 : ℝ)..T,
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) ≤ E1)
    (htestmass : ∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ z z ≤ A)
    (htestenergy : ∀ t ∈ Icc (0 : ℝ) T,
      vectorDirichletForm (S.family.metric (c - t)) J hJ z z ≤ C) :
    let g := fun t => S.family.metric (c - t)
    let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) z
    let d := fun t => vectorGalerkinDualDerivative (g t) J hJ (γ t) z
    let L := 2 * K ^ 2 * A * T * M0 + 2 * C * E1
    (∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun x => (g t).inner x (J (γ t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => (MetricFiberData.hom (tangentMetricData (g t) x).metric
        (tangentMetricData (g t) x).metric).inner
        ((LeviCivita (g t)).toFun (J (γ t)) x).toLinearMap
        ((LeviCivita (g t)).toFun (J z) x).toLinearMap)
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => ricciTensor (g t) x (J (γ t) x) (J z x))
        (riemannianVolumeMeasure I M (g t)) ∧
      Integrable (fun x => metricScalarAt (g t) x * (g t).inner x (J (γ t) x) (J z x))
        (riemannianVolumeMeasure I M (g t))) ∧
    ContinuousOn m (Icc (0 : ℝ) T) ∧ ContinuousOn d (Icc (0 : ℝ) T) ∧
    (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt m (d t) (Ici (0 : ℝ)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, |d t| ^ 2 ≤
      2 * K ^ 2 * A * vectorGalerkinMass (g t) J hJ (γ t) (γ t) +
      2 * C * vectorDirichletForm (g t) J hJ (γ t) (γ t)) ∧
    IntervalIntegrable d volume 0 T ∧
    IntervalIntegrable (fun t => |d t| ^ 2) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, |d t| ^ 2) ≤ L ∧
    (∀ t ∈ Icc (0 : ℝ) T, |m t| ≤ Real.sqrt A * Real.sqrt M0) ∧
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable d volume s t ∧ (m t - m s = ∫ τ in s..t, d τ) ∧
      |m t - m s| ≤ Real.sqrt L * Real.sqrt |t - s| := by
  dsimp only
  let g := fun t => S.family.metric (c - t)
  let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) z
  let d := fun t => vectorGalerkinDualDerivative (g t) J hJ (γ t) z
  let L := 2 * K ^ 2 * A * T * M0 + 2 * C * E1
  obtain ⟨hm', hd', hder'⟩ := hγ.dual_regularity hS hT hreg
  have hm : ContinuousOn m (Icc (0 : ℝ) T) := hm'.clm_apply continuousOn_const
  have hd : ContinuousOn d (Icc (0 : ℝ) T) := hd'.clm_apply continuousOn_const
  have hder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt m (d t) (Ici (0 : ℝ)) t := by
    intro t ht
    exact hasDerivWithinAt_clm_apply.mp (hder' t ht) z
  have hp : ∀ t ∈ Icc (0 : ℝ) T, |d t| ^ 2 ≤
      2 * K ^ 2 * A * vectorGalerkinMass (g t) J hJ (γ t) (γ t) +
      2 * C * vectorDirichletForm (g t) J hJ (γ t) (γ t) :=
    fun t ht => vectorGalerkinDualDerivative_apply_sq_le (g t) J hJ (hRic t ht)
      (γ t) z (htestmass t ht) (htestenergy t ht)
  have hiD : IntervalIntegrable d volume 0 T := hd.intervalIntegrable_of_Icc hT.le
  have hiSq : IntervalIntegrable (fun t => |d t| ^ 2) volume 0 T :=
    (hd.abs.pow 2).intervalIntegrable_of_Icc hT.le
  have hKsq : 0 ≤ K ^ 2 := by simpa only [pow_two] using mul_nonneg hK hK
  have hcoef : 0 ≤ 2 * K ^ 2 * A := mul_nonneg (mul_nonneg (by norm_num) hKsq) hA
  have hL : 0 ≤ L :=
    add_nonneg (mul_nonneg (mul_nonneg hcoef hT.le) hM0)
      (mul_nonneg (mul_nonneg (by norm_num) hC) hE1)
  have hiBound : (∫ t in (0 : ℝ)..T, |d t| ^ 2) ≤ L := by
    have hi := intervalIntegral.integral_mono_on hT.le hiSq
      ((intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => 2 * K ^ 2 * A * M0) volume 0 T).add (henergy.const_mul (2 * C)))
      (fun t ht => (hp t ht).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hmass t ht) hcoef) le_rfl))
    rw [intervalIntegral.integral_add intervalIntegrable_const (henergy.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
      smul_eq_mul] at hi
    have hh := mul_le_mul_of_nonneg_left henergy_bound (show 0 ≤ 2 * C by positivity)
    dsimp only [L]
    nlinarith
  have hmBound : ∀ t ∈ Icc (0 : ℝ) T, |m t| ≤ Real.sqrt A * Real.sqrt M0 := by
    intro t ht
    have hnonneg : 0 ≤ vectorGalerkinMass (g t) J hJ (γ t) (γ t) :=
      integral_nonneg fun x => metric_inner_self_nonneg (g t) x (J (γ t) x)
    have hsq := (vectorGalerkinMass_abs_sq_le (g t) J hJ (γ t) z).trans
      ((mul_le_mul_of_nonneg_left (htestmass t ht) hnonneg).trans
        (mul_le_mul_of_nonneg_right (hmass t ht) hA))
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hM0]
    nlinarith
  refine ⟨(hγ.weak_identity hS hT hreg z).1, hm, hd, hder, hp,
    hiD, hiSq, hiBound, hmBound, ?_⟩
  intro s hs t ht
  have hf := time_dual_ftc hm hd hder hs ht
  refine ⟨hf.1, hf.2, ?_⟩
  have hb : (∫ τ in (0 : ℝ)..T, ‖d τ‖ ^ 2) ≤ (Real.sqrt L) ^ 2 := by
    simpa only [Real.norm_eq_abs, Real.sq_sqrt hL] using hiBound
  simpa only [Real.norm_eq_abs] using
    time_dual_holder hT.le (Real.sqrt_nonneg L) hm hd hder hb hs ht

end DifferentialGeometry.PDE.RicciFlow
