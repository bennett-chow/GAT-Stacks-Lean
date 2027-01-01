/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinEnergy
import RicciFlow.Geometry.Measure.VectorDirichletForm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Time-integrated physical gradient energy of finite adjoint evolution

The actual Dirichlet form supplies time continuity and integrability.
The reversed Ricci-flow energy balance and one-sided integration give
an estimate independent of the finite core, without a derivative at
its final time or an assumed spacetime energy domain.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- The actual finite adjoint evolution has a core-independent integrated gradient bound. -/
theorem reversed_vectorGalerkin_integrated_energy_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {c T K : ℝ} (hT : 0 ≤ T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (γ : ℝ → V) (hγcont : ContinuousOn γ (Icc (0 : ℝ) T))
    (hsol : ∀ t ∈ Ico (0 : ℝ) T, ∃ w : V,
      HasDerivWithinAt γ w (Ici (0 : ℝ)) t ∧
      ∀ v : V, vectorGalerkinMass (S.family.metric (c - t)) J hJ w v +
        vectorAdjointForm (S.family.metric (c - t)) J hJ (γ t) v = 0)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -K ≤ metricScalarAt (S.family.metric (c - t)) x) :
    let H : ℝ → ℝ := fun t =>
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)
    IntervalIntegrable H volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T, 2 * (∫ s in (0 : ℝ)..t, H s) ≤
      vectorGalerkinMass (S.family.metric c) J hJ (γ 0) (γ 0) *
        (1 + max K 0 * t * Real.exp (max K 0 * t)) := by
  let Y : ℝ → ℝ := fun t =>
    vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t)
  let H : ℝ → ℝ := fun t =>
    vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)
  let Y' : ℝ → ℝ := fun t => -2 * H t -
    ∫ x, metricScalarAt (S.family.metric (c - t)) x *
      (S.family.metric (c - t)).inner x (J (γ t) x) (J (γ t) x)
      ∂riemannianVolumeMeasure I M (S.family.metric (c - t))
  let B : ℝ := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  have hYcont : ContinuousOn Y (Icc (0 : ℝ) T) := by
    have hm := vectorGalerkinMass_continuousOn (G := S.family)
      hS.smoothMetric (K := D.regular) Subset.rfl J hJ
    have hr := hm.comp (f := fun t : ℝ => c - t)
      (continuous_const.sub continuous_id).continuousOn hreg
    exact (hr.clm_apply hγcont).clm_apply hγcont
  have hHcont : ContinuousOn H (Icc (0 : ℝ) T) := by
    have hm := vectorDirichletForm_continuousOn hS.smoothMetric
      (K := D.regular) Subset.rfl J hJ
    have hr := hm.comp (f := fun t : ℝ => c - t)
      (continuous_const.sub continuous_id).continuousOn hreg
    exact (hr.clm_apply hγcont).clm_apply hγcont
  have hYnonneg (t : ℝ) : 0 ≤ Y t := integral_nonneg fun x =>
    metric_inner_self_nonneg (S.family.metric (c - t)) x (J (γ t) x)
  have hY0 := hYnonneg 0
  have hYbound : ∀ t ∈ Icc (0 : ℝ) T, Y t ≤ Y 0 * Real.exp (B * t) := by
    intro t ht
    have hb := reversed_vectorGalerkin_mass_bound S hS J hJ hreg γ hγcont hsol
      (K := B) (fun s hs x => (neg_le_neg (le_max_left K 0)).trans (hscalar s hs x)) t ht
    simpa only [Y, sub_zero] using hb
  have hYder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Y (Y' t) (Ici 0) t := by
    intro t ht
    obtain ⟨w, hw, hweak⟩ := hsol t ht
    exact (reversed_vectorGalerkin_energy_balance S hS J hJ
      (hreg t ⟨ht.1, ht.2.le⟩) hw hweak).2.2
  have hdiss : ∀ t ∈ Ico (0 : ℝ) T, Y' t + 2 * H t ≤ B * Y t := by
    intro t ht
    obtain ⟨w, hw, hweak⟩ := hsol t ht
    have hb := reversed_vectorGalerkin_energy_balance S hS J hJ
      (hreg t ⟨ht.1, ht.2.le⟩) hw hweak
    let g := S.family.metric (c - t)
    let q : M → ℝ := fun x => g.inner x (J (γ t) x) (J (γ t) x)
    let μ := riemannianVolumeMeasure I M g
    have hq : Integrable q μ := by
      let : IsFiniteMeasureOnCompacts μ :=
        riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
      apply Continuous.integrable_of_hasCompactSupport
        (contMDiff_metric_inner g (J (γ t)) (J (γ t))).continuous
      exact HasCompactSupport.intro (hJ (γ t)) fun x hx => by
        have hz : J (γ t) x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
        rw [hz, (g.inner x).map_zero₂]
    have hi : -B * (∫ x, q x ∂μ) ≤ ∫ x, metricScalarAt g x * q x ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hq.const_mul (-B)) hb.2.1
        (fun x => mul_le_mul_of_nonneg_right
          ((neg_le_neg (le_max_left K 0)).trans (hscalar t ht x))
          (metric_inner_self_nonneg g x (J (γ t) x)))
    change (-2 * H t - (∫ x, metricScalarAt g x * q x ∂μ)) + 2 * H t ≤
      B * (∫ x, q x ∂μ)
    linarith
  refine ⟨?_, ?_⟩
  · exact (by simpa only [uIcc_of_le hT] using hHcont :
      ContinuousOn H (uIcc (0 : ℝ) T)).intervalIntegrable
  · intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
    have hphi : IntegrableOn (fun s => 2 * H s - B * Y s) (Icc (0 : ℝ) t) :=
      ((continuousOn_const.mul (hHcont.mono hsub)).sub
        (continuousOn_const.mul (hYcont.mono hsub))).integrableOn_Icc
    have hneg : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt (fun z => -Y z) (-Y' s) (Ioi s) s := by
      intro s hs
      exact (hYder s ⟨hs.1.le, hs.2.trans_le ht.2⟩).neg.mono
        (fun z hz => hs.1.le.trans hz.le)
    have hle : ∀ s ∈ Ioo (0 : ℝ) t, 2 * H s - B * Y s ≤ -Y' s := by
      intro s hs
      have h := hdiss s ⟨hs.1.le, hs.2.trans_le ht.2⟩
      linarith
    have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (a := (0 : ℝ)) (b := t) (g := fun s => -Y s) (g' := fun s => -Y' s)
      (φ := fun s => 2 * H s - B * Y s) ht.1
      (hYcont.neg.mono hsub) hneg hphi hle
    have hYi : IntervalIntegrable Y volume 0 t :=
      (by simpa only [uIcc_of_le ht.1] using hYcont.mono hsub :
        ContinuousOn Y (uIcc (0 : ℝ) t)).intervalIntegrable
    have hHi : IntervalIntegrable H volume 0 t :=
      (by simpa only [uIcc_of_le ht.1] using hHcont.mono hsub :
        ContinuousOn H (uIcc (0 : ℝ) t)).intervalIntegrable
    rw [intervalIntegral.integral_sub (hHi.const_mul 2) (hYi.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
    have hmass : (∫ s in (0 : ℝ)..t, Y s) ≤ t * (Y 0 * Real.exp (B * t)) := by
      have hm := intervalIntegral.integral_mono_on ht.1 hYi
        (intervalIntegrable_const (c := Y 0 * Real.exp (B * t))) (fun s hs =>
          (hYbound s (hsub hs)).trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB)) hY0))
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm
    have hYt := hYnonneg t
    have hb := mul_le_mul_of_nonneg_left hmass hB
    change 2 * (∫ s in (0 : ℝ)..t, H s) ≤
      vectorGalerkinMass (S.family.metric c) J hJ (γ 0) (γ 0) *
        (1 + B * t * Real.exp (B * t))
    have heq : vectorGalerkinMass (S.family.metric c) J hJ (γ 0) (γ 0) = Y 0 := by
      simp only [Y, sub_zero]
    rw [heq]
    nlinarith

end DifferentialGeometry.PDE.RicciFlow
end
