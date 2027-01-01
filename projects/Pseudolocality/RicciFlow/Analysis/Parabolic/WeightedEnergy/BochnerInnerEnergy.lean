/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BochnerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Analysis.Parabolic.WeightedEnergy.WeightedCutoffContinuity
import RicciFlow.Geometry.Operator.HeatHessianNormContinuity
import RicciFlow.Analysis.Parabolic.Energy.TimeCutoff

/-! # Hessian energy on an inner compact set and later time interval -/
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem compact_hessian_integrability
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (w : M → ℝ)
    (hw : Continuous w) (hc : HasCompactSupport w) :
    (∀ x, 0 ≤ chartHessFrobeniusSq g u x) ∧
    Integrable (fun x => w x ^ 2 * chartHessFrobeniusSq g u x)
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he (x : M) := hessSec_normSq g u.contMDiff x
  have hn : Continuous (fun x => normSq0S g x 2
      (leviHessSec g u u.contMDiff x)) := normSq0S_cont g (leviHessSec g u u.contMDiff)
  have hcont : Continuous (fun x => chartHessFrobeniusSq g u x) :=
    hn.congr (fun x => he x)
  have hw2 : HasCompactSupport (fun x => w x ^ 2) :=
    hc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  refine ⟨fun x => ?_, ((hw.pow 2).mul hcont).integrable_of_hasCompactSupport hw2.mul_right⟩
  rw [← he x]
  exact normSq0S_nonneg g x 2 _

/-- The actual Hessian energy on an inner compact set and later interval is
controlled by the local gradient-square mass with the same cutoff cost. -/
theorem compact_bochner_inner_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d C L S B D : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hcd : c ≤ d) (hac : a < c) (hdb : d < b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {K : Set M} (hK : IsCompact K) (hwK : tsupport w ⊆ K)
    (hL : 0 < L) (hS : 0 ≤ S) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hgradBound : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w,
      (g r).inner x (gradientFun (g r) w x) (gradientFun (g r) w x) ≤ B)
    (hlower : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g r).inner x v v)
    (hupper : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g r).inner x v v ≤ L * q.inner x v v)
    (hscalar : ∀ r ∈ Ioo c d, ∀ x ∈ tsupport w, -S ≤ metricScalarAt (g r) x)
    (η η' : ℝ → ℝ) (hη : ContinuousOn η (Icc c d))
    (hη' : ContinuousOn η' (Icc c d))
    (hdη : ∀ r ∈ Ioo c d, HasDerivAt η (η' r) r) (hbottom : η c = 0)
    (hη01 : ∀ r ∈ Icc c d, η r ∈ Icc 0 1)
    (hderiv : ∀ r ∈ Icc c d, η' r ≤ D)
    {τ : ℝ} (hτ : τ ∈ Icc c d) {V : Set M} (hV : IsCompact V)
    (hwone : ∀ x ∈ V, w x = 1) (hηone : ∀ r ∈ Icc τ d, η r = 1) :
    (∫ r in τ..d, ∫ x in V, chartHessFrobeniusSq (g r) (u r) x
      ∂riemannianVolumeMeasure I M (g r)) ≤
      (4 * B + S + 2 * D) * (∫ r in c..d, ∫ x in K, normGradSqFun (g r) (u r) x
        ∂riemannianVolumeMeasure I M (g r)) := by
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hsub : Icc c d ⊆ Ioo a b := fun r hr => ⟨hac.trans_le hr.1, hr.2.trans_lt hdb⟩
  have hclosed := hflow.metric_local_extension.mono (hsub.trans Ioo_subset_Icc_self)
  have hhess := (RicciFlow.Geometry.Operator.continuousOn_heat_hessianFrobeniusSq
    g hflow u hu heq).mono (prod_mono_left hsub)
  have hc := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hwjoint : ContinuousOn (fun p : ℝ × M => w p.2 ^ 2) (Icc c d ×ˢ univ) :=
    ((hc.comp continuous_snd).pow 2).continuousOn
  let H2 := fun r => ∫ x, w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x
    ∂riemannianVolumeMeasure I M (g r)
  let Inner := fun r => ∫ x in V, chartHessFrobeniusSq (g r) (u r) x
    ∂riemannianVolumeMeasure I M (g r)
  have hH : ContinuousOn H2 (Icc c d) :=
    Integration.Measure.continuousOn_integral_moving_volume_compact hclosed q
      (τ := id) continuousOn_id (fun _ h => h)
      (F := fun r x => w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x)
      ((hwjoint.mul hhess).congr (fun _ _ => rfl)) hwc (fun r hr x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul])
  have hInner : ContinuousOn Inner (Icc c d) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hclosed isCompact_Icc q hV
      (hhess.mono (prod_mono_right (subset_univ _)))
  have hs (r : ℝ) (hr : r ∈ Icc c d) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨hsub hr, mem_univ y⟩)
  have hnonneg (r : ℝ) (hr : r ∈ Icc c d) (x : M) :
      0 ≤ chartHessFrobeniusSq (g r) (u r) x :=
    (compact_hessian_integrability (g r) ⟨u r, hs r hr⟩ w hc hwc).1 x
  have hHi (r : ℝ) (hr : r ∈ Icc c d) :
      Integrable (fun x => w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x)
        (riemannianVolumeMeasure I M (g r)) :=
    (compact_hessian_integrability (g r) ⟨u r, hs r hr⟩ w hc hwc).2
  have hInner_le (r : ℝ) (hr : r ∈ Icc c d) : Inner r ≤ H2 r := by
    calc
      Inner r = ∫ x in V, w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x
          ∂riemannianVolumeMeasure I M (g r) := by
        apply setIntegral_congr_fun hV.measurableSet
        intro x hx
        simp only [hwone x hx, one_pow, one_mul]
      _ ≤ H2 r := setIntegral_le_integral (hHi r hr)
        (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (hnonneg r hr x)))
  have hηH : ContinuousOn (fun r => η r ^ 2 * H2 r) (Icc c d) := (hη.pow 2).mul hH
  have hηHi : IntervalIntegrable (fun r => η r ^ 2 * H2 r) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).2 hηH.integrableOn_Icc
  have hτsub : Icc τ d ⊆ Icc c d := Icc_subset_Icc_left hτ.1
  have hIi : IntervalIntegrable Inner volume τ d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).2
      (hInner.mono hτsub).integrableOn_Icc
  have hηHit : IntervalIntegrable (fun r => η r ^ 2 * H2 r) volume τ d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).2
      (hηH.mono hτsub).integrableOn_Icc
  have hinner : (∫ r in τ..d, Inner r) ≤ ∫ r in c..d, η r ^ 2 * H2 r := by
    calc
      _ ≤ ∫ r in τ..d, η r ^ 2 * H2 r := by
        apply intervalIntegral.integral_mono_on hτ.2 hIi hηHit
        intro r hr
        rw [hηone r hr, one_pow, one_mul]
        exact hInner_le r (hτsub hr)
      _ ≤ _ := intervalIntegral.integral_mono_interval hτ.1 hτ.2 le_rfl
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact mul_nonneg (sq_nonneg _) (integral_nonneg fun x =>
            mul_nonneg (sq_nonneg _) (hnonneg r ⟨hr.1.le, hr.2⟩ x))) hηHi
  have he := compact_bochner_local_energy_le q g hflow hcd hac hdb
    u hu heq w hw hw0 hw1 hK hwK hL hS hB hD hgradBound hlower hupper hscalar
    η η' hη hη' hdη hbottom hη01 hderiv
  have htop : 0 ≤ η d ^ 2 * (∫ x, w x ^ 2 * normGradSqFun (g d) (u d) x
      ∂riemannianVolumeMeasure I M (g d)) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg (g d) (u d) x))
  dsimp only [Inner, H2] at hinner
  linarith only [hinner, he, htop]

end RicciFlow.Analysis.Parabolic
