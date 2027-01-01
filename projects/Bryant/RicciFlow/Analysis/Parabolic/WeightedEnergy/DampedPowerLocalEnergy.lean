/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerTimeCutoff
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Quantitative local energy on every original subinterval -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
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

/-- Every original subinterval has an actual endpoint-mass plus integrated
full-dissipation bound by the outer local square mass. The constant is exactly
twice the sum of the spatial squared-gradient and temporal cutoff costs and is
independent of the power exponent and all metric derivatives. Joint smoothness
on the original closed slab discharges the powered-Laplacian continuity input. -/
theorem damped_power_local_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L p θ B D : ℝ} (hg : LocallySmoothOn g (Icc a b))
    (hL : 0 < L) (hp : 1 ≤ p) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {K : Set M} (hK : IsCompact K) (hwK : tsupport w ⊆ K)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ)
    (hgrad : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w,
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ B)
    {χ χ' : ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (hχ' : ContinuousOn χ' (Icc a b))
    (hdχ : ∀ t ∈ Ioo a b, HasDerivAt χ (χ' t) t) (hbottom : χ a = 0)
    (hχ01 : ∀ t ∈ Icc a b, χ t ∈ Icc 0 1)
    (hderiv : ∀ t ∈ Icc a b, χ' t ≤ D) :
    ∀ c ∈ Icc a b,
    χ c ^ 2 * (∫ x, w x ^ 2 * (u c x ^ p) ^ 2
      ∂riemannianVolumeMeasure I M (g c)) +
      (∫ t in a..c, χ t ^ 2 * (2 * ∫ x, (g t).inner x
        (gradientFun (g t) (fun y => u t y ^ p * w y) x)
        (gradientFun (g t) (fun y => u t y ^ p * w y) x)
        ∂riemannianVolumeMeasure I M (g t))) ≤
      2 * (B + D) * (∫ t in a..b, ∫ x in K, (u t x ^ p) ^ 2
        ∂riemannianVolumeMeasure I M (g t)) := by
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hpj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => u t x ^ p)) (Icc a b ×ˢ univ) := by
    intro z hz
    exact (Real.contDiffAt_rpow_const_of_ne (p := p) (hpos z.1 hz.1 z.2).ne')
      |>.comp_contMDiffWithinAt (x := z) (f := Function.uncurry u) (hu z hz)
  have hps (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => u t x ^ p) :=
    hpj.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hlap := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg.contMDiffOn hpj).continuousOn
  let F (t : ℝ) := ∫ x, w x ^ 2 * (u t x ^ p) ^ 2
    ∂riemannianVolumeMeasure I M (g t)
  let R (t : ℝ) := ∫ x, (u t x ^ p) ^ 2 * (g t).inner x
    (gradientFun (g t) w x) (gradientFun (g t) w x)
    ∂riemannianVolumeMeasure I M (g t)
  let H (t : ℝ) := ∫ x in K, (u t x ^ p) ^ 2
    ∂riemannianVolumeMeasure I M (g t)
  obtain ⟨hFc, hRc, _, _⟩ := local_energy_continuousOn_closed_interval
    q g hg hL hw hw0 hwc (fun t x => u t x ^ p) hpj.continuousOn hps hlap hlower hupper
  have hHc : ContinuousOn H (Icc a b) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK
      ((hpj.continuousOn.pow 2).mono (prod_mono_right (subset_univ K)))
  have hcost (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ H t ∧ R t ≤ B * H t := by
    have h := compact_cutoff_cost_le (g t) hK hB hw hw0 hw1 hwK
      (hps t ht).continuous (hgrad t ht)
    exact h.2.2
  intro c hc
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  have hsubo : Ioo a c ⊆ Ioo a b := Ioo_subset_Ioo_right hc.2
  have he := damped_power_time_cutoff_energy_le q g hc.1 (hg.mono hsub) hL hp hθ
    w hw hw0 hwc u du (hu.continuousOn.mono (prod_mono_left hsub))
    (hdu.mono (prod_mono_left hsubo)) (fun t ht => hd t (hsubo ht))
    (fun t ht => hs t (hsub ht)) (fun t ht => hpos t (hsub ht))
    (hlap.mono (prod_mono_left hsub))
    (fun t ht => hlower t (hsub ht)) (fun t ht => hupper t (hsub ht))
    (fun t ht => hheat t (hsubo ht)) (fun t ht => hvol t (hsubo ht))
    (hχ.mono hsub) (hχ'.mono hsub) (fun t ht => hdχ t (hsubo ht)) hbottom
  apply he.trans
  exact energy_time_cutoff_cost_le hc hB hD hFc hRc hHc hχ hχ'
    (fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun t _ => integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg (g t) x _))
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (fun t ht => (hcost t ht).1) (fun t ht => (hcost t ht).2) hχ01 hderiv

end RicciFlow.Analysis.Parabolic
