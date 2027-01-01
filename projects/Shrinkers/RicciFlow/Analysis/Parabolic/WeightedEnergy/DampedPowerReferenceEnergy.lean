/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.ReferenceEnergyTransfer
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual damped-power energy in the fixed reference geometry -/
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

/-- The full damped-power local energy bound is expressed in the original
fixed reference metric and volume. The original compact set and all shorter
closed time intervals are retained. Its explicit constant is independent of
the power exponent and metric derivatives. -/
theorem damped_power_reference_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L p θ B D : ℝ} (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hp : 1 ≤ p) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hD : 0 ≤ D)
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
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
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
      ∂riemannianVolumeMeasure I M q) +
      (∫ t in a..c, χ t ^ 2 * (2 * ∫ x, q.inner x
        (gradientFun q (fun y => u t y ^ p * w y) x)
        (gradientFun q (fun y => u t y ^ p * w y) x)
        ∂riemannianVolumeMeasure I M q)) ≤
      (Real.sqrt (C ^ Module.finrank ℝ E) * L) * (2 * (B + D)) *
        Real.sqrt (L ^ Module.finrank ℝ E) * (∫ t in a..b, ∫ x in K, (u t x ^ p) ^ 2
        ∂riemannianVolumeMeasure I M q) := by
  have hpj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun t x => u t x ^ p)) (Icc a b ×ˢ univ) := by
    intro z hz
    exact (Real.contDiffAt_rpow_const_of_ne (p := p) (hpos z.1 hz.1 z.2).ne')
      |>.comp_contMDiffWithinAt (x := z) (f := Function.uncurry u) (hu z hz)
  have he := damped_power_local_energy_le q g hg (zero_lt_one.trans_le hL) hp hθ hB hD
    w hw hw0 hw1 hK hwK u du hu hdu hd hpos
    (fun t ht x hx => hlower t ht x (hwK hx))
    (fun t ht x hx => hupper t ht x (hwK hx)) hheat hvol hgrad hχ hχ' hdχ hbottom hχ01 hderiv
  exact local_energy_transfer_to_reference q g hg hC hL
    (mul_nonneg (by norm_num) (add_nonneg hB hD)) hw hw0 hK hwK
    (fun t x => u t x ^ p) hpj hlower hupper hχ he

end RicciFlow.Analysis.Parabolic
