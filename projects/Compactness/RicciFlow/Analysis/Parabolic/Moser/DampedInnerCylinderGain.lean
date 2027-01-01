/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DampedPowerGain
import RicciFlow.Analysis.Parabolic.Moser.InnerCylinderMoment
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerReferenceEnergy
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

/-- The proved damped-power Sobolev step controls the actual higher moment
on any measurable inner cylinder where the same spatial and temporal cutoffs
are one. Integrability of that inner moment is a conclusion. All outer moments
retain the original reference volume and original time interval. -/
theorem damped_power_inner_cylinder_gain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L p θ B D ν S κ : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hp : 1 ≤ p) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hν : 2 < ν) (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M q) ^ ((ν - 2) / ν) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwU : tsupport w ⊆ U)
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
    (hderiv : ∀ t ∈ Icc a b, χ' t ≤ D)
    {c : ℝ} (hc : c ∈ Icc a b) {V : Set M} (hV : MeasurableSet V)
    (hχone : ∀ t ∈ Icc c b, χ t = 1) (hwone : ∀ x ∈ V, w x = 1) :
    IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ (p * (2 + 4 / ν))) (Icc c b ×ˢ V)
      (volume.prod (riemannianVolumeMeasure I M q)) ∧
    (∫ z in Icc c b ×ˢ V, u z.1 z.2 ^ (p * (2 + 4 / ν))
      ∂volume.prod (riemannianVolumeMeasure I M q)) ≤
      S * (1 / 2 + κ * (b - a)) *
        ((Real.sqrt (C ^ Module.finrank ℝ E) * L) * (2 * (B + D)) *
          Real.sqrt (L ^ Module.finrank ℝ E) *
            (∫ t in a..b, ∫ x in K, (u t x ^ p) ^ 2
              ∂riemannianVolumeMeasure I M q)) ^ (1 + 2 / ν) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  obtain ⟨hi, hgain⟩ := damped_power_sobolev_gain q g hab hg hC hL hp hθ hB hD hν hS hκ
    hU hsob w hw hw0 hw1 hwU hK hwK u du hu hdu hd hpos hlower hupper hheat hvol hgrad
    hχ hχ' hdχ hbottom hχ01 hderiv
  obtain ⟨hinner, hle⟩ := inner_cylinder_power_le_cutoff hc.1 hV
    (fun t ht x _ => (hpos t ⟨hc.1.trans ht.1, ht.2⟩ x).le) hχone hwone hi
  exact ⟨hinner, hle.trans hgain⟩

end RicciFlow.Analysis.Parabolic
