/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPower
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LocalEnergyContinuity
import RicciFlow.Analysis.Parabolic.Energy.TimeCutoff

/-! # Actual integrated local energy of damped powers -/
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

/-- The actual moving local energy of every positive damped real power satisfies
an integrated Caccioppoli inequality, including the original top time face. The
spatial cutoff is only locally Lipschitz. The two cutoff costs have coefficient
two, independently of the exponent. All time-integrability inputs are proved
from local qualitative regularity, without bounds on metric derivatives. -/
theorem damped_power_time_cutoff_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L p θ : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hL : 0 < L) (hp : 1 ≤ p) (hθ : 0 ≤ θ)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hwc : HasCompactSupport w)
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hs : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlap : ContinuousOn (fun z : ℝ × M =>
      laplacian (LeviCivita (g z.1)) (g z.1) (fun x => u z.1 x ^ p) z.2)
      (Icc a b ×ˢ univ))
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ)
    {χ χ' : ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (hχ' : ContinuousOn χ' (Icc a b))
    (hdχ : ∀ t ∈ Ioo a b, HasDerivAt χ (χ' t) t) (hbottom : χ a = 0) :
    χ b ^ 2 * (∫ x, w x ^ 2 * (u b x ^ p) ^ 2
      ∂riemannianVolumeMeasure I M (g b)) +
      (∫ t in a..b, χ t ^ 2 * (2 * ∫ x, (g t).inner x
        (gradientFun (g t) (fun y => u t y ^ p * w y) x)
        (gradientFun (g t) (fun y => u t y ^ p * w y) x)
        ∂riemannianVolumeMeasure I M (g t))) ≤
      (∫ t in a..b, χ t ^ 2 * (2 * ∫ x, (u t x ^ p) ^ 2 * (g t).inner x
        (gradientFun (g t) w x) (gradientFun (g t) w x)
        ∂riemannianVolumeMeasure I M (g t)) +
        2 * χ t * χ' t * (∫ x, w x ^ 2 * (u t x ^ p) ^ 2
          ∂riemannianVolumeMeasure I M (g t))) := by
  let F (t : ℝ) := ∫ x, w x ^ 2 * (u t x ^ p) ^ 2
    ∂riemannianVolumeMeasure I M (g t)
  let G (t : ℝ) := 2 * ∫ x, (g t).inner x
    (gradientFun (g t) (fun y => u t y ^ p * w y) x)
    (gradientFun (g t) (fun y => u t y ^ p * w y) x)
    ∂riemannianVolumeMeasure I M (g t)
  let R (t : ℝ) := 2 * ∫ x, (u t x ^ p) ^ 2 * (g t).inner x
    (gradientFun (g t) w x) (gradientFun (g t) w x)
    ∂riemannianVolumeMeasure I M (g t)
  have hpc : ContinuousOn (Function.uncurry (fun t x => u t x ^ p))
      (Icc a b ×ˢ univ) :=
    hu.rpow_const (fun _ _ => Or.inr (zero_le_one.trans hp))
  have hps (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => u t x ^ p) := by
    intro x
    exact ((Real.contDiffAt_rpow_const_of_ne (p := p) (hpos t ht x).ne').comp_contMDiffAt
      (x := x) (hs t ht x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨hF, hR, hG, _⟩ := local_energy_continuousOn_closed_interval
    q g hg hL hw hw0 hwc (fun t x => u t x ^ p) hpc hps hlap hlower hupper
  have hdF (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F (deriv F t) t ∧ deriv F t + G t ≤ R t := by
    obtain ⟨D, hD, hle⟩ := compact_damped_power_energy_hasDerivAt_le
      g isOpen_Ioo ((hg.mono Ioo_subset_Icc_self).contMDiffOn)
      w hw hw0 hwc u du (hu.mono (prod_mono_left Ioo_subset_Icc_self)) hdu hd
      ht hp hθ (hs t (Ioo_subset_Icc_self ht))
      (fun r hr => hpos r (Ioo_subset_Icc_self hr)) (hheat t ht) (hvol t ht)
    change HasDerivAt F D t at hD
    rw [← hD.deriv] at hle
    exact ⟨hD.deriv.symm ▸ hD, hle⟩
  exact energy_time_cutoff_integral_le hab hF hχ hχ'
    (fun t ht => (hdF t ht).1) hdχ
    ((hG.const_mul 2).integrableOn_Icc) ((hR.const_mul 2).integrableOn_Icc)
    (fun t ht => (hdF t ht).2) hbottom

end RicciFlow.Analysis.Parabolic
