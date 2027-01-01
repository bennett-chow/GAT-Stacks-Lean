/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactSignedEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LocalEnergyContinuity
import RicciFlow.Analysis.Parabolic.Energy.TimeCutoff

/-! # Integrated signed local heat energy -/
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

/-- Signed damped heat energy obeys the actual time-cutoff inequality.
Only the weighted differential inequality on the spatial support is needed;
no sign assumption on the solution or finite ambient volume is imposed. -/
theorem signed_time_cutoff_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L θ : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hL : 0 < L) (hθ : 0 ≤ θ)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hwc : HasCompactSupport w)
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hs : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hlap : ContinuousOn (fun z : ℝ × M =>
      laplacian (LeviCivita (g z.1)) (g z.1) (fun x => u z.1 x) z.2)
      (Icc a b ×ˢ univ))
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      u t x * du t x ≤ u t x * laplacian (LeviCivita (g t)) (g t) (u t) x -
        θ * u t x ^ 2)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ tsupport w,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ)
    {χ χ' : ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (hχ' : ContinuousOn χ' (Icc a b))
    (hdχ : ∀ t ∈ Ioo a b, HasDerivAt χ (χ' t) t) (hbottom : χ a = 0) :
    χ b ^ 2 * (∫ x, w x ^ 2 * (u b x) ^ 2
      ∂riemannianVolumeMeasure I M (g b)) +
      (∫ t in a..b, χ t ^ 2 * (2 * ∫ x, (g t).inner x
        (gradientFun (g t) (fun y => u t y * w y) x)
        (gradientFun (g t) (fun y => u t y * w y) x)
        ∂riemannianVolumeMeasure I M (g t))) ≤
      (∫ t in a..b, χ t ^ 2 * (2 * ∫ x, (u t x) ^ 2 * (g t).inner x
        (gradientFun (g t) w x) (gradientFun (g t) w x)
        ∂riemannianVolumeMeasure I M (g t)) +
        2 * χ t * χ' t * (∫ x, w x ^ 2 * (u t x) ^ 2
          ∂riemannianVolumeMeasure I M (g t))) := by
  let F (t : ℝ) := ∫ x, w x ^ 2 * (u t x) ^ 2
    ∂riemannianVolumeMeasure I M (g t)
  let G (t : ℝ) := 2 * ∫ x, (g t).inner x
    (gradientFun (g t) (fun y => u t y * w y) x)
    (gradientFun (g t) (fun y => u t y * w y) x)
    ∂riemannianVolumeMeasure I M (g t)
  let R (t : ℝ) := 2 * ∫ x, (u t x) ^ 2 * (g t).inner x
    (gradientFun (g t) w x) (gradientFun (g t) w x)
    ∂riemannianVolumeMeasure I M (g t)
  obtain ⟨hF, hR, hG, _⟩ := local_energy_continuousOn_closed_interval
    q g hg hL hw hw0 hwc u hu hs hlap hlower hupper
  have hdF (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt F (deriv F t) t ∧ deriv F t + G t ≤ R t := by
    obtain ⟨D, hD, hle⟩ := compact_signed_energy_hasDerivAt_le
      g isOpen_Ioo ((hg.mono Ioo_subset_Icc_self).contMDiffOn)
      w hw hw0 hwc u du (hu.mono (prod_mono_left Ioo_subset_Icc_self)) hdu hd
      ht (Q := -θ) (θ := θ) (hs t (Ioo_subset_Icc_self ht))
      (fun x hx => by simpa only [neg_mul, sub_eq_add_neg] using hheat t ht x hx)
      (hvol t ht)
    change HasDerivAt F D t at hD
    rw [← hD.deriv] at hle
    refine ⟨hD.deriv.symm ▸ hD, ?_⟩
    have hm : 0 ≤ ∫ x, w x ^ 2 * u t x ^ 2 ∂riemannianVolumeMeasure I M (g t) :=
      integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [G, R]
    nlinarith only [hle, mul_nonneg hθ hm]
  exact energy_time_cutoff_integral_le hab hF hχ hχ'
    (fun t ht => (hdF t ht).1) hdχ
    ((hG.const_mul 2).integrableOn_Icc) ((hR.const_mul 2).integrableOn_Icc)
    (fun t ht => (hdF t ht).2) hbottom

end RicciFlow.Analysis.Parabolic
