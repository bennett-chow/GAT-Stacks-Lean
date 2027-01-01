/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactSubsolution
import RicciFlow.Analysis.Parabolic.Subsolution.PositivePower
import RicciFlow.Analysis.Integration.Measure.CompactFiniteVolumeVariation

/-! # Exponent-independent local energy for positive damped powers -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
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

/-- Positive real powers of a damped subsolution have an actual local energy
derivative with full dissipation and a cutoff cost independent of the exponent.
Only the original support-local volume-rate and subsolution bounds are used. -/
theorem compact_damped_power_energy_hasDerivAt_le
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hwcompact : HasCompactSupport w)
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (J ×ˢ univ))
    (hd : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    {t p θ : ℝ} (ht : t ∈ J) (hp : 1 ≤ p) (hθ : 0 ≤ θ)
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ r ∈ J, ∀ x, 0 < u r x)
    (hheat : ∀ x ∈ tsupport w,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ x ∈ tsupport w, (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    ∃ D : ℝ, HasDerivAt
      (fun r => ∫ x, w x ^ 2 * (u r x ^ p) ^ 2
        ∂riemannianVolumeMeasure I M (g r)) D t ∧
      D + 2 * (∫ x, (g t).inner x
        (gradientFun (g t) (fun y => u t y ^ p * w y) x)
        (gradientFun (g t) (fun y => u t y ^ p * w y) x)
        ∂riemannianVolumeMeasure I M (g t)) ≤
      2 * (∫ x, (u t x ^ p) ^ 2 * (g t).inner x (gradientFun (g t) w x)
        (gradientFun (g t) w x) ∂riemannianVolumeMeasure I M (g t)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hpc : ContinuousOn (fun z : ℝ × M => u z.1 z.2 ^ p) (J ×ˢ univ) :=
    hu.rpow_const (fun _ _ => Or.inr hp0)
  have hdc : ContinuousOn (fun z : ℝ × M =>
      p * u z.1 z.2 ^ (p - 1) * du z.1 z.2) (J ×ˢ univ) :=
    (hu.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr hp)) |>.const_mul p).mul hdu
  have hps : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => u t x ^ p) := by
    intro x
    exact ((Real.contDiffAt_rpow_const_of_ne (p := p) (hpos t ht x).ne').comp_contMDiffAt
      (x := x) (hs x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hpd (r : ℝ) (hr : r ∈ J) (x : M) :
      HasDerivAt (fun s => u s x ^ p) (p * u r x ^ (p - 1) * du r x) r := by
    convert (hd r hr x).rpow_const (p := p) (Or.inl (hpos r hr x).ne') using 1
    ring
  have hpheat (x : M) (hx : x ∈ tsupport w) :
      p * u t x ^ (p - 1) * du t x ≤
      laplacian (LeviCivita (g t)) (g t) (fun y => u t y ^ p) x + (-p * θ) * u t x ^ p := by
    have hh := rpow_laplacian_subsolution_bound (g t) hs (hpos t ht) hp
      (Q := -θ) (by simpa only [neg_mul, sub_eq_add_neg] using hheat x hx)
    convert hh using 1
    ring
  obtain ⟨D, hD, hle⟩ := compact_subsolution_energy_hasDerivAt_le
    g hJ hg w hw hw0 hwcompact
    (fun r x => u r x ^ p) (fun r x => p * u r x ^ (p - 1) * du r x)
    hpc hdc hpd ht hps
    (fun x _ => Real.rpow_nonneg (hpos t ht x).le p) hpheat hvol
  refine ⟨D, hD, hle.trans ?_⟩
  have hcoef : 2 * (-p * θ) + θ ≤ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hθ, hθ]
  have hmass : 0 ≤ ∫ x, w x ^ 2 * (u t x ^ p) ^ 2
      ∂riemannianVolumeMeasure I M (g t) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hcoef hmass)

end RicciFlow.Analysis.Parabolic
