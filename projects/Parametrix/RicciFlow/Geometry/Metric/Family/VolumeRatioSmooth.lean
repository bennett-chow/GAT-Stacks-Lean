/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily
import RicciFlow.Geometry.Manifold.CompactChartDerivatives

/-! # The actual two-time volume ratio and all finite compact chart derivatives -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original ratio is the earlier slice volume divided by the later one. -/
def timeVolumeRatio (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ) (x : M) : ℝ :=
  riemannianVolumeDensity (g t) (g s) x

/-- Joint smoothness holds in both times and the actual spatial point. -/
theorem timeVolumeRatio_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × M => timeVolumeRatio g p.1.1 p.1.2 p.2)
      ((J ×ˢ J) ×ˢ univ) := by
  have hmap₁ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I)
      (𝓘(ℝ, ℝ).prod I) ∞ (fun p : (ℝ × ℝ) × M => (p.1.1, p.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hmap₂ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I)
      (𝓘(ℝ, ℝ).prod I) ∞ (fun p : (ℝ × ℝ) × M => (p.1.2, p.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  intro p hp
  have h₁ := (hg.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hp.1.1, hp.2⟩)).comp p
    hmap₁.contMDiffAt
  have h₂ := (hg.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hp.1.2, hp.2⟩)).comp p
    hmap₂.contMDiffAt
  exact (contMDiffAt_riemannianVolumeDensity_family
    (fun q : (ℝ × ℝ) × M => g q.1.2) (fun q => g q.1.1) Prod.snd p h₂ h₁).contMDiffWithinAt

/-- The true intrinsic ratio is strictly positive for every two metrics. -/
theorem timeVolumeRatio_pos (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ) (x : M) :
    0 < timeVolumeRatio g s t x := riemannianVolumeDensity_pos (g t) (g s) x

/-- Equal-time ratios are exactly one. -/
@[simp] theorem timeVolumeRatio_self (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M) :
    timeVolumeRatio g t t x = 1 := riemannianVolumeDensity_self (g t) x

/-- The actual earlier measure is the ratio times the actual later measure. -/
theorem timeVolumeRatio_measure (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ) :
    riemannianVolumeMeasure (I := I) (M := M) (g s) =
      (riemannianVolumeMeasure (I := I) (M := M) (g t)).withDensity
        (fun x => ENNReal.ofReal (timeVolumeRatio g s t x)) :=
  riemannianVolumeMeasure_eq_withDensity (g t) (g s)

/-- Every fixed coordinate frame computes the same canonical intrinsic ratio
from the square root of its Gram determinant quotient. -/
theorem timeVolumeRatio_chart (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ)
    (p : M) {x : M} (hx : x ∈ (chartAt H p).source) :
    timeVolumeRatio g s t x =
      Real.sqrt ((chartGramMatrix (g s) p x).det / (chartGramMatrix (g t) p x).det) := by
  rw [timeVolumeRatio, riemannianVolumeDensity_apply_of_mem_chart_source (g t) (g s) p hx]
  exact (Real.sqrt_div (chartGramMatrix_det_pos (g s) p hx).le _).symm

/-- Thus changing the coordinate frame changes neither the ratio nor its value. -/
theorem timeVolumeRatio_chart_independent (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ)
    (p q : M) {x : M} (hp : x ∈ (chartAt H p).source) (hq : x ∈ (chartAt H q).source) :
    Real.sqrt ((chartGramMatrix (g s) p x).det / (chartGramMatrix (g t) p x).det) =
      Real.sqrt ((chartGramMatrix (g s) q x).det / (chartGramMatrix (g t) q x).det) :=
  (timeVolumeRatio_chart g s t p hp).symm.trans (timeVolumeRatio_chart g s t q hq)

end RicciFlow.Geometry.Metric.Family
