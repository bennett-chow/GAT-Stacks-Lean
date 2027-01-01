/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticSmoothRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticWeakSigned
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRowChart

/-! # Exclusion for the complete Ricci-flat ordinary heat presentation

Positive-time joint smoothness is deduced from the source's equations on
nonnegative compact test data. Li--Yau and the two-slice four-point test
then exclude a weak tangent with full round shrinking cylinder slices.
-/

open Set Filter MeasureTheory Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open scoped ENNReal NNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
local notation "V" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} [NeZero n] {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (V n) H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [VectorBundle ℝ (V n) (TangentSpace I : M → Type _)]
  (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
  (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g)
    (fun φ => ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (fun _ φ => laplacian (LeviCivita g) g φ))

include hg hric he in
/-- Smoothness of the actual probability-kernel evolution on the open past-time slab. -/
theorem kernelEvolutionIn_jointSmooth_of_ricciFlat
    (s : Iio (0 : ℝ)) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => kernelEvolutionIn e s φ q.1 q.2) (Ioo (s : ℝ) 0 ×ˢ univ) := by
  rintro p ⟨hr, -⟩
  let b := p.1 / 2
  have hb : b < 0 := div_neg_of_neg_of_pos hr.2 two_pos
  have hrb : p.1 < b := by dsimp [b]; linarith [hr.2]
  let P := kernelEvolutionIn e s φ
  let C := extChartAt I p.2
  have hrow (τ : ℝ) (hτ : τ ∈ Ioc (s : ℝ) b) :=
    kernelEvolutionIn_interior_heat_equation g e he s hφ hK hn ⟨hτ.1, hτ.2.trans_lt hb⟩
  have hL := locallyLipschitzOn_row_in_chart g hg hric e he hφ hK hn s p.2
  have HC := contDiffOn_chart_of_separate_heat g hric p.2 P (fun τ hτ => (hrow τ hτ).1)
    (fun τ hτ => (hrow τ hτ).2) (hL.mono (prod_mono (Ioo_subset_Ioo le_rfl hb.le) Subset.rfl))
  have hCp : C p.2 ∈ interior C.target := by
    rw [(isOpen_extChartAt_target (I := I) p.2).interior_eq]
    exact mem_extChartAt_target p.2
  have hc := HC.contDiffAt ((isOpen_Ioo.prod isOpen_interior).mem_nhds
    (show (p.1, C p.2) ∈ Ioo (s : ℝ) b ×ˢ interior C.target from ⟨⟨hr.1, hrb⟩, hCp⟩))
  rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hc
  have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V n)) ∞
      (fun z : ℝ × M => (z.1, C z.2)) p :=
    contMDiffAt_fst.prodMk (contMDiffAt_extChartAt.comp p contMDiffAt_snd)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hc.comp p hm).congr_of_eventuallyEq
  have hs : ∀ᶠ z : ℝ × M in 𝓝 p, z.2 ∈ C.source :=
    continuous_snd.continuousAt.eventually (extChartAt_source_mem_nhds (I := I) p.2)
  filter_upwards [hs] with z hz
  exact congrArg (P z.1) (C.left_inv hz).symm

include hg hric he in
/-- A complete four-dimensional Ricci-flat ordinary heat presentation satisfies the
two-depth domination of its actual conjugate heat laws. -/
theorem physicalHeatDepthDomination_of_ricciFlat
    [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : n = 4) (t : Iio (0 : ℝ)) (p : M) : HasPhysicalHeatDepthDomination e t p := by
  apply physicalHeatDepthDomination_of_interior_smooth_ricciFlat_rows g e he hg (by simpa using hn)
    hric (fun s _ hφ hK hpos => kernelEvolutionIn_jointSmooth_of_ricciFlat g hg hric e he
      s hφ hK hpos)

end
end BryantBlueprint.SphericalEnd
