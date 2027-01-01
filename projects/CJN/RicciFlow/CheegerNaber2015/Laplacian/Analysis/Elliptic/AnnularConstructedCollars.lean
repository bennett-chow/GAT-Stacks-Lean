/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularVariationalOuterGap
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularCutoffConstants
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularVariationalUpperBound
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularVariationalPointwiseLower
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Constructed annular Poisson data with actual inner and outer values. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual annular Poisson solution has inner and outer height collars with
parameters chosen solely from dimension. No boundary continuity is assumed. -/
theorem exists_annular_poisson_with_uniform_collars
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    let n := Module.finrank ℝ E
    let δ := annularCutoffForcing n
    let c := annularCutoffGap n
    let η := annularCutoffCollar n
    ∃ k : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 → k x ∈ Icc 0 1) ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
        laplacian (Geometry.Connection.LeviCivita g) g k x = δ) ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Ioc 1 (1 + η) → 1 - c / 8 ≤ k x) ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Ico (3 / 2) 2 → k x ≤ 1 - c / 4) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  let n := Module.finrank ℝ E
  let δ := annularCutoffForcing n
  let c := annularCutoffGap n
  let η := annularCutoffCollar n
  obtain ⟨hδ, hδup, hc, hc1, hcδ⟩ := annular_cutoff_forcing_gap_properties n
  obtain ⟨_, hη1, hηheight⟩ := annular_cutoff_collar_properties n
  have hball (r : ℝ) : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hsub : riemannianClosedBallOf g o 1 ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt (by norm_num : ENNReal.ofReal (1 : ℝ) < ENNReal.ofReal 2)
  obtain ⟨d, hd, hdc, hd1, hds, hdr⟩ := Analysis.exists_mfd_bump
    (I := I) (hg.closedEBall_isCompact o 1) (hball 2) hsub
  let f : compactlySupportedSmoothFunctions I M := ⟨⟨d, hd⟩, hdc⟩
  obtain ⟨u, k, hk, hku, hklap, he⟩ := exists_annular_smooth_poisson_datum_variational
    g hg hn o hRic f δ
  have hkle := annular_variational_datum_le_one g hg hn o hRic f hd1 hds
    (fun x => (hdr (mem_range_self x)).2) hδ.le u k hk hku he
  have hkge := annular_clipped_exponential_le_smooth_variational_datum
    g hg hn o hRic f hd1 hds δ hδup u he k hk hku
  have hprops := annular_clipped_exponential_properties g hg o
  refine ⟨k, hk, ?_, hklap, ?_, ?_⟩
  · intro x hx
    exact ⟨(hprops.2.2.1 x).1.trans (hkge x hx), hkle x hx⟩
  · intro x hx
    have hxA : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 :=
      ⟨hx.1, by linarith [hx.2]⟩
    have hh := hkge x hxA
    rw [hprops.2.2.2.2.2 x ⟨hxA.1.le, hxA.2.le⟩] at hh
    exact (hηheight _ ⟨hx.1.le, hx.2⟩).trans hh
  · intro x hx
    have hh := annular_variational_datum_le_quadratic_gap_at
      g hg hn o hRic f hd1 hds δ u k hk hku he x
      ⟨by linarith [hx.1], hx.2⟩ hc.le hc1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith [hx.1]) hcδ
    convert hh using 1
    ring
end DifferentialGeometry
