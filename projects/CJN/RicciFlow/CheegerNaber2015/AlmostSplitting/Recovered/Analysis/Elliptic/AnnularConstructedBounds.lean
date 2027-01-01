/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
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
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual compact smooth inner datum and the global variational construction
give the annular Poisson solution, with inner value one and outer value zero
a.e., a genuine closed-H1 datum difference, and actual pointwise interior bounds
by the exponential profile and one.
No continuous boundary trace is assumed. -/
theorem exists_annular_smooth_poisson_boundary_data_bounds
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδupper : δ ≤ (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
      Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2) /
        (Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)) -
          Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2))) :
    ∃ (d : M → ℝ) (u : annularTensorH1Space g o) (k : M → ℝ),
      ContMDiff I 𝓘(ℝ) ∞ d ∧ HasCompactSupport d ∧
      d =ᶠ[𝓝ˢ (riemannianClosedBallOf g o 1)] 1 ∧ tsupport d ⊆ riemannianBallOf g o 2 ∧
      Set.range d ⊆ Icc 0 1 ∧
      ContMDiffOn I 𝓘(ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} ∧
      (fun x => k x - d x) =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      k =ᵐ[(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o 1)] 1 ∧
      k =ᵐ[(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o 2)ᶜ] 0 ∧
      (∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
        laplacian (Geometry.Connection.LeviCivita g) g k x = δ) ∧
      ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
      Analysis.annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) 2
        (riemannianEDistOf g o x).toReal ≤ k x ∧ k x ≤ 1 := by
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
    (fun x => (hdr (mem_range_self x)).2) hδ u k hk hku he
  have hkge := annular_clipped_exponential_le_smooth_variational_datum
    g hg hn o hRic f hd1 hds δ hδupper u he k hk hku
  have hkbound : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
      Analysis.annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) 2
        (riemannianEDistOf g o x).toReal ≤ k x ∧ k x ≤ 1 := by
    intro x hx
    have hh := hkge x hx
    rw [(annular_clipped_exponential_properties g hg o).2.2.2.2.2
      x ⟨hx.1.le, hx.2.le⟩] at hh
    exact ⟨hh, hkle x hx⟩
  have hz := annular_tensor_h1_scalar_zero_regions g o u
  refine ⟨d, u, k, hd, hdc, hd1, hds, hdr, hk, hku, ?_, ?_, hklap, hkbound⟩
  · have hzi := hz.filter_mono (ae_mono (Measure.restrict_mono
      (subset_union_left : riemannianBallOf g o 1 ⊆
        riemannianBallOf g o 1 ∪ (riemannianBallOf g o 2)ᶜ) le_rfl))
    have hki := hku.filter_mono (ae_mono (Measure.restrict_le_self
      (s := riemannianBallOf g o 1)))
    filter_upwards [hzi, hki, ae_restrict_mem (hball 1).measurableSet] with x hx hxk hxB
    have hxK : x ∈ riemannianClosedBallOf g o 1 := by
      change riemannianEDistOf g o x ≤ ENNReal.ofReal 1
      exact (show riemannianEDistOf g o x < ENNReal.ofReal 1 from hxB).le
    have hdx : d x = 1 := (hd1.filter_mono (nhds_le_nhdsSet hxK)).eq_of_nhds
    change k x = 1
    change k x - d x = _ at hxk
    change tensorH1ScalarLpNoncompact g u x = 0 at hx
    linarith
  · have hzo := hz.filter_mono (ae_mono (Measure.restrict_mono
      (subset_union_right : (riemannianBallOf g o 2)ᶜ ⊆
        riemannianBallOf g o 1 ∪ (riemannianBallOf g o 2)ᶜ) le_rfl))
    have hko := hku.filter_mono (ae_mono (Measure.restrict_le_self
      (s := (riemannianBallOf g o 2)ᶜ)))
    filter_upwards [hzo, hko, ae_restrict_mem (hball 2).measurableSet.compl]
      with x hx hxk hxB
    have hdx : d x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxB (hds h))
    change k x = 0
    change k x - d x = _ at hxk
    change tensorH1ScalarLpNoncompact g u x = 0 at hx
    linarith
end DifferentialGeometry
