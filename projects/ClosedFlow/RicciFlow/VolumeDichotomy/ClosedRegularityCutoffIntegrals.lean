/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityScalarCharts
import RicciFlow.VolumeDichotomy.RegularityKernelCutoff

/-! # Compactly tested kernel mass and signed scalar on the same closed rows -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open RicciFlow.Geometry
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩


open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

/-- Uniform convergence of the omitted mass and the signed, cutoff scalar
integral. A single time-independent cutoff is transported through each chart. -/
theorem InnerKernelComparison.eventually_cutoff_mass_and_scalar
    {l T a b : ℝ} (hdim : Module.finrank ℝ E = 4) (hab : a ≤ b) (hwin : Icc a b ⊆ Ioo l T)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (cmp : InnerKernelComparison l T g h Φ) (hg : IsRicciFlowOn g (Icc l T))
    (hK : ∀ j, IsEvolvingHeatKernel (h j) a T (K j))
    (hR : ContinuousOn (fun z : ℝ × M => metricScalarAt (g z.1) z.2) (Icc a b ×ˢ univ))
    (p : M) (ν : ℝ → Measure M) (hν : ∀ t, IsProbabilityMeasure (ν t))
    (k : ℝ → M → ℝ) (hk : IsMinimalConjugateDensity g l T p ν k)
    (ζ : M → ℝ) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ζ) (hc : HasCompactSupport ζ)
    (hrange : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    (hraw : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ tsupport ζ,
      |K j (Φ j p) T (Φ j x) t - k t x| < ε) {ε : ℝ} (hε : 0 < ε) :
    let ζj := fun j => transportedScalar (Φ j) (fun _ => ζ) 0
    let μ := fun j => conjugateKernelMeasure (h j) (K j) T (Φ j p)
    ∀ᶠ j in atTop, Continuous (ζj j) ∧ (∀ y, ζj j y ∈ Icc (0:ℝ) 1) ∧ ∀ t ∈ Icc a b,
      |(∫ y, 1 - ζj j y ∂μ j t) - (∫ x, 1 - ζ x ∂ν t)| ≤ ε ∧
      |(∫ y, ζj j y * metricScalarAt (h j t) y ∂μ j t) -
        ∫ x, ζ x * metricScalarAt (g t) x ∂ν t| ≤ ε := by
  intro ζj μ
  let C := tsupport ζ
  have hzero : ∀ t ∈ (univ : Set ℝ), ∀ x ∉ C, ζ x = 0 :=
    fun _ _ _ hx => image_eq_zero_of_notMem_tsupport hx
  have hchart : ∀ᶠ j in atTop, ∃ U : TopologicalSpace.Opens M, C ⊆ U ∧ (U : Set M) ⊆ (Φ j).source ∧
      ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
        (cmp.extensionMetric j t).inner x v w = (h j t).inner (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x w) := by
    filter_upwards [cmp.agrees C hc] with j hj
    obtain ⟨U,ho,hCU,hUs,hm⟩ := hj
    exact ⟨⟨U,ho⟩,hCU,hUs,fun t ht => hm t (Ioo_subset_Icc_self (hwin ht))⟩
  have hζj : ∀ᶠ j in atTop, Continuous (ζj j) ∧ (∀ y, ζj j y ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ C, ζj j (Φ j x) = ζ x) ∧ ∀ y ∉ Φ j '' C, ζj j y = 0 := by
    filter_upwards [hchart] with j hj
    obtain ⟨U,hCU,hUs,_⟩ := hj
    have hCs := hCU.trans hUs
    have hout (y : N) (hy : y ∉ Φ j '' C) : ζj j y = 0 :=
      transportedScalar_eq_zero _ (fun _ => ζ) hzero (mem_univ 0) hy
    have hin (x : M) (hx : x ∈ C) : ζj j (Φ j x) = ζ x :=
      transportedScalar_apply _ (fun _ => ζ) (hCs hx) 0
    have hu := transportedScalar_contMDiffOn (Φ j) (fun _ => ζ) hc hCs
      (hs.comp contMDiff_snd).contMDiffOn hzero
    have hsc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ζj j) := contMDiffOn_univ.mp
      (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨mem_univ 0,mem_univ _⟩))
    refine ⟨hsc.continuous,?_,hin,hout⟩
    intro y
    by_cases hy : y ∈ Φ j '' C
    · obtain ⟨x,hx,rfl⟩ := hy
      rw [hin x hx]; exact hrange x
    · rw [hout y hy]; exact ⟨le_rfl,zero_le_one⟩
  have hmass := cmp.eventually_integral_sub_le hdim hab hwin g h Φ K hg hK p ν hν k hk hc hraw
    1 (fun _ x => 1-ζ x) (fun j _ y => 1-ζj j y) (fun _ _ => continuous_const.sub hs.continuous)
    (continuousOn_const.sub (hs.continuous.comp continuous_snd).continuousOn)
    (fun _ _ x hx => by rw [hzero 0 (mem_univ _) x hx,sub_zero])
    (hζj.mono fun j hj _ _ => ⟨continuous_const.sub hj.1,
      fun y hy => by rw [hj.2.2.2 y hy,sub_zero]⟩)
    (fun d hd => hζj.mono fun j hj _ _ x hx => by rw [hj.2.2.1 x hx,sub_self,abs_zero]; exact hd.le)
    hε
  have htime := hwin.trans Ioo_subset_Icc_self
  have hgs := (hg.locallySmooth a (htime ⟨le_rfl,hab⟩) b (htime ⟨hab,le_rfl⟩) hab).contMDiffOn
  have herr (d : ℝ) (hd : 0 < d) := eventually_scalar_sub_le_on_comparison_chart
    g cmp.extensionMetric h Φ cmp.reference hab hgs hc
    (fun r hr => (cmp.jets C hc 2 r hr).mono fun j hj t ht => hj t (htime ht)) hchart hd
  have hscalar := cmp.eventually_integral_sub_le hdim hab hwin g h Φ K hg hK p ν hν k hk hc hraw
    0 (fun t x => ζ x * metricScalarAt (g t) x) (fun j t y => ζj j y * metricScalarAt (h j t) y)
    (fun t _ => hs.continuous.mul (metricScalar_smooth (g t)).continuous)
    (((hs.continuous.comp continuous_snd).continuousOn.mul hR).mono
      (prod_mono Subset.rfl (subset_univ C)))
    (fun _ _ x hx => by rw [hzero 0 (mem_univ _) x hx,zero_mul])
    (hζj.mono fun j hj t _ => ⟨hj.1.mul (metricScalar_smooth _).continuous,
      fun y hy => by rw [hj.2.2.2 y hy,zero_mul]⟩) (fun d hd => by
      filter_upwards [hζj,herr d hd] with j hj hh
      intro t ht x hx
      rw [hj.2.2.1 x hx,← mul_sub,abs_mul,abs_of_nonneg (hrange x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hrange x).2).trans (hh t ht x hx)) hε
  filter_upwards [hζj,hmass,hscalar] with j hj hm hs'
  exact ⟨hj.1,hj.2.1,fun t ht => ⟨hm t ht,hs' t ht⟩⟩

end RicciFlow.VolumeDichotomy
