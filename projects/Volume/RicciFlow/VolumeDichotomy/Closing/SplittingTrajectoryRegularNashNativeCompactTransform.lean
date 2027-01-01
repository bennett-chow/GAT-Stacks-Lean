/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeMassLimit
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeJacobian
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashCompactTransform

/-! # Physical compact scalar transforms on the actual retained subsequence -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

private theorem eventual_abs_bound_of_uniformlyOn
    {X : Type*} {f : ℕ → X → ℝ} {g : X → ℝ} {K : Set X} {C : ℝ}
    (h : TendstoUniformlyOn f g atTop K) (hg : ∀ x ∈ K, |g x| ≤ C) :
    ∀ᶠ n in atTop, ∀ x ∈ K, |f n x| ≤ C + 1 := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) 1 zero_lt_one] with n hn
  intro x hx
  have hd : |f n x - g x| < 1 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hn x hx
  have hh := abs_sub_abs_le_abs_sub (f n x) (g x)
  linarith [hg x hx]

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Continuous transforms of the same-pole rescaled kernel converge with
the physical Jacobian on each compact coordinate ball.
Eventual local measurability and domination are derived from
the actual chart PDE construction; no global off-chart mass is assumed. -/
theorem RegularNativeKernelBlowupLimit.compact_weighted_transform_tendsto
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f)
    {σ : ℝ} (hσ : 0 < σ) (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.closedBall (0 : φ.Coord) R,
      f (regularNativeKernelBlowup φ p t (r (B.subsequence n)) σ x) *
        chartDensityOnE (φ.metric ((t : ℝ) - (r (B.subsequence n) : ℝ)^2 * σ)) p
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
            (regularNativeCoordinateCenter φ p + (r (B.subsequence n) : ℝ) • x)))
      atTop (𝓝 (∫ x in Metric.closedBall (0 : φ.Coord) R,
        f (B.kernelLimit σ x) *
          Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det)) := by
  let K : Set φ.Coord := Metric.closedBall 0 R
  let Q : Set (ℝ × φ.Coord) := ({σ} : Set ℝ) ×ˢ K
  let J₀ := Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det
  let j : ℕ → (ℝ × φ.Coord) → ℝ := fun n q =>
    chartDensityOnE (φ.metric ((t : ℝ) - (r n : ℝ)^2 * q.1)) p
      ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
        (regularNativeCoordinateCenter φ p + (r n : ℝ) • q.2))
  have hQ : IsCompact Q := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hQS : Q ⊆ (Ioi 0 : Set ℝ) ×ˢ (univ : Set φ.Coord) := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    exact ⟨(mem_singleton_iff.mp hs) ▸ hσ,mem_univ _⟩
  have hU := tendstoUniformlyOn_of_cPConvergence (B.converges Q hQ hQS 0)
  have hJbase := regularNativeDensity_scaled_converge φ p t hc hd hct htd
    (fun n => (r n : ℝ)) hlim
  have hJ := tendstoUniformlyOn_of_cPConvergence
    ((hJbase.comp_tendsto_atTop B.strictMono.tendsto_atTop) Q hQ (subset_univ Q) 0)
  obtain ⟨M,hM⟩ := B.slab_bound (a := σ / 2) (b := σ + 1) (by linarith) (by linarith)
  have huBound := eventual_abs_bound_of_uniformlyOn hU (C := M) (by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have hsσ : s = σ := mem_singleton_iff.mp hs
    subst s
    exact hM σ ⟨by linarith,by linarith⟩ x)
  have hjBound := eventual_abs_bound_of_uniformlyOn hJ (C := |J₀|) (fun _ _ => le_rfl)
  have htimes : φ.times ∈ 𝓝 (t : ℝ) := by
    apply mem_of_superset (Ioo_mem_nhds hct htd)
    intro v hv
    exact φ.ordConnected_times.out hc hd ⟨hv.1.le,hv.2.le⟩
  have ht : (t : ℝ) ∈ φ.openTimes := ⟨t.2,mem_nhdsWithin_of_mem_nhds htimes⟩
  have htI : I ∈ 𝓝 (t : ℝ) := mem_of_superset htimes φ.times_subset
  let W : Set (ℝ × φ.Coord) := Icc (σ / 2) (σ + 1) ×ˢ Metric.closedBall 0 (R + 1)
  have hW : IsCompact W := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hmeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (regularNativeKernelBlowup φ p t (r n) σ) (volume.restrict K) ∧
      AEStronglyMeasurable (fun x => j n (σ,x)) (volume.restrict K) := by
    filter_upwards [eventually_regularNativeKernelBlowup_smooth_on_cylinder
      hI hIl φ p t ht htI r hr hlim (a := σ / 2) (b := σ + 1) (R := R + 1)
        (by linarith) (by linarith),
      eventually_regularNativeDensity_scaled_smooth_on_compact φ p t hc hd hct htd
        (fun n => (r n : ℝ)) hlim W hW] with n hkn hjn
    have hslice : Continuous (fun x : φ.Coord => (σ,x)) := by fun_prop
    have hmU : MapsTo (fun x : φ.Coord => (σ,x)) K
        (Icc (σ / 2) (σ + 1) ×ˢ Metric.ball 0 (R + 1)) := by
      intro x hx
      exact ⟨⟨by linarith,by linarith⟩,Metric.closedBall_subset_ball (by linarith) hx⟩
    have hmJ : MapsTo (fun x : φ.Coord => (σ,x)) K W :=
      fun x hx => ⟨(hmU hx).1,Metric.ball_subset_closedBall (hmU hx).2⟩
    have hkc : ContinuousOn (regularNativeKernelBlowup φ p t (r n) σ) K := by
      simpa only [Function.comp_def,Function.uncurry] using
        hkn.continuousOn.comp hslice.continuousOn hmU
    have hjc : ContinuousOn (fun x => j n (σ,x)) K :=
      hjn.continuousOn.comp hslice.continuousOn hmJ
    exact ⟨hkc.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet,
      hjc.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet⟩
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (isCompact_closedBall (0 : φ.Coord) R).measure_lt_top⟩
  apply compact_scalar_transform_integral_tendsto (volume.restrict K)
    (fun n x => regularNativeKernelBlowup φ p t (r (B.subsequence n)) σ x)
    (fun n x => j (B.subsequence n) (σ,x)) (B.kernelLimit σ) (fun _ => J₀) f hf
    (C := M + 1) (D := |J₀| + 1)
  · exact B.strictMono.tendsto_atTop.eventually hmeas
  · filter_upwards [huBound,hjBound] with n hun hjn
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    exact ⟨hun (σ,x) ⟨rfl,hx⟩,hjn (σ,x) ⟨rfl,hx⟩⟩
  · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    have hpoint : (σ,x) ∈ Q := ⟨mem_singleton σ,hx⟩
    exact hU.tendsto_at hpoint
  · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    have hpoint : (σ,x) ∈ Q := ⟨mem_singleton σ,hx⟩
    exact hJ.tendsto_at hpoint

end RicciFlow.VolumeDichotomy.Closing
