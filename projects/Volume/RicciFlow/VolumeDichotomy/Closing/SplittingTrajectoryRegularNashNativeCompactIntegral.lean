/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeMassLimit
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeJacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Physical compact mass convergence on the actual retained subsequence -/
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

/-- The same-pole rescaled kernel times its physical Jacobian converges in
compact mass. Eventual local measurability and domination are derived from
the actual chart PDE construction; no global off-chart mass is assumed. -/
theorem RegularNativeKernelBlowupLimit.compact_weighted_mass_tendsto
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {σ : ℝ} (hσ : 0 < σ) (R : ℝ) :
    Tendsto (fun n => ∫⁻ x in Metric.closedBall (0 : φ.Coord) R,
      ENNReal.ofReal (regularNativeKernelBlowup φ p t (r (B.subsequence n)) σ x *
        chartDensityOnE (φ.metric ((t : ℝ) - (r (B.subsequence n) : ℝ) ^ 2 * σ)) p
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
            (regularNativeCoordinateCenter φ p + (r (B.subsequence n) : ℝ) • x))))
      atTop (𝓝 (∫⁻ x in Metric.closedBall (0 : φ.Coord) R,
        ENNReal.ofReal (B.kernelLimit σ x *
          Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det))) := by
  let K : Set φ.Coord := Metric.closedBall 0 R
  let Q : Set (ℝ × φ.Coord) := ({σ} : Set ℝ) ×ˢ K
  let J₀ := Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det
  let j : ℕ → (ℝ × φ.Coord) → ℝ := fun n q =>
    chartDensityOnE (φ.metric ((t : ℝ) - (r n : ℝ) ^ 2 * q.1)) p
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
  have hmeas : ∀ᶠ n in atTop, AEMeasurable
      (fun x => ENNReal.ofReal (regularNativeKernelBlowup φ p t (r n) σ x * j n (σ,x)))
      (volume.restrict K) := by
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
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hkc.mul hjc)).aemeasurable
      Metric.isClosed_closedBall.measurableSet
  let D : ℝ := (M + 1) * (|J₀| + 1)
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict K,
      ENNReal.ofReal (regularNativeKernelBlowup φ p t (r (B.subsequence n)) σ x *
        j (B.subsequence n) (σ,x)) ≤ ENNReal.ofReal D := by
    filter_upwards [huBound,hjBound] with n hun hjn
    apply (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (hun (σ,x) ⟨mem_singleton _,hx⟩) (hjn (σ,x) ⟨mem_singleton _,hx⟩)
      (abs_nonneg _) (by positivity)
  have hfinite : ∫⁻ _ : φ.Coord, ENNReal.ofReal D ∂volume.restrict K ≠ ⊤ := by
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
  apply tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal D)
    (B.strictMono.tendsto_atTop.eventually hmeas) hdom hfinite
  exact ae_of_all _ (fun x => B.weighted_density_tendsto hc hd hct htd hlim hσ x)

end RicciFlow.VolumeDichotomy.Closing
