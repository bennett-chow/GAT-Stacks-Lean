/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelTimeEquicontinuityCore

/-! # Time equicontinuity of an offset-pole kernel along chart points (full-dimensional charts)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125. `SliceConvergence.offsetKernel_time_equicontinuous`: for limit rows with tolerances
tending to zero, a slice convergence at time `t < 0` with charts of full dimension
`d = dim E`, a pole moved back by `a ≥ 0` with `t < -a`, and a compact `K ⊆ N`, there is
`η₁ > 0` such that along every sequence of indices `νₙ → ∞`, at points `xₙ ∈ K` and times
`σₙ → σ` in `[-η₁, η₁]`,
`K(p, T - a; chart(xₙ), T + t + σₙ) - K(p, T - a; chart(xₙ), T + t + σ) → 0`.

Proof: `η₁ = W/2`, `W` the window of `SliceConvergence.offsetKernel_chart_uniformlySmooth` for
the curvature-radius floor on a compact neighbourhood `K'` of `K`. Along a subsequence
`xₙ → x ∈ K` (`N` is metrizable); a chart ball around `x` with closure mapped into
`interior K'` carries a uniform time-Lipschitz bound
(`EventuallyUniformlySmoothOn.exists_time_lipschitz_two`), so the differences are at most
`C |σₙ - σ| → 0` eventually.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]

/-- **A closed chart ball inside an open set.** Around a point `x` of an open set `O`, the
preferred chart has a closed ball, centred at the image of `x`, inside its target, whose
preimage lies in `O`. -/
theorem exists_chart_closedBall_subset {x : N} {O : Set N} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) ε ⊆
        (chartAt (EuclideanSpace ℝ (Fin d)) x).target ∧
      (chartAt (EuclideanSpace ℝ (Fin d)) x).symm ''
        Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) ε ⊆ O := by
  set c := chartAt (EuclideanSpace ℝ (Fin d)) x with hcdef
  have hP : IsOpen (c.target ∩ c.symm ⁻¹' O) := c.isOpen_inter_preimage_symm hO
  have hmem : c x ∈ c.target ∩ c.symm ⁻¹' O :=
    ⟨c.map_source (mem_chart_source _ x), by
      change c.symm (c x) ∈ O
      rw [c.left_inv (mem_chart_source _ x)]
      exact hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP (c x) hmem
  have hsub : Metric.closedBall (c x) (ε / 2) ⊆ c.target ∩ c.symm ⁻¹' O :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, fun z hz => (hsub hz).1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hsub hz).2

variable [IsManifold (𝓡 d) ∞ N] {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ}
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- **Time equicontinuity of the offset-pole kernel along chart points** (full-dimensional
charts). See the module docstring. -/
theorem SliceConvergence.offsetKernel_time_equicontinuous [T2Space N] [SigmaCompactSpace N]
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hφ : StrictMono φ) (ht : t < 0)
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g) {θ : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hta : t < -a) (hθ : ∀ i, θ i = (X i).T - a) {K : Set N}
    (hK : IsCompact K) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop → ∀ xs : ℕ → N, (∀ n, xs n ∈ K) →
      ∀ (σs : ℕ → ℝ) (σ : ℝ), (∀ n, σs n ∈ Icc (-η₁) η₁) → σ ∈ Icc (-η₁) η₁ →
      Tendsto σs atTop (𝓝 σ) →
      Tendsto (fun n =>
        (X (φ (ν n))).K (X (φ (ν n))).p (θ (φ (ν n))) (L.chart (ν n) (xs n))
            ((X (φ (ν n))).T + t + σs n) -
          (X (φ (ν n))).K (X (φ (ν n))).p (θ (φ (ν n))) (L.chart (ν n) (xs n))
            ((X (φ (ν n))).T + t + σ)) atTop (𝓝 0) := by
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  have := Manifold.metrizableSpace (𝓡 d) N
  obtain ⟨K', hK'c, hKK'⟩ := exists_compact_superset hK
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower K' hK'c
  have hW := offsetKernelWindow_pos hr₀ hta
  refine ⟨offsetKernelWindow r₀ t a / 2, half_pos hW, ?_⟩
  intro ν hν xs hxs σs σ hσs hσ hσlim
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨x, hxK, ms, hms, hxlim⟩ := hK.tendsto_subseq (x := fun n => xs (ns n))
    (fun n => hxs (ns n))
  set c := chartAt (EuclideanSpace ℝ (Fin d)) x with hcdef
  obtain ⟨ε, hε, hεt, hεK⟩ := exists_chart_closedBall_subset (d := d) isOpen_interior (hKK' hxK)
  have hUc : closure (Metric.ball (c x) ε) = Metric.closedBall (c x) ε :=
    closure_ball _ hε.ne'
  have hsmooth := L.offsetKernel_chart_uniformlySmooth hlim hφ ht hd ha hta hθ hr₀ hrad
    (chart_mem_atlas _ x) Metric.isOpen_ball
    (by rw [hUc]; exact isCompact_closedBall _ _) (by rw [hUc]; exact hεt)
    (by rw [hUc]; exact hεK.trans interior_subset)
  obtain ⟨C, hC⟩ := EventuallyUniformlySmoothOn.exists_time_lipschitz_two
    (isOpen_Ioo.prod Metric.isOpen_ball) hsmooth
    (b := offsetKernelWindow r₀ t a / 2) (Q := Metric.closedBall (c x) (ε / 2))
    (isCompact_closedBall _ _)
    (prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Metric.closedBall_subset_ball (half_lt_self hε)))
  refine ⟨ms, ?_⟩
  have hnm : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have hidx : Tendsto (fun k => ν (ns (ms k))) atTop atTop := hν.comp hnm
  have hsrc : ∀ᶠ k in atTop, xs (ns (ms k)) ∈ c.source :=
    hxlim (c.open_source.mem_nhds (mem_chart_source _ x))
  have hball : ∀ᶠ k in atTop, c (xs (ns (ms k))) ∈ Metric.closedBall (c x) (ε / 2) :=
    ((c.continuousAt (mem_chart_source _ x)).tendsto.comp hxlim)
      (Metric.closedBall_mem_nhds _ (half_pos hε))
  have hbound : ∀ᶠ k in atTop,
      ‖(X (φ (ν (ns (ms k))))).K (X (φ (ν (ns (ms k))))).p (θ (φ (ν (ns (ms k)))))
            (L.chart (ν (ns (ms k))) (xs (ns (ms k))))
            ((X (φ (ν (ns (ms k))))).T + t + σs (ns (ms k))) -
          (X (φ (ν (ns (ms k))))).K (X (φ (ν (ns (ms k))))).p (θ (φ (ν (ns (ms k)))))
            (L.chart (ν (ns (ms k))) (xs (ns (ms k))))
            ((X (φ (ν (ns (ms k))))).T + t + σ)‖ ≤ C * |σs (ns (ms k)) - σ| := by
    filter_upwards [hidx.eventually hC, hsrc, hball] with k h1 h2 h3
    have h4 := h1 (σs (ns (ms k))) (hσs _) σ hσ _ h3
    rw [c.left_inv h2] at h4
    rwa [Real.norm_eq_abs]
  have hzero : Tendsto (fun k => C * |σs (ns (ms k)) - σ|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => σs (ns (ms k)) - σ) atTop (𝓝 0) := by
      have := (hσlim.comp hnm).sub_const σ
      simpa using this
    simpa using h1.abs.const_mul C
  exact squeeze_zero_norm' hbound hzero

end RicciFlow.Bamler.Structure
