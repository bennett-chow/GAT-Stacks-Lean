/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren

/-! # The pole density floor at the anchor slice, read off the static slice limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7208–7209 (`ψ_{i,t*}^* f_{i,t*} → f_{∞,t*}` in `C^∞_loc`) and lines 7240–7242 (Claim
`Cl_x_pp_no_expansion`: the points `(x'ᵢ, t*)` converge to `x''∞ ∈ ℛ_{t*}`).

`weakBckwdsDevAnchorPaper_sliceDensity` (proved): if the points `x'ᵢ` are chart images
`L.chart (ξ j) (z j)` of a cone limit `L` with `z j → x₀`, then the pole kernel
`K(pᵢ, Tᵢ; x'ᵢ, tᵢ)` at the slice time `tᵢ` is eventually `≥ δ > 0`. This is the smooth
convergence of the pole potentials on the slice (`SplitStaticLimitGen.potential_converges`),
uniform on a compact chart ball about `x₀`, with `Tᵢ - tᵢ ≤ 2` and the positivity of the
kernel once the window exceeds `2`. It is the density floor of the paper's anchor at `t*`,
and needs no `𝔽`-limit, no density floor at later times and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The pole density floor at the anchor slice** (Bamler III, lines 7208–7209 and 7240–7242).
If `x'ᵢ = L.chart (ξ j) (z j)` eventually, with `z j → x₀`, then for some `δ > 0` eventually
`δ ≤ K(pᵢ, Tᵢ; x'ᵢ, tᵢ)`, `i = L.subsequence (ξ j)`. -/
theorem weakBckwdsDevAnchorPaper_sliceDensity {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitConeLimitGen n (n - 2) 1 X y t)
    {x' : ∀ i, (X i).data.M} {ξ : ℕ → ℕ} (hξ : StrictMono ξ) {x₀ : L.Limit}
    {z : ℕ → L.Limit} (hz : Tendsto z atTop (𝓝 x₀))
    (hch : ∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      δ ≤ (X (L.subsequence (ξ j))).kernel (X (L.subsequence (ξ j))).data.basepoint
        (X (L.subsequence (ξ j))).time (x' (L.subsequence (ξ j))) (t (L.subsequence (ξ j))) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with hcdef
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ _
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ _
  have htgt : c x₀ ∈ c.target := c.map_source hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c x₀) htgt
  have hr2 : 0 < r / 2 := by linarith
  have hK : IsCompact (Metric.closedBall (c x₀) (r / 2)) := isCompact_closedBall _ _
  have hKt : Metric.closedBall (c x₀) (r / 2) ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hunif := tendstoUniformlyOn_of_cPConvergence
    (((L.potential_converges c hc).cPConvergenceOn hK hKt 0).comp_subseq hξ)
  have hcont : ContinuousWithinAt (fun w => L.potential (c.symm w))
      (Metric.closedBall (c x₀) (r / 2)) (c x₀) :=
    (L.potential_smooth.continuous.continuousAt.comp
      (c.continuousAt_symm htgt)).continuousWithinAt
  have hcz0 : Tendsto (fun j => c (z j)) atTop (𝓝 (c x₀)) :=
    (c.continuousAt hx₀).tendsto.comp hz
  have hcz : Tendsto (fun j => c (z j)) atTop (𝓝[Metric.closedBall (c x₀) (r / 2)] (c x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcz0, hcz0 (Metric.closedBall_mem_nhds (c x₀) hr2)⟩
  have hlim := hunif.tendsto_comp hcont hcz
  set P : ℝ := L.potential (c.symm (c x₀)) with hP
  have hpot := hlim.eventually (Iio_mem_nhds (lt_add_one P))
  have hsrc : ∀ᶠ j in atTop, z j ∈ c.source := hz.eventually (c.open_source.mem_nhds hx₀)
  have hD2 : ∀ᶠ j in atTop, 2 < D (L.subsequence (ξ j)) :=
    (L.strictMono.comp hξ).tendsto_atTop.eventually (h.window_tendsto.eventually_gt_atTop 2)
  refine ⟨Real.exp (-(P + 1) - (Module.finrank ℝ E : ℝ) / 2 * Real.log (8 * Real.pi)),
    Real.exp_pos _, ?_⟩
  filter_upwards [hpot, hsrc, hch, hD2] with j h1 h2 h3 h4
  have h1' : kernelPotential (X (L.subsequence (ξ j))).data.S.base.metric
      (X (L.subsequence (ξ j))).kernel (t (L.subsequence (ξ j)))
      (X (L.subsequence (ξ j))).time (X (L.subsequence (ξ j))).data.basepoint
      (x' (L.subsequence (ξ j))) < P + 1 := by
    have e : L.chart (ξ j) (c.symm (c (z j))) = x' (L.subsequence (ξ j)) := by
      rw [c.left_inv h2, h3.2]
    have h1c : kernelPotential (X (L.subsequence (ξ j))).data.S.base.metric
        (X (L.subsequence (ξ j))).kernel (t (L.subsequence (ξ j)))
        (X (L.subsequence (ξ j))).time (X (L.subsequence (ξ j))).data.basepoint
        (L.chart (ξ j) (c.symm (c (z j)))) < P + 1 := h1
    rwa [e] at h1c
  have hti := ht (L.subsequence (ξ j))
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hpos : 0 < (X (L.subsequence (ξ j))).kernel (X (L.subsequence (ξ j))).data.basepoint
      (X (L.subsequence (ξ j))).time (x' (L.subsequence (ξ j))) (t (L.subsequence (ξ j))) :=
    (X (L.subsequence (ξ j))).isKernel.positive (t (L.subsequence (ξ j)))
      (X (L.subsequence (ξ j))).time (by linarith [hti.2]) (by linarith [hti.1]) le_rfl
      (X (L.subsequence (ξ j))).data.basepoint (x' (L.subsequence (ξ j)))
  rw [kernelPotential] at h1'
  have hlog : Real.log (4 * Real.pi *
      ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)))) ≤ Real.log (8 * Real.pi) := by
    apply Real.log_le_log (by have := Real.pi_pos; nlinarith [hti.1])
    nlinarith [Real.pi_pos, hti.2]
  have hmul : (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi *
      ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)))) ≤
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (8 * Real.pi) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (by linarith)

end RicciFlow.Bamler.Structure
