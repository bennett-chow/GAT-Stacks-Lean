/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartUniformChartChildren
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassNoncollapse

/-! # Uniform charts at the pole from one Riemannian slice

`SliceChartUniformChartStatement` over its Riemannian child
`SliceChartUniformChartRiemannianStatement`, applied to the time-`t` metric at the
scale `r = s / 20`. For `x ∈ B_t(q, s / 5)`:

* `|Rm| ≤ (s / 2)⁻² ≤ r⁻²` on `B_t(x, r) ⊆ B_t(q, s / 2)`, from the curvature radius
  at `(q, t)` at the time `t` itself;
* `vol_t B_t(x, r) ≥ c s⁴ = (20⁴ c) r⁴`, from the entropy noncollapsing
  `sliceChartGramPointNoncollapse` at `ρ = 1 / 20`;
* `B_t(x, r) ⊆ B_t(q, s / 4)`, so the gradient bound and the Hessian bound
  `(K / s)² ≤ (K / r)²` hold on the child's ball.

The chart radius is `ρ₁ r = (ρ₁ / 20) s`, with `ρ₁` the child's radius for
`(20⁴ c, K, θ)`, and `η₀` is the noncollapsing threshold.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The uniform chart statement from its one-slice Riemannian child. -/
theorem sliceChartUniformChart_of_children
    (hR : SliceChartUniformChartRiemannianStatement.{u, uE}) :
    SliceChartUniformChartStatement.{u, uE} := by
  intro A K θ hθ
  obtain ⟨c, η₂, hc, hη₂, hNC⟩ :=
    sliceChartGramPointNoncollapse.{u, uE} A (1 / 20) ⟨by norm_num, by norm_num⟩
  obtain ⟨ρ₁, hρ₁, hG⟩ := hR (c * 20 ^ 4) K θ (by positivity) hθ
  refine ⟨η₂, ρ₁ / 20, hη₂, ⟨by linarith only [hρ₁.1], by linarith only [hρ₁.2]⟩, ?_⟩
  intro E _ _ _ hE X e hX hreg q t η s ht hη hs hks hcurv hent g g4 x hx
  let S := X.data.S
  let a := X.kernelStart
  have hs0 : 0 < s := hs.1
  let r : ℝ := s / 20
  have hr : 0 < r := by positivity
  -- `t` lies in the time domain.
  have hJ : Icc a X.time ⊆ X.domain.regular := by rw [hX]; exact hreg
  have hcarrier : Icc a X.time ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have htb : t ≤ X.time := by rw [hX]; linarith only [ht.2]
  have hks' : a ≤ t - η⁻¹ * s ^ 2 := hks
  have hηs : 0 ≤ η⁻¹ * s ^ 2 := mul_nonneg (inv_nonneg.mpr hη.1.le) (sq_nonneg s)
  have hat : a ≤ t := by linarith only [hks', hηs]
  -- Triangle inequality into the pole ball.
  have hball : ∀ y : X.data.M, riemannianEDistOf g x y < ENNReal.ofReal r →
      riemannianEDistOf g q y < ENNReal.ofReal (s / 4) := by
    intro y hy
    calc riemannianEDistOf g q y ≤ riemannianEDistOf g q x + riemannianEDistOf g x y :=
          riemannianEDistOf_triangle g q x y
      _ < ENNReal.ofReal (s / 5) + ENNReal.ofReal r := ENNReal.add_lt_add hx hy
      _ = ENNReal.ofReal (s / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) hr.le]
          congr 1
          ring
  -- Curvature on `B_t(x, r)`.
  have hhalf : ENNReal.ofReal (s / 2) < curvatureRadius S q t :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by linarith only [hs0])) hcurv
  have hb := isCurvatureRadius_of_lt S (by positivity : 0 < s / 2) hhalf
  have hRm : ∀ y : X.data.M, riemannianEDistOf g x y < ENNReal.ofReal r →
      curvDerivNorm 0 g y ≤ r⁻¹ ^ 2 := by
    intro y hy
    have hyq : riemannianEDistOf (S.base.metric t) q y < ENNReal.ofReal (s / 2) :=
      lt_of_lt_of_le (hball y hy) (ENNReal.ofReal_le_ofReal (by linarith only [hs0]))
    have htime : |t - t| ≤ (s / 2) ^ 2 := by
      simpa only [sub_self, abs_zero] using sq_nonneg (s / 2)
    have hc : curvDerivNorm 0 g y ≤ (s / 2)⁻¹ ^ 2 := by
      change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) ≤ _
      exact hb.2 t (hcarrier ⟨hat, htb⟩) htime y hyq
    refine hc.trans ?_
    have h1 : (s / 2)⁻¹ ≤ r⁻¹ :=
      inv_anti₀ hr (by simp only [r]; linarith only [hs0])
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) h1 2
  -- Volume of `B_t(x, r)`.
  let : MeasurableSpace X.data.M := borel X.data.M
  have : BorelSpace X.data.M := ⟨rfl⟩
  have hvol : ENNReal.ofReal (c * 20 ^ 4 * r ^ 4) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M g
        {y | riemannianEDistOf g x y < ENNReal.ofReal r} := by
    have hv := hNC E hE X hX hreg q t η s ht ⟨hη.1, hη.2⟩ hs hks hcurv hent x hx
    have hcs : c * 20 ^ 4 * r ^ 4 = c * s ^ 4 := by simp only [r]; ring
    have hrs : (1 / 20 : ℝ) * s = r := by simp only [r]; ring
    rw [hcs]
    rw [hrs] at hv
    exact hv
  obtain ⟨ψ, h0, hsrc, hiso, hosc⟩ := hG E hE X.data.M g e x r hr hRm hvol
  have hρr : ρ₁ / 20 * s = ρ₁ * r := by simp only [r]; ring
  refine ⟨ψ, h0, ?_, ?_, ?_⟩
  · rw [hρr]; exact hsrc
  · rw [hρr]; exact hiso
  · intro f hf hfK v hv
    rw [hρr] at hv
    refine hosc f hf ?_ v hv
    intro z hz
    obtain ⟨h1, h2⟩ := hfK z (hball z hz)
    refine ⟨h1, h2.trans ?_⟩
    have hKr : (K / r) ^ 2 = 400 * (K / s) ^ 2 := by
      simp only [r]; field_simp; ring
    rw [hKr]
    nlinarith only [sq_nonneg (K / s)]

end RicciFlow.Bamler.Structure
