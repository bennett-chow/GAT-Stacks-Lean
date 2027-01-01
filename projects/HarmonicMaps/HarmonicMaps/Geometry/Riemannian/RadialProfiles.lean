/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

import HarmonicMaps.Topology.Manifold.SmoothZeroExtension

/-!
# Compact smooth radial profiles on actual local metric balls

Source: Chapter3, `l:stationary:local_radial_tests` and its three equations
in the complete working V150 manuscript.

Profiles are composed with the actual half squared distance inside a local
smoothness ball and extended by zero outside it. The literal indicator avoids
the value at infinite distance being totalized to zero in other components.
-/
noncomputable section
open Bundle Manifold Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A smooth profile vanishing beyond one half gives a compact smooth radial
test with the literal gradient chain rule inside its original smoothness ball. -/
theorem contMDiff_radialProfile_zeroExtension
    (g : SmoothRiemannianMetric I M) (p : M) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hrc : IsCompact (riemannianClosedBallOf g p r))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφzero : ∀ s, 1 / 2 ≤ s → φ s = 0) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    let η := (riemannianBallOf g p R).indicator (fun q => φ (f q / r ^ 2))
    ContMDiff I 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ riemannianClosedBallOf g p r ∧
      ∀ q ∈ riemannianBallOf g p R,
        gradFun g η q = (deriv φ (f q / r ^ 2) / r ^ 2) • gradFun g f q := by
  classical
  dsimp only
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
  let η := (riemannianBallOf g p R).indicator (fun q => φ (f q / r ^ 2))
  have hU : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hclosed : riemannianClosedBallOf g p r ⊆ riemannianBallOf g p R := by
    intro q hq
    exact hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hrR)
  have hs : support η ⊆ riemannianClosedBallOf g p r := by
    intro q hq
    have hqR : q ∈ riemannianBallOf g p R := by
      by_contra hnot
      exact hq (indicator_of_notMem hnot _)
    have hfin : riemannianEDistOf g p q ≠ ⊤ := ne_top_of_lt hqR
    have hval : f q / r ^ 2 < 1 / 2 := by
      apply lt_of_not_ge
      intro h
      exact hq ((indicator_of_mem hqR _).trans (hφzero _ h))
    have hsq := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hval
    have hd : (riemannianEDistOf g p q).toReal ≤ r := by
      dsimp only [f] at hsq
      nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf g p q)]
    exact (ENNReal.le_ofReal_iff_toReal_le hfin hr.le).mpr hd
  have hts : tsupport η ⊆ riemannianClosedBallOf g p r :=
    closure_minimal hs (Metric.isClosed_riemannianClosedBallOf g p r)
  have hloc : ContMDiffOn I 𝓘(ℝ) ∞ (fun q => φ (f q / r ^ 2))
      (riemannianBallOf g p R) :=
    hφ.contMDiff.comp_contMDiffOn (hf.div_const _)
  have hsm : ContMDiff I 𝓘(ℝ) ∞ η :=
    hloc.contMDiff_indicator_of_tsupport_subset hU (hts.trans hclosed)
  refine ⟨hsm, hrc.of_isClosed_subset (isClosed_tsupport η) hts, hts, ?_⟩
  intro q hq
  have heq : η =ᶠ[𝓝 q] (fun y => φ (f y / r ^ 2)) := by
    filter_upwards [hU.mem_nhds hq] with y hy
    exact indicator_of_mem hy _
  have hg : gradFun g η q = gradFun g (fun y => φ (f y / r ^ 2)) q := by
    simp only [gradFun_eq_metricSharp_mfderiv, heq.mfderiv_eq]
    rfl
  have hder : HasDerivAt (fun s : ℝ => φ (s / r ^ 2))
      (deriv φ (f q / r ^ 2) / r ^ 2) (f q) := by
    convert (hφ.differentiable (by simp)).differentiableAt.hasDerivAt.comp (f q)
      ((hasDerivAt_id (f q)).div_const (r ^ 2)) using 1 <;> simp [div_eq_mul_inv, Function.comp_def]
  have hgrad := gradientFun_comp g hder.differentiableAt
    ((hf.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
  rw [hder.deriv] at hgrad
  exact hg.trans hgrad

end DifferentialGeometry.Geometry.Riemannian
end
