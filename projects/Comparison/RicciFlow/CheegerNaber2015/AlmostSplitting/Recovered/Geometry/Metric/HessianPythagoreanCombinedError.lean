/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianPythagoreanEndpointDefect
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments

/-! Integrated actual Pythagorean discrepancy along minimizing geodesics. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The actual Pythagorean discrepancy is bounded by the same length-weighted
combined Hessian error selected by the triple theorem, together with the
scalar endpoint defect. The comparison-segment length may vanish. -/
theorem enorm_pythagorean_discrepancy_increment_le_combined_hessian_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x p q : M)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (minJoin g hEnorm x (minJoin g hEnorm p q t)) (Icc (0 : ℝ) 1) U)
    {ε : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, g.inner (minJoin g hEnorm p q t)
      (gradFun g f (minJoin g hEnorm p q t)) (gradFun g f (minJoin g hEnorm p q t)) ≤ 1 + ε) :
    let σ := minJoin g hEnorm p q
    let α := f q - f p
    let L := riemannianEDist I p q
    let Hseg := fun y z => riemannianEDist I y z ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
        (hessTensorAt g f (minJoin g hEnorm y z t))))
    ‖((riemannianEDist I x q).toReal ^ 2 - (f q - f x) ^ 2) -
        ((riemannianEDist I x p).toReal ^ 2 - (f p - f x) ^ 2)‖ₑ ≤
      2 * (ENNReal.ofReal (Real.sqrt (1 + ε)) * max 1 L *
        (Hseg p q + L * (∫⁻ t in Icc (0 : ℝ) 1, Hseg x (σ t))) +
        ENNReal.ofReal (dist x p + dist p q) *
          ENNReal.ofReal (Real.sqrt (L.toReal ^ 2 - α ^ 2 + ε * α ^ 2))) := by
  let σ := minJoin g hEnorm p q
  let α := f q - f p
  let L := riemannianEDist I p q
  let C := ENNReal.ofReal (Real.sqrt (1 + ε))
  let Hseg := fun y z => riemannianEDist I y z ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
      (hessTensorAt g f (minJoin g hEnorm y z t))))
  let N := ∫⁻ t in Icc (0 : ℝ) 1, Hseg x (σ t)
  let Hpq := Hseg p q
  let V := ENNReal.ofReal (dist x p + dist p q) *
    ENNReal.ofReal (Real.sqrt (L.toReal ^ 2 - α ^ 2 + ε * α ^ 2))
  have hσU : MapsTo σ (Icc (0 : ℝ) 1) U := by
    intro t ht
    simpa only [minJoin_one] using hpath t ht (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hα : ENNReal.ofReal |α| ≤ C * L := by
    have ha := enorm_sub_le_lintegral_gradient_minJoin g hEnorm p q
      (fun t ht => (hf.contMDiffAt (hU.mem_nhds (hσU ht))).of_le (by simp))
    have hI : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (σ t) (gradFun g f (σ t)) (gradFun g f (σ t))))) ≤ C := by
      calc
        _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, C := by
          apply setLIntegral_mono' measurableSet_Icc
          intro t ht
          exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hgrad t ht))
        _ = _ := by simp
    have hh := ha.trans (mul_le_mul' le_rfl hI)
    simpa only [α, ← ofReal_norm, Real.norm_eq_abs, mul_comm] using hh
  have hN : ENNReal.ofReal |α| * N ≤ C * max 1 L * (L * N) := by
    calc
      _ ≤ (C * L) * N := mul_le_mul' hα le_rfl
      _ = C * 1 * (L * N) := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (le_max_left 1 L)) le_rfl
  have hH : ENNReal.ofReal |α| * Hpq ≤ C * max 1 L * Hpq :=
    mul_le_mul' (hα.trans (mul_le_mul' le_rfl (le_max_right 1 L))) le_rfl
  have hb := enorm_pythagorean_discrepancy_increment_le_hessian_and_endpoint_defect
    g hEnorm hU hf x p q hpath hgrad
  have htwo : ENNReal.ofReal (2 * |α|) = 2 * ENNReal.ofReal |α| := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  change _ ≤ 2 * (ENNReal.ofReal |α| * N + V) + ENNReal.ofReal (2 * |α|) * Hpq at hb
  rw [htwo] at hb
  calc
    _ ≤ 2 * (ENNReal.ofReal |α| * N + V) + 2 * ENNReal.ofReal |α| * Hpq := hb
    _ = 2 * ((ENNReal.ofReal |α| * Hpq + ENNReal.ofReal |α| * N) + V) := by ring
    _ ≤ 2 * ((C * max 1 L * Hpq + C * max 1 L * (L * N)) + V) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add hH hN) le_rfl)
    _ = _ := by dsimp only [N, Hpq, C, V]; ring
end DifferentialGeometry
