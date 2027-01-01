/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointDerivative
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Actual scalar values along minimizing segments are nearly affine. -/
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
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The scalar value along a canonical minimizing segment differs from the
linear interpolation of its actual endpoint values by its squared length times
the integrated invariant Hessian norm. The endpoints need not lie in a supplied
product chart, and the source function only needs local smoothness. -/
theorem enorm_minJoin_sub_affine_endpoints_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (minJoin g hEnorm x y t) - ((1 - t) * f x + t * f y)‖ₑ ≤
      (riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y a) 2
          (hessTensorAt g f (minJoin g hEnorm x y a)))) := by
  let γ := minJoin g hEnorm x y
  let F := fun s : ℝ => f (γ s) - s * (f y - f x)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y)
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hcomp : ContDiffOn ℝ ∞ (f ∘ γ) (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ.contMDiffOn (fun _ hz => hz))
  have hF : ContDiffOn ℝ 1 F (Icc (0 : ℝ) t) :=
    ((hcomp.sub (contDiff_id.mul contDiff_const).contDiffOn).of_le (by simp)).mono
      (fun s hs => hpath ⟨hs.1, hs.2.trans ht.2⟩)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      deriv F s = deriv (f ∘ γ) s - (f y - f x) := by
    have hfs := (hcomp.contDiffAt (hpre.mem_nhds (hpath hs))).differentiableAt
      (by simp)
    simpa only [one_mul] using!
      (hfs.hasDerivAt.sub ((hasDerivAt_id s).mul_const (f y - f x))).deriv
  have hvar := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF ht.1
  have heq : F t - F 0 = f (γ t) - ((1 - t) * f x + t * f y) := by
    dsimp only [F]
    simp only [γ, minJoin_zero, zero_mul, sub_zero]
    ring
  rw [heq] at hvar
  apply hvar.trans
  calc
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖deriv F s‖ₑ :=
      lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
    _ ≤ ∫⁻ _s in Icc (0 : ℝ) 1,
        ((riemannianEDist I x y) ^ 2 * (∫⁻ z in Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (normSq0S g (γ z) 2 (hessTensorAt g f (γ z)))))) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      rw [hd s hs]
      exact enorm_deriv_minJoin_sub_endpoint_difference_le_hessian g hEnorm hU hf
        x y hpath hs
    _ = _ := by
      simp only [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      rfl
end DifferentialGeometry
