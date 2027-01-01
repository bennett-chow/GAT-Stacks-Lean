/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.DistanceCutoff
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis

/-! The center of a squared-distance barrier has the exact Euclidean Laplacian. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual squared distance has a smooth upper support at its center
whose Laplacian is exactly twice the dimension. -/
theorem exists_upper_squared_distance_support_at_center
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M) :
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ o ∧ ψ o = 0 ∧
      (∀ᶠ y in 𝓝 o, (riemannianEDistOf g o y).toReal ^ 2 ≤ ψ y) ∧
      laplacian (LeviCivita g) g ψ o = 2 * (Module.finrank ℝ E : ℝ) := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨B, hB0⟩ := exists_exponentialInverseBranch_zero_mem g hEnorm o
  have hBo : o ∈ B.dom := by
    have hh := B.hom.map_source hB0
    have he : B.hom 0 = o := by
      have he := (B.hom_eq hB0).symm
      simpa only [map_zero, expMapIntrinsic_zero] using he
    rwa [he] at hh
  have hBs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (branchEnergy g B) o :=
    (contMDiffOn_branchEnergy B o hBo).contMDiffAt (B.hom.open_target.mem_nhds hBo)
  refine ⟨fun y => 2 * branchEnergy g B y, contMDiffAt_const.mul hBs, ?_, ?_, ?_⟩
  · change 2 * branchEnergy g B o = 0
    rw [branchEnergy_center B hB0, mul_zero]
  · filter_upwards [B.hom.open_target.mem_nhds hBo] with y hy
    let v := (tangentSpaceModelContinuousLinearEquiv (I := I) o).symm (B.inv y)
    have hv : expMapIntrinsic g hEnorm o v = y := B.right_inv hy
    have hh := intrinsicGeodesic_riemannianEDist_le g hEnorm o v
      (s := 0) (t := 1) (by norm_num)
    rw [intrinsicGeodesic_zero, sub_zero, mul_one] at hh
    change riemannianEDist I o (expMapIntrinsic g hEnorm o v) ≤ _ at hh
    rw [hv] at hh
    have hreal : (riemannianEDistOf g o y).toReal ≤ Real.sqrt (g.inner o v v) :=
      ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hh
    have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    rw [Real.sq_sqrt (metric_inner_self_nonneg g o v)] at hs
    have he : 2 * branchEnergy g B y = g.inner o v v := by
      change 2 * ((1 / 2 : ℝ) * g.inner o v v) = _
      ring
    rwa [he]
  · have hnear : ∀ᶠ y in 𝓝 o,
        MDifferentiableAt I 𝓘(ℝ, ℝ) (branchEnergy g B) y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hBs.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hl := laplacian_smul_at (LeviCivita g) g 2 hnear
      ((gradientFun_contMDiffAt g hBs).mdifferentiableAt (by simp))
    change laplacian (LeviCivita g) g (fun y => 2 * branchEnergy g B y) o =
      2 * laplacian (LeviCivita g) g (branchEnergy g B) o at hl
    rw [hl]
    congr 1
    let b := smoothOrthoFrameBasis g o
    have hb (i j : Fin (Module.finrank ℝ E)) :
        g.inner o (b i) (b j) = if i = j then 1 else 0 := by
      simp only [b, smoothOrthoFrameBasis_apply]
      exact smoothOrthoFrame_orthonormal_at_center g o i j
    rw [laplacian_eq_sum_hessFun_of_contMDiffOn g B.hom.open_target
      (contMDiffOn_branchEnergy B) hBo b hb]
    simp only [branchEnergy_hess_zero g hEnorm o B hB0, hb, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
end DifferentialGeometry
