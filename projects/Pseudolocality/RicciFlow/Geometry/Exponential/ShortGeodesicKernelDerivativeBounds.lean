/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.FramedInverseBranch
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelMass
import RicciFlow.Analysis.Manifold.FiniteBranchPresentation
import RicciFlow.Geometry.Operator.HessianFiniteSum

/-! # Derivative bounds for the actual short-geodesic kernel -/
set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Local branch estimates sum to bounds for the actual kernel. The number
of terms is exactly the compact fiber multiplicity at the target point. -/
theorem shortGeodesicKernel_target_derivative_count_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r H₀ : ℝ}
    (hr : 0 < r) (hH₀ : 0 ≤ H₀)
    (hloc : ∀ p : M, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r))
    (hhess : ∀ (p : M) (B : ExponentialInverseBranch g hg p) (u : TangentSpace I p),
      tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source →
      Real.sqrt (g.inner p u u) ≤ r →
      ∀ Y : TangentSpace I (expMapIntrinsic g hg p u),
        |hessFun g (branchEnergy g B) (expMapIntrinsic g hg p u) Y Y| ≤
          H₀ * g.inner (expMapIntrinsic g hg p u) Y Y) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (p y : M) (Y : TangentSpace I y),
      |mvfderiv I (shortGeodesicKernel g hg r p) y Y| ≤
        (Nat.card ↥(Metric.closedBall (0 : E) (r / 2) ∩
          (intrinsicFramedExp g hg p) ⁻¹' {y}) : ℝ) * C₁ * Real.sqrt (g.inner y Y Y) ∧
      |hessFun g (shortGeodesicKernel g hg r p) y Y Y| ≤
        (Nat.card ↥(Metric.closedBall (0 : E) (r / 2) ∩
          (intrinsicFramedExp g hg p) ⁻¹' {y}) : ℝ) * C₂ * g.inner y Y Y := by
  classical
  let c := 16 / r ^ 2
  obtain ⟨D, hD, hφ, hφ₁, hφ₂⟩ := smoothRelativeProfile_scaled_derivative_bounds c
  let C₁ := D * |c| * r
  let C₂ := D * c ^ 2 * r ^ 2 + D * |c| * H₀
  refine ⟨C₁, C₂, by positivity, by positivity, ?_⟩
  intro p y Y
  let F := intrinsicFramedExp (I := I) g hg p
  let w := shortGeodesicWeight (E := E) r
  let K := Metric.closedBall (0 : E) (r / 2)
  have hF := (intrinsicFrame_smooth g hg p).continuous
  have hK : IsCompact K := isCompact_closedBall _ _
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F K := fun z =>
    hloc p ⟨z, Metric.closedBall_subset_ball (by linarith) z.property⟩
  obtain ⟨hw, hsupport, _, _⟩ := shortGeodesicWeight_properties (E := E) hr
  have hfin := RicciFlow.Topology.finite_compact_fiber hF hK hlocal.isLocalHomeomorphOn y
  let ι := K ∩ F ⁻¹' {y}
  let : Fintype ι := hfin.fintype
  obtain ⟨φ, hφmap, hcenter, hnear⟩ :=
    RicciFlow.Analysis.Manifold.exists_finite_branch_presentation F hF w y hK
      (V₀ := univ) Filter.univ_mem (fun _ hz _ => hsupport (subset_closure hz)) hlocal
  let f : ι → M → ℝ := fun i z => w ((φ i).invFun z)
  let U := ⋂ i : ι, (φ i).target
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => (φ i).open_target)
  have hyU : y ∈ U := mem_iInter.mpr (Filter.Eventually.self_of_nhds hnear).1
  have hw' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ w univ := hw.contMDiff.contMDiffOn
  have hf (i : ι) : ContMDiffOn I 𝓘(ℝ) ∞ (f i) U :=
    hw'.comp
      ((φ i).contMDiffOn_invFun.mono (fun _ hz => mem_iInter.mp hz i))
      (fun _ _ => mem_univ _)
  have hsum : shortGeodesicKernel g hg r p =ᶠ[nhds y] (fun z => ∑ i : ι, f i z) := by
    filter_upwards [hnear] with z hz
    simpa only [tsum_fintype, shortGeodesicKernel, F, w, f] using hz.2
  have hbound (i : ι) :
      |mvfderiv I (f i) y Y| ≤ C₁ * Real.sqrt (g.inner y Y Y) ∧
      |hessFun g (f i) y Y Y| ≤ C₂ * g.inner y Y Y := by
    let B := framedInverseBranch g hg p (φ i) (hφmap i).2
    have hB := framedInverseBranch_properties g hg p (φ i) (hφmap i).2 r
    let u := normalFrame g p (i : E)
    have hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source :=
      (hB.2.1 i).mpr (hφmap i).1
    have hlen : Real.sqrt (g.inner p u u) ≤ r := by
      rw [normalFrame_normSq, Real.sqrt_sq (norm_nonneg _)]
      have hi : ‖(i : E)‖ ≤ r / 2 := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right] using i.property.1
      linarith
    have hq : expMapIntrinsic g hg p u = y := i.property.2
    have hb := branch_profile_derivative_bounds g hg p B u hu hφ
      (mul_nonneg hD.le (abs_nonneg c)) (mul_nonneg hD.le (sq_nonneg c)) hφ₁ hφ₂ hlen
      (show TangentSpace I (expMapIntrinsic g hg p u) from Y)
      (hhess p B u hu hlen _)
    have he : f i = fun z => smoothRelativeProfile (c * branchEnergy g B z) := funext hB.2.2
    rw [he]
    rw [hq] at hb
    exact hb
  have hd : mvfderiv I (shortGeodesicKernel g hg r p) y Y =
      ∑ i : ι, mvfderiv I (f i) y Y := by
    calc
      _ = mvfderiv I (fun z => ∑ i : ι, f i z) y Y := by
        rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv, hsum.mfderiv_eq]
        rfl
      _ = _ := mvfderiv_finset_sum_apply_at Finset.univ f Y
        (fun i _ => ((hf i y hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp))
  have hh : hessFun g (shortGeodesicKernel g hg r p) y Y Y =
      ∑ i : ι, hessFun g (f i) y Y Y := by
    rw [hessFun_congr g hsum]
    exact RicciFlow.Geometry.Operator.hessian_finset_sum_of_contMDiffOn
      g Finset.univ f hU hf hyU Y Y
  constructor
  · rw [hd]
    calc
      _ ≤ ∑ i : ι, |mvfderiv I (f i) y Y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, C₁ * Real.sqrt (g.inner y Y Y) :=
        Finset.sum_le_sum (fun i _ => (hbound i).1)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]; ring
  · rw [hh]
    calc
      _ ≤ ∑ i : ι, |hessFun g (f i) y Y Y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, C₂ * g.inner y Y Y := Finset.sum_le_sum (fun i _ => (hbound i).2)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]; ring

end RicciFlow.Geometry.Exponential
