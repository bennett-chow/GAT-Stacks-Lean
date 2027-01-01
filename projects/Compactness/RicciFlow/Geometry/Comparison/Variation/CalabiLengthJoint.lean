/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Comparison.Variation.ParametricLength
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi

/-!
# Joint lengths of actual fixed-metric inverse-branch geodesics

The fixed complete metric determines the actual curves. A separate raw metric
family measures their lengths. The actual inverse branch provides Euclidean
endpoint parameters; no smoothness of a length or of a selected path is assumed.
The Calabi-tail specialization produces regularity from the tail's own data.
No distance-support or Ricci-flow conclusion is asserted here.
-/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped ContDiff Topology Manifold

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

private theorem scaledGeodesic_contMDiff
    (g₀ : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g₀)
    (p : M) (ell : ℝ) :
    ContMDiff 𝓘(ℝ, E × ℝ) I ∞ (fun z : E × ℝ =>
      intrinsicGeodesic g₀ hEnorm p
        (ell⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z.1) z.2) := by
  have hscale : ContDiff ℝ ∞ (fun z : E × ℝ => z.2 • (ell⁻¹ • z.1)) :=
    contDiff_snd.smul (contDiff_const.smul contDiff_fst)
  have h := (intrinsicFiber_smooth g₀ hEnorm p).comp hscale.contMDiff
  apply h.congr
  intro z
  rw [← intrinsicGeodesic_smul, ← expMapIntrinsic_def]
  rfl

/-- Exact exponential realization of the actual scaled inverse-branch path.
No restriction on the curve time or on the scale is needed for this identity. -/
theorem ExponentialInverseBranch.scaled_geodesic_eq_expMapIntrinsic
    {g₀ : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g₀} {p : M}
    (B : ExponentialInverseBranch g₀ hEnorm p) (ell : ℝ) (y : M) (r : ℝ) :
    intrinsicGeodesic g₀ hEnorm p
        (ell⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv y)) r =
      expMapIntrinsic g₀ hEnorm p
        (r • (ell⁻¹ •
          (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv y))) := by
  rw [expMapIntrinsic_def, intrinsicGeodesic_smul]

/-- The actual path is jointly smooth in endpoint and curve time on the actual
inverse-branch domain, including a zero scale. -/
theorem ExponentialInverseBranch.contMDiffOn_scaled_geodesic
    {g₀ : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g₀} {p : M}
    (B : ExponentialInverseBranch g₀ hEnorm p) (ell : ℝ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ =>
      intrinsicGeodesic g₀ hEnorm p
        (ell⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv z.1))
        z.2) (B.dom ×ˢ univ) := by
  have hcoord : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞
      (fun z : M × ℝ => (B.inv z.1, z.2)) (B.dom ×ˢ univ) :=
    (B.inv_contMDiffOn.comp contMDiffOn_fst (fun z hz => hz.1)).prodMk_space
      contMDiffOn_snd
  exact (scaledGeodesic_contMDiff g₀ hEnorm p ell).comp_contMDiffOn hcoord

end DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Riemannian.MetricFamily

/-- Joint metric-time and endpoint smoothness of the actual inverse-branch path
length. The fixed complete metric defining the path may differ from the metric
family measuring its length. Degenerate intervals need no regularity premise. -/
theorem arcLength_contMDiffAt_branchGeodesic
    (g₀ : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g₀) {p : M}
    (B : ExponentialInverseBranch g₀ hEnorm p)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) {x : M} (hx : x ∈ B.dom) (ell a b : ℝ)
    (hregular : a ≠ b → ell ≠ 0 ∧ B.inv x ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => arcLength (g z.1) (fun r => intrinsicGeodesic g₀ hEnorm p
        (ell⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv z.2)) r)
        a b) (t, x) := by
  let f : (ℝ × E) × ℝ → M := fun z => intrinsicGeodesic g₀ hEnorm p
    (ell⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm z.1.2) z.2
  have hf : ContMDiff 𝓘(ℝ, (ℝ × E) × ℝ) I ∞ f :=
    (Exponential.scaledGeodesic_contMDiff g₀ hEnorm p ell).comp
      (contDiff_fst.snd.prodMk contDiff_snd).contMDiff
  have hbase : ContMDiff (𝓘(ℝ, ℝ × E).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : (ℝ × E) × M => (z.1.1, z.2)) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hmetric := hg.comp (hbase.contMDiffOn (s := (J ×ˢ univ) ×ˢ univ))
    (fun z hz => ⟨hz.1.1, mem_univ _⟩)
  have hlength : ContDiffAt ℝ ∞
      (fun q : ℝ × E => arcLength (g q.1) (fun r => f (q, r)) a b) (t, B.inv x) := by
    apply arcLength_contDiffAt_metricFamily (fun q : ℝ × E => g q.1)
      (hJ.prod isOpen_univ) hmetric f hf.contMDiffOn a b ⟨ht, mem_univ _⟩
    intro hab r _
    let u : TangentSpace I p := ell⁻¹ •
      (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv x)
    have hu : u ≠ 0 := by
      apply smul_ne_zero (inv_ne_zero (hregular hab).1)
      intro hz
      apply (hregular hab).2
      have heq := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) p) hz
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using heq
    change mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g₀ hEnorm p u) r (1 : ℝ) ≠ 0
    intro hv
    have hs : g₀.inner (intrinsicGeodesic g₀ hEnorm p u r)
        (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g₀ hEnorm p u) r (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g₀ hEnorm p u) r (1 : ℝ)) =
        g₀.inner p u u := by
      simpa only using! intrinsicGeodesic_speedSq_eq g₀ hEnorm p u r
    rw [hv, map_zero] at hs
    exact (ne_of_gt (g₀.pos p u hu)) hs.symm
  have hInv : ContMDiffAt I 𝓘(ℝ, E) ∞ B.inv x :=
    B.inv_contMDiffOn.contMDiffAt (B.hom.open_target.mem_nhds hx)
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun z : ℝ × M => (z.1, B.inv z.2)) (t, x) :=
    contMDiffAt_fst.prodMk_space (hInv.comp (t, x) contMDiffAt_snd)
  simpa only [Function.comp_apply, f] using! hlength.comp_contMDiffAt
    (f := fun z : ℝ × M => (z.1, B.inv z.2)) (x := (t, x)) hcoord

end DifferentialGeometry.Geometry.Riemannian.MetricFamily

namespace DifferentialGeometry

/-- At the tail endpoint the actual inverse-branch path is exactly the tail's
normalized geodesic, with no new choice of initial vector. -/
theorem CalabiTail.scaled_branchGeodesic_at_contact
    {g₀ : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g₀}
    {O x : M} {d : ℝ} (tail : CalabiTail g₀ hEnorm O x d) :
    (fun r => intrinsicGeodesic g₀ hEnorm tail.splitPoint
      (tail.terminalLength⁻¹ •
        (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
          (tail.branch.inv x)) r) =
      intrinsicGeodesic g₀ hEnorm tail.splitPoint
        (tail.terminalLength⁻¹ • tail.endpointVector) := by
  have hinv : tail.branch.inv x = (tail.endpointVector : E) := by
    exact (congrArg tail.branch.inv tail.map_eq.symm).trans
      (tail.branch.hom.left_inv tail.source_mem)
  rw [hinv]
  rfl

/-- Joint smoothness of the actual Calabi terminal length. Membership, scale and
nonzero contact velocity are produced from the tail, not assumed separately. -/
theorem CalabiTail.arcLength_contMDiffAt_metricFamily
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) (hEnorm : IsMetricNorm (g t))
    {O x : M} {d : ℝ} (tail : CalabiTail (g t) hEnorm O x d) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M =>
      arcLength (g z.1) (fun r => intrinsicGeodesic (g t) hEnorm tail.splitPoint
        (tail.terminalLength⁻¹ •
          (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
            (tail.branch.inv z.2)) r) 0 tail.terminalLength) (t, x) := by
  apply Geometry.Riemannian.MetricFamily.arcLength_contMDiffAt_branchGeodesic
    (g t) hEnorm tail.branch g hJ hg ht tail.target_mem tail.terminalLength 0
    tail.terminalLength
  intro _
  refine ⟨tail.terminalLength_pos.ne', ?_⟩
  intro hzero
  have hinv : tail.branch.inv x = (tail.endpointVector : E) := by
    exact (congrArg tail.branch.inv tail.map_eq.symm).trans
      (tail.branch.hom.left_inv tail.source_mem)
  have hv : tail.endpointVector = 0 := by
    change (tail.endpointVector : E) = (0 : E)
    exact hinv.symm.trans hzero
  have hn := tail.endpointVector_norm
  rw [hv, map_zero, Real.sqrt_zero] at hn
  exact tail.terminalLength_pos.ne' hn.symm

end DifferentialGeometry
