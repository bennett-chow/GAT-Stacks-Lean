/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ShortGeodesicKernel
import RicciFlow.Geometry.Exponential.DiagonalLocalDiffeomorph
import RicciFlow.Topology.VectorBundle.CompactDisks
import DifferentialGeometry.Geometry.Metric.BundleModelNorm

/-! # Intrinsic diagonal-fiber representation of the short-geodesic kernel -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The intrinsic radial weight on the tangent bundle, without a choice of frame. -/
def shortGeodesicTangentWeight (g : SmoothRiemannianMetric I M) (r : ℝ)
    (u : TangentBundle I M) : ℝ :=
  smoothRelativeProfile (8 * g.inner u.proj u.snd u.snd / r ^ 2)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The intrinsic weight is jointly smooth in the base and tangent vector. -/
theorem contMDiff_shortGeodesicTangentWeight (g : SmoothRiemannianMetric I M) (r : ℝ) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (shortGeodesicTangentWeight g r) := by
  have hproj : ContMDiff I.tangent I ∞ (π E (TangentSpace I : M → Type _)) :=
    Bundle.contMDiff_proj (TangentSpace I : M → Type _)
  have hv : ContMDiff I.tangent I.tangent ∞
      (fun u : TangentBundle I M => (⟨u.proj, u.snd⟩ : TangentBundle I M)) := contMDiff_id
  have hi : ContMDiff I.tangent (I.prod 𝓘(ℝ)) ∞
      (fun u : TangentBundle I M => (⟨u.proj, g.inner u.proj u.snd u.snd⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := fun u : TangentBundle I M => u.proj) (g.contMDiff.comp hproj) hv hv
  have hs : ContMDiff I.tangent 𝓘(ℝ) ∞
      (fun u : TangentBundle I M => g.inner u.proj u.snd u.snd) := by
    intro u
    exact (Bundle.contMDiffAt_totalSpace.mp (hi u)).2
  exact smoothRelativeProfile_contDiff.contMDiff.comp
    ((contMDiff_const.mul hs).div_const _)

/-- The framed exponential sum equals the intrinsic sum over the actual two-endpoint
map. This identifies every branch and its weight, rather than choosing a branch. -/
theorem shortGeodesicKernel_eq_diagonal_fiber_sum
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (r : ℝ) (p q : M) :
    shortGeodesicKernel g hg r p q =
      ∑' u : (diagExp g hg) ⁻¹' {(p, q)}, shortGeodesicTangentWeight g r u := by
  classical
  let S := (intrinsicFramedExp g hg p) ⁻¹' {q}
  let T := (diagExp g hg) ⁻¹' {(p, q)}
  let b : S → T := fun z => ⟨⟨p, normalFrame g p z⟩, by
    change (p, expMapIntrinsic g hg p (normalFrame g p z)) = (p, q)
    exact Prod.ext rfl z.property⟩
  have hinj : Function.Injective b := by
    intro z w h
    apply Subtype.ext
    apply (normalFrame g p).injective
    exact congrArg (fun u : T => (u.val.snd : E)) h
  have hsurj : Function.Surjective b := by
    rintro ⟨⟨x, v⟩, h⟩
    have hx := congrArg Prod.fst h
    change x = p at hx
    subst x
    have hq := congrArg Prod.snd h
    refine ⟨⟨(normalFrame g p).symm v, ?_⟩, ?_⟩
    · change intrinsicFramedExp g hg p ((normalFrame g p).symm v) = q
      rw [intrinsicFrame_apply (I := I) g hg p, ContinuousLinearEquiv.apply_symm_apply]
      exact hq
    · apply Subtype.ext
      exact TotalSpace.ext rfl (heq_of_eq ((normalFrame g p).apply_symm_apply v))
  let e : S ≃ T := Equiv.ofBijective b ⟨hinj, hsurj⟩
  have he := e.tsum_eq (fun u : T => shortGeodesicTangentWeight g r u)
  rw [← he]
  apply tsum_congr
  intro z
  change shortGeodesicWeight r (z : E) =
    smoothRelativeProfile (8 * g.inner p (normalFrame g p z) (normalFrame g p z) / r ^ 2)
  rw [normalFrame_normSq]
  rfl

/-- The actual kernel is jointly smooth when every sufficiently short vector
has a fixed-base inverse branch. Compact disks and the diagonal map construct
all nearby contributing branches with one common support control. -/
theorem contMDiff_shortGeodesicKernel
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (hbranches : ∀ (p : M) (v : TangentSpace I p), Real.sqrt (g.inner p v v) < r →
      ∃ B : ExponentialInverseBranch g hg p,
        tangentSpaceModelContinuousLinearEquiv (I := I) p v ∈ B.hom.source) :
    ContMDiff (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M => shortGeodesicKernel g hg r z.1 z.2) := by
  have hEq : (fun z : M × M => shortGeodesicKernel g hg r z.1 z.2) =
      (fun z => ∑' u : (diagExp g hg) ⁻¹' {z}, shortGeodesicTangentWeight g r u) :=
    funext fun z => shortGeodesicKernel_eq_diagonal_fiber_sum g hg r z.1 z.2
  rw [hEq]
  have hD : ContMDiff I.tangent (I.prod I) ∞ (diagExp g hg) :=
    (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).prodMk (intrinsicExp_smooth g hg)
  intro z
  let : LocallyCompactSpace M :=
    DifferentialGeometry.Integral.Measure.locallyCompactSpace_of_chartedSpace E H I M
  obtain ⟨V, hV, hcompact⟩ := RicciFlow.Topology.VectorBundle.exists_compact_local_disk
    (F := E) (E := TangentSpace I) z.1 (r / 2)
  let C := {u : TangentBundle I M | u.proj ∈ V ∧ ‖u.snd‖ ≤ r / 2}
  apply RicciFlow.Analysis.Manifold.contMDiffAt_fiber_sum_of_local_compact_support
    (diagExp g hg) hD.continuous (shortGeodesicTangentWeight g r)
    (contMDiff_shortGeodesicTangentWeight g r) z (K := C) hcompact
    (V₀ := Prod.fst ⁻¹' V) (continuous_fst.continuousAt.preimage_mem_nhds hV)
  · intro u hu hbase
    refine ⟨hbase, ?_⟩
    by_contra hnorm
    have hnr : r / 2 < ‖u.snd‖ := lt_of_not_ge hnorm
    have harg : 2 ≤ 8 * g.inner u.proj u.snd u.snd / r ^ 2 := by
      rw [← hg.inner_eq, real_inner_self_eq_norm_sq]
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith [sq_nonneg (‖u.snd‖ - r / 2)]
    exact hu (smoothRelativeProfile_eq_zero harg)
  · intro u
    have hlen : Real.sqrt (g.inner u.val.proj u.val.snd u.val.snd) < r := by
      rw [← hg.inner_eq, ← norm_eq_sqrt_real_inner]
      exact u.property.2.trans_lt (by linarith)
    obtain ⟨B, hB⟩ := hbranches u.val.proj u.val.snd hlen
    exact diagExp_isLocalDiffeomorphAt_of_branch g hg u B hB

end RicciFlow.Geometry.Exponential
