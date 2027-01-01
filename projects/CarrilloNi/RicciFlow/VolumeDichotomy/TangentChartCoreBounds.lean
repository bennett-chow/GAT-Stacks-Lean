/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentReferenceChartVolume
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange

/-! Uniform reference-ball radii from actual smooth chart metrics. A compact
intrinsic ball, with a larger compact buffer, suffices; no chart completeness
or bound on distances in the ambient slices is postulated. -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F K}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type u} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] in
/-- A globally injective local diffeomorphism has a partial diffeomorphism
with the full source and the same actual map. -/
theorem exists_univ_partialDiffeomorph_of_injective_localDiffeomorph
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hi : Function.Injective f) (p : M) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, Φ.source = univ ∧ (Φ : M → N) = f := by
  let e := Topology.diffeomorphRangeOfInjective hf hi
  let inc := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph J hf.image ⟨e p⟩
  refine ⟨e.toPartialDiffeomorph.trans inc, ?_, rfl⟩
  ext x
  simp [PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph, inc]

omit [I.Boundaryless] [T2Space M] in
/-- A native locally smooth family has genuinely joint continuous metric
coefficients, as required for compact spatial comparison. -/
theorem metricTensor_continuous_of_locallySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) {A : Set ℝ} (hg : LocallySmoothOn g A) :
    tensor0SFamilyContinuousOnSet 2 A
      (fun t x => Tensor0SBundle.metricTensorField (g t) x) := by
  apply metricTensorCont_of_chartGram (K := A) g
  intro x₀ i j
  have hincl : ContinuousOn
      (fun q : {t : ℝ // t ∈ A} × M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ A} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hgram := (chartGramMatrix_joint_contMDiffOn g A hg.contMDiffOn x₀ i j).continuousOn
  exact hgram.comp hincl (fun q hq => ⟨q.1.2,hq⟩)

omit [FiniteDimensional ℝ F] [I.Boundaryless] in
/-- An actual buffered intrinsic chart ball has a uniformly bounded image
radius under every genuine local isometry to any target metric. The target
may depend on the index and need not have the same manifold model. -/
theorem exists_compact_chart_core_uniform_radius
    (g : ℝ → SmoothRiemannianMetric I M) {A : Set ℝ} (hA : IsCompact A)
    (hg : tensor0SFamilyContinuousOnSet 2 A
      (fun t x => Tensor0SBundle.metricTensorField (g t) x))
    (a : ℝ) (p : M) :
    ∃ C : Set M, IsCompact C ∧ C ∈ 𝓝 p ∧ ∃ r : ℝ, 0 < r ∧
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace K N]
        [IsManifold J ∞ N] [T2Space N],
      ∀ (t : ℝ), t ∈ A → ∀ (h : SmoothRiemannianMetric J N) (f : M → N),
        IsLocalDiffeomorph I J ∞ f → Function.Injective f →
        (∀ x (v w : TangentSpace I x), h.inner (f x)
          (mfderiv I J f x v) (mfderiv I J f x w) = (g t).inner x v w) →
        f '' C ⊆ riemannianBallOf h (f p) r := by
  obtain ⟨R,hR,hcompact,-⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds (g a) p
      (show (univ : Set M) ∈ 𝓝 p from univ_mem)
  obtain ⟨L,hL,hcomp⟩ := exists_metric_uniform_equivalent_on_compact
    g (g a) hA hcompact hg
  let C := riemannianClosedBallOf (g a) p (R/4)
  have hC : IsCompact C := hcompact.of_isClosed_subset
    (isClosed_riemannianClosedBallOf (g a) p (R/4))
    (fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hCp : C ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp
    (mem_interior_riemannianClosedBallOf (g a) p (by positivity : 0 < R/4))
  refine ⟨C,hC,hCp,L*R+1,by positivity,?_⟩
  intro N _ _ _ _ t ht h f hf hi hmet y hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨Φ,hsrc,hΦ⟩ := exists_univ_partialDiffeomorph_of_injective_localDiffeomorph f hf hi p
  have hpp : p ∈ riemannianClosedBallOf (g a) p (R/4) := by
    change riemannianEDistOf (g a) p p ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hnorm :=
    edistOf_map_le_of_metric_upper_on_buffered_ball (g a) h Φ p p x
      (by positivity : 0 ≤ R/4) (by linarith : 3*(R/4) < R)
      (by linarith : 0 < L) (by rw [hsrc]; exact subset_univ _) (by
        intro z hz v
        rw [hΦ,hmet]
        have hu := (hcomp t ht).2 z hz v
        have hnn : 0 ≤ (g a).inner z v v := le_of_lt_or_eq
          (by by_cases hv : v = 0
              · right; simp [hv]
              · left; exact (g a).pos z v hv)
        exact hu.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hnn)) hpp hx
  rw [hΦ] at hnorm
  change riemannianEDistOf h (f p) (f x) < ENNReal.ofReal (L*R+1)
  have hsmall : riemannianEDistOf (g a) p x ≤ ENNReal.ofReal (R/4) := hx
  calc
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal (R/4) :=
      hnorm.trans (mul_le_mul_right hsmall _)
    _ = ENNReal.ofReal (L*(R/4)) := (ENNReal.ofReal_mul (by linarith : 0 ≤ L)).symm
    _ < ENNReal.ofReal (L*R+1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)

end RicciFlow.VolumeDichotomy
