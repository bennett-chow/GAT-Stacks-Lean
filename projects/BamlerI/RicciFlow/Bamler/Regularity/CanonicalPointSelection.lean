/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.Selection
import RicciFlow.Bamler.Transport.IntervalNeighborhood
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Original-domain canonical curvature-radius point selection

Bamler I Claim 10.5, arXiv:2008.07093v3, in its normalized `r = t = 1`
proof. The accepted stronger factor-two engine gives the printed factor ten.
Both transport neighborhoods use one kernel on the original time interval;
every two-sided curvature radius is computed on that same original domain.
Extended-real smallness excludes infinite initial radius before taking `toReal`.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Regularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

section SuppliedKernel
variable [PreconnectedSpace M]

/-- The printed factor-ten point selection, with the actual kernel and both
backward neighborhoods on the original interval. The initial and selected
curvature radii retain the entire original two-sided flow domain. -/
theorem exists_curvature_radius_point_selection_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn S.family.metric D.carrier K)
    (hinterval : OrdConnected D.carrier)
    (hg : MetricFamilyLocallySmoothOn S.family.metric 0 1)
    (hcarrier : Icc (0 : ℝ) 1 ⊆ D.carrier)
    (hregular : Ioo (0 : ℝ) 1 ⊆ D.regular)
    (x : M) {A : ℝ} (hA : 0 < A)
    (hsmall : 10 * ENNReal.ofReal A * curvatureRadius S x 1 ≤
      ENNReal.ofReal (1 / 2 : ℝ)) :
    ∃ q ∈ transportNeighborhoodOn S.family.metric K hK hinterval
        (x, ⟨1, hcarrier ⟨by norm_num, le_rfl⟩⟩)
        (10 * A * (curvatureRadius S x 1).toReal)
        ((10 * A * (curvatureRadius S x 1).toReal) ^ 2) 0,
      0 < curvatureRadius S q.1 q.2.1 ∧
      curvatureRadius S q.1 q.2.1 ≤ curvatureRadius S x 1 ∧
      ∀ z ∈ transportNeighborhoodOn S.family.metric K hK hinterval q
          (A * (curvatureRadius S q.1 q.2.1).toReal)
          ((A * (curvatureRadius S q.1 q.2.1).toReal) ^ 2) 0,
        ENNReal.ofReal ((curvatureRadius S q.1 q.2.1).toReal / 10) ≤
          curvatureRadius S z.1 z.2.1 := by
  have hcoef : (10 : ℝ≥0∞) * ENNReal.ofReal A ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr hA).ne'
  have hf : curvatureRadius S x 1 ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top hcoef] at hsmall
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hsmall)
  have hsmallR : 10 * A * (curvatureRadius S x 1).toReal ≤ 1 / 2 := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofNat] using ht
  let hK01 := hK 0 1 (by norm_num) hcarrier
  have hrad : 2 * A * (curvatureRadius S x 1).toReal ≤
      10 * A * (curvatureRadius S x 1).toReal := by
    nlinarith [mul_nonneg hA.le (ENNReal.toReal_nonneg (a := curvatureRadius S x 1))]
  obtain ⟨q, hq, hpos, hle, hbound⟩ := exists_curvature_radius_point_selection S hS
    hK01 hg hcarrier hregular x hA hf (hrad.trans hsmallR)
  have hSR (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric t) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) t := by
    have h := metricDerivAt S hS ⟨t, hregular ht⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric t) y (vec2 v v)) t at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hs10 := (sq_le_sq₀
    (by positivity : 0 ≤ 10 * A * (curvatureRadius S x 1).toReal)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hsmallR
  have hpast10 : 0 ≤ 1 - (10 * A * (curvatureRadius S x 1).toReal) ^ 2 := by
    nlinarith
  have hq10 := transportNeighborhood_mono S.family.metric K hK01 hg hSR _ hrad
    ((sq_le_sq₀ (by positivity) (by positivity)).mpr hrad) le_rfl hpast10 hq
  have hqtime : 3 / 4 ≤ q.2.1 := by
    obtain ⟨_, _, ht, _, _⟩ := hq10
    dsimp at ht
    nlinarith
  have hqf : curvatureRadius S q.1 q.2.1 ≠ ⊤ := ne_top_of_le_ne_top hf hle
  have hrle : (curvatureRadius S q.1 q.2.1).toReal ≤
      (curvatureRadius S x 1).toReal := (ENNReal.toReal_le_toReal hqf hf).mpr hle
  have hAr : A * (curvatureRadius S q.1 q.2.1).toReal ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hrle hA.le]
  have hsA := (sq_le_sq₀
    (by positivity : 0 ≤ A * (curvatureRadius S q.1 q.2.1).toReal)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr hAr
  have hpastq : 0 ≤ q.2.1 - (A * (curvatureRadius S q.1 q.2.1).toReal) ^ 2 := by
    nlinarith
  refine ⟨timePointEmbedding hcarrier q, ?_, hpos, hle, ?_⟩
  · have heq := transportNeighborhoodOn_preimage S.family.metric K hK hinterval hcarrier
      hK01 (x, ⟨1, by norm_num, le_rfl⟩)
      (10 * A * (curvatureRadius S x 1).toReal)
      ((10 * A * (curvatureRadius S x 1).toReal) ^ 2) 0 hpast10
    exact (congrArg (fun U => q ∈ U) heq).mpr hq10
  · intro z hz
    have hzt : z.2.1 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨_, _, hlow, hhigh, _⟩ := hz
      have hhigh' : z.2.1 ≤ q.2.1 := by
        change z.2.1 ≤ q.2.1 + 0 at hhigh
        simpa only [add_zero] using hhigh
      exact ⟨hpastq.trans hlow, hhigh'.trans q.2.2.2⟩
    let z01 : SlabPoint M 0 1 := (z.1, ⟨z.2.1, hzt⟩)
    have hzid : timePointEmbedding hcarrier z01 = z := by
      apply Prod.ext rfl
      exact Subtype.ext rfl
    have heq := transportNeighborhoodOn_preimage S.family.metric K hK hinterval hcarrier
      hK01 q (A * (curvatureRadius S q.1 q.2.1).toReal)
      ((A * (curvatureRadius S q.1 q.2.1).toReal) ^ 2) 0 hpastq
    have hz01 : z01 ∈ transportBackwardBall S.family.metric K hK01 q
        (A * (curvatureRadius S q.1 q.2.1).toReal) := by
      change z01 ∈ transportNeighborhood S.family.metric K hK01 q
        (A * (curvatureRadius S q.1 q.2.1).toReal)
        ((A * (curvatureRadius S q.1 q.2.1).toReal) ^ 2) 0
      rw [← heq]
      change timePointEmbedding hcarrier z01 ∈ transportNeighborhoodOn
        S.family.metric K hK hinterval (timePointEmbedding hcarrier q)
        (A * (curvatureRadius S q.1 q.2.1).toReal)
        ((A * (curvatureRadius S q.1 q.2.1).toReal) ^ 2) 0
      rw [hzid]
      exact hz
    exact hbound z01 hz01

end SuppliedKernel

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

/-- Raw Ricci geometry constructs the full original-domain canonical kernel
before applying the source factor-ten point-selection assertion. No kernel,
solution, local smoothness, or finite-radius hypothesis is supplied separately. -/
theorem exists_curvature_radius_point_selection_canonical
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    (hcarrier : Icc (0 : ℝ) 1 ⊆ D.carrier)
    (x : M) {A : ℝ} (hA : 0 < A)
    (hsmall : 10 * ENNReal.ofReal A * curvatureRadius S x 1 ≤
      ENNReal.ofReal (1 / 2 : ℝ)) :
    let K := intervalHeatKernel S.family.metric hinterval hflow.metric_local_extension
    let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.family.metric hinterval
      hflow.metric_local_extension
    ∃ q ∈ transportNeighborhoodOn S.family.metric K hK hinterval
        (x, ⟨1, hcarrier ⟨by norm_num, le_rfl⟩⟩)
        (10 * A * (curvatureRadius S x 1).toReal)
        ((10 * A * (curvatureRadius S x 1).toReal) ^ 2) 0,
      0 < curvatureRadius S q.1 q.2.1 ∧
      curvatureRadius S q.1 q.2.1 ≤ curvatureRadius S x 1 ∧
      ∀ z ∈ transportNeighborhoodOn S.family.metric K hK hinterval q
          (A * (curvatureRadius S q.1 q.2.1).toReal)
          ((A * (curvatureRadius S q.1 q.2.1).toReal) ^ 2) 0,
        ENNReal.ofReal ((curvatureRadius S q.1 q.2.1).toReal / 10) ≤
          curvatureRadius S z.1 z.2.1 := by
  have hS := hflow.isSolutionOn_of_ordConnected hinterval (by norm_num : (0 : ℝ) < 1)
    hcarrier
  have hregular01 : Ioo (0 : ℝ) 1 ⊆ D.regular :=
    (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  exact exists_curvature_radius_point_selection_on_interval S hS
    (isEvolvingHeatKernelOn_intervalHeatKernel S.family.metric hinterval
      hflow.metric_local_extension) hinterval (hflow.metric_local_extension.mono hcarrier)
    hcarrier hregular01 x hA hsmall

end RicciFlow.Bamler.Regularity
