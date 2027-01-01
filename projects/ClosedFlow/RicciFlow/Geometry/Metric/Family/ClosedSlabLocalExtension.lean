/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.CoefficientExtension
import DifferentialGeometry.Tensor.BilinearForm.Coordinates

/-! # Actual local endpoint witnesses from full closed-slab smoothness

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `mdlBasis`, private `coCLM`, private
`coCLM_apply`, private `munit`, private `munit_apply`, private `bilin_expand`, private `clm_eq_sum`
from private `mdlBasis`, private `coCLM`, private `coCLM_apply`, private `munit`, private
`munit_apply`, private `bilin_expand`, private `clm_eq_sum` in
`Geometry/Metric/Construction/SmoothMetricFromCoefficients.lean`. Changes: copied verbatim, as
private declarations.
-/

noncomputable section
open Bundle Set Manifold DifferentialGeometry Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def mdlBasis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  Module.finBasis ℝ E


private def coCLM (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  ((mdlBasis E).coord i).toContinuousLinearMap

@[simp] private lemma coCLM_apply (i : Fin (Module.finrank ℝ E)) (v : E) :
    coCLM (E := E) i v = (mdlBasis E).coord i v := rfl


private def munit (i j : Fin (Module.finrank ℝ E)) : E →L[ℝ] E →L[ℝ] ℝ :=
  (coCLM (E := E) i).smulRight (coCLM (E := E) j)

@[simp] private lemma munit_apply (i j : Fin (Module.finrank ℝ E)) (v w : E) :
    munit (E := E) i j v w = (mdlBasis E).coord i v * (mdlBasis E).coord j w := by
  simp [munit, ContinuousLinearMap.smulRight_apply, smul_eq_mul]


private lemma bilin_expand (φ : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    φ v w = ∑ i, ∑ j,
      (mdlBasis E).coord i v * (mdlBasis E).coord j w * φ (mdlBasis E i) (mdlBasis E j) := by
  set b := mdlBasis E with hb
  have hcoord : ∀ (u : E) (i : Fin (Module.finrank ℝ E)), b.coord i u = b.repr u i :=
    fun u i => Module.Basis.coord_apply b i u
  have e1 : φ v = ∑ i, b.repr v i • φ (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
  have e2 : ∀ i, φ (b i) w = ∑ j, b.repr w j • φ (b i) (b j) := by
    intro i
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]
  calc φ v w
      = (∑ i, b.repr v i • φ (b i)) w := by rw [e1]
    _ = ∑ i, b.repr v i • φ (b i) w := by
          rw [sum_apply]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [smul_apply]
    _ = ∑ i, b.repr v i • ∑ j, b.repr w j • φ (b i) (b j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [e2 i]
    _ = ∑ i, ∑ j, b.coord i v * b.coord j w * φ (b i) (b j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [smul_eq_mul, smul_eq_mul, hcoord, hcoord]
          ring


private lemma clm_eq_sum (φ : E →L[ℝ] E →L[ℝ] ℝ) :
    φ = ∑ i, ∑ j, φ (mdlBasis E i) (mdlBasis E j) • munit (E := E) i j := by
  ext v w
  rw [bilin_expand (E := E) φ v w]
  simp only [sum_apply, smul_apply, munit_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring


/-- Full joint smoothness on a nondegenerate closed time slab yields actual local
bilinear extensions. This uses the pinned parametric interval extension theorem;
it is not a consequence of interior-only metric-family regularity. -/
theorem locallySmoothOn_of_jointContMDiffOn_closed
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ)) : LocallySmoothOn g (Icc a b) := by
  classical
  intro p hp
  obtain ⟨U, hU, hpU, hUb, A, hA, heq⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_local_metric_coefficient_extension g hab hg p.2
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p.2
  have hUe : U ⊆ e.baseSet := by
    dsimp only [e]
    rw [hom_trivializationAt (RingHom.id ℝ) p.2,
      Bundle.Trivialization.baseSet_continuousLinearMap]
    intro y hy
    refine ⟨hUb hy, ?_⟩
    rw [hom_trivializationAt (RingHom.id ℝ) p.2,
      Bundle.Trivialization.baseSet_continuousLinearMap]
    exact ⟨hUb hy, mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) p.2⟩
  let B (z : ℝ × M) : E →L[ℝ] E →L[ℝ] ℝ :=
    ∑ i, ∑ j, A z (mdlBasis E i) (mdlBasis E j) • munit (E := E) i j
  have hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      B (univ ×ˢ U) := by
    apply contMDiffOn_finsetSum
    intro i _
    apply contMDiffOn_finsetSum
    intro j _
    exact (hA _ _).smul contMDiffOn_const
  let l (z : ℝ × M) := e.symmL ℝ z.2 (B z)
  refine ⟨univ ×ˢ U, (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hpU⟩, l, ?_, ?_⟩
  · have hs := e.contMDiffOn_symm.comp (contMDiffOn_snd.prodMk hB)
      (show MapsTo (fun z : ℝ × M => (z.2, B z)) (univ ×ˢ U) e.target from
        fun z hz => by simpa only [e.mem_target] using hUe hz.2)
    apply hs.congr
    intro z hz
    change (⟨z.2, e.symmL ℝ z.2 (B z)⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) = _
    rw [e.symmL_apply (hUe hz.2)]
    exact e.mk_symm (hUe hz.2) (B z)
  · intro z hz hzs
    have hcoord : B z = e.continuousLinearMapAt ℝ z.2 ((g z.1).inner z.2) := by
      rw [clm_eq_sum (e.continuousLinearMapAt ℝ z.2 ((g z.1).inner z.2))]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hUe hz.2)]
      exact (heq z.1 hzs.1 z.2 hz.2 _ _).trans
        (DifferentialGeometry.BilinearForm.trivializationAt_apply p.2 (hUb hz.2)
          ((g z.1).inner z.2) _ _).symm
    dsimp only [l]
    rw [hcoord, e.symmL_continuousLinearMapAt (hUe hz.2)]
end RicciFlow.Geometry.Metric.Family
