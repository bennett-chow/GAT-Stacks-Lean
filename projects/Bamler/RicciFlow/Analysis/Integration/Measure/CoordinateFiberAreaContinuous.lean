/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberBranch
import RicciFlow.Geometry.Manifold.WeightedFiber
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Weighted coordinate-fiber area on a compact regular support

A finite smooth partition on the closed support reduces the full-fiber formula
to actual inverse branches. Both sides are integrable before finite sums are
exchanged with integrals. This proves the corrected global weighted area step in
Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`, after `eq_nab_w_bound`
and in `Cl_m_12`, retaining the actual gradient-Gram Jacobian.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  MeasureTheory Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral of the full-fiber sum of a signed continuous compactly supported
weight equals its Jacobian-weighted full-preimage integral, provided the actual
coordinate map is a local diffeomorphism on the weight's closed support. -/
theorem integral_finsum_coordinate_fiber_eq_of_continuous
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    (w : M → ℝ) (hw : Continuous w) (hwc : HasCompactSupport w)
    (hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) (tsupport w))
    {B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hB : MeasurableSet B) :
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, w q) ∂volume) =
      ∫ q in Y ⁻¹' B, w q * Real.sqrt (G q).det
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  classical
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let G : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
  have hY : Continuous Y :=
    L.symm.continuous.comp (continuous_pi (fun i => (hy i).continuous))
  have hentry i j : Continuous (fun q => G q i j) :=
    (contMDiff_g_inner_of_smooth_sections g
      ⟨gradientFun g (y i), gradientFun_smooth g (hy i)⟩
      ⟨gradientFun g (y j), gradientFun_smooth g (hy j)⟩).continuous
  have hG : Continuous G := continuous_pi (fun i => continuous_pi (hentry i))
  have hcover : tsupport w ⊆ ⋃ q : tsupport w, (hloc q).localInverse.target := by
    intro q hq
    exact mem_iUnion_of_mem ⟨q, hq⟩ (hloc ⟨q, hq⟩).localInverse_mem_target
  obtain ⟨t, ht⟩ := hwc.elim_finite_subcover
    (fun q : tsupport w => (hloc q).localInverse.target)
    (fun q => (hloc q).localInverse.open_target) hcover
  have htcover : tsupport w ⊆ ⋃ i : ↥t, (hloc i.val).localInverse.target := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit, hiq⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hiq
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport w)
    (fun i : ↥t => (hloc i.val).localInverse.target)
    (fun i => (hloc i.val).localInverse.open_target) htcover
  let v (i : ↥t) (q : M) := ρ i q * w q
  have hv (i : ↥t) : Continuous (v i) := (ρ i).contMDiff.continuous.mul hw
  have hvc (i : ↥t) : HasCompactSupport (v i) := hwc.mul_left
  have hvs (i : ↥t) : tsupport (v i) ⊆ tsupport w := tsupport_mul_subset_right
  have hvbranch (i : ↥t) : Function.support (v i) ⊆ (hloc i.val).localInverse.target :=
    fun _ hq => hρ i (tsupport_mul_subset_left (subset_closure hq))
  have hsum (q : M) : ∑ i : ↥t, v i q = w q := by
    by_cases hq : q ∈ tsupport w
    · have hρq : ∑ i : ↥t, ρ i q = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hq
      simp only [v, ← Finset.sum_mul, hρq, one_mul]
    · have hwq : w q = 0 := by
        by_contra hn
        exact hq (subset_closure hn)
      simp only [v, hwq, mul_zero, Finset.sum_const_zero]
  have hinj (q : M) (hq : q ∈ tsupport w) :
      ∃ U, IsOpen U ∧ q ∈ U ∧ Set.InjOn Y U := by
    obtain ⟨Φ, hqΦ, hΦ⟩ := hloc ⟨q, hq⟩
    refine ⟨Φ.source, Φ.open_source, hqΦ, ?_⟩
    intro a ha b hb heq
    apply Φ.toOpenPartialHomeomorph.injOn ha hb
    exact (hΦ ha).symm.trans (heq.trans (hΦ hb))
  have hvloc (i : ↥t) : IsLocalDiffeomorphOn I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ Y (tsupport (v i)) :=
    fun q => hloc ⟨q, hvs i q.property⟩
  have hfin (i : ↥t) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      Function.HasFiniteSupport (fun q : Y ⁻¹' {z} => v i q) :=
    (hvc i).hasFiniteSupport_fiber_of_locally_injective hY
      (fun q hq => hinj q (hvs i hq)) z
  have htarget (i : ↥t) : Integrable (fun z => ∑ᶠ q : Y ⁻¹' {z}, v i q) volume := by
    have hcont := (hv i).finsum_fiber_of_isLocalDiffeomorphOn (hvc i) hY (hvloc i)
    exact hcont.integrable_of_hasCompactSupport ((hvc i).finsum_fiber hY)
  have hdomain (i : ↥t) : Integrable (fun q => v i q * Real.sqrt (G q).det) μ :=
    ((hv i).mul hG.matrix_det.sqrt).integrable_of_hasCompactSupport
      (hvc i).mul_right
  have hfiber (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      (∑ᶠ q : Y ⁻¹' {z}, w q) = ∑ i : ↥t, (∑ᶠ q : Y ⁻¹' {z}, v i q) := by
    calc
      _ = ∑ᶠ q : Y ⁻¹' {z}, ∑ i : ↥t, v i q :=
        finsum_congr (fun q => (hsum q).symm)
      _ = _ := finsum_sum_comm Finset.univ (fun (q : Y ⁻¹' {z}) i => v i q)
        (fun i _ => hfin i z)
  change (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, w q) ∂volume) =
    ∫ q in Y ⁻¹' B, w q * Real.sqrt (G q).det ∂μ
  calc
    _ = ∫ z in B, ∑ i : ↥t, (∑ᶠ q : Y ⁻¹' {z}, v i q) ∂volume :=
      setIntegral_congr_fun hB (fun z _ => hfiber z)
    _ = ∑ i : ↥t, ∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, v i q) ∂volume :=
      integral_finsetSum Finset.univ (fun i _ => (htarget i).integrableOn)
    _ = ∑ i : ↥t, ∫ q in Y ⁻¹' B, v i q * Real.sqrt (G q).det ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsum_coordinate_fiber_eq_of_support_subset_inverse_target
        g y hy (hloc i.val) (v i) (hv i) (hvbranch i) hB
    _ = ∫ q in Y ⁻¹' B, ∑ i : ↥t, v i q * Real.sqrt (G q).det ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => (hdomain i).integrableOn)).symm
    _ = _ := by
      apply setIntegral_congr_fun (hB.preimage hY.measurable)
      intro q _
      change (∑ i : ↥t, v i q * Real.sqrt (G q).det) = w q * Real.sqrt (G q).det
      rw [← Finset.sum_mul, hsum]

end DifferentialGeometry.Integral.Measure
