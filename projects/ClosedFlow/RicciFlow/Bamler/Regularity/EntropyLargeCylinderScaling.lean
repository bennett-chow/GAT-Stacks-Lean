/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyLargeCylinderThreshold
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Large curvature cylinders at arbitrary physical scales

One threshold is chosen before the original source geometry, pole, time and
positive scale. The actual canonical kernel on the entire original time
domain is parabolically rescaled, then identified with the normalized
canonical kernel by uniqueness on actual positive time pairs.

This is the physical-scale curvature conclusion of Bamler I Theorem 10.3,
arXiv:2008.07093v3, in the fixed positive-dimensional standard model. The
closed terminal ball strengthens the source open ball. For `0 < ε ≤ 1`, the
displayed time interval is the source parabolic-neighborhood interval. For
`ε > 1`, it is used literally without extending the source's `P` notation.
No original-reference spatial entropy conclusion is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- An original-reference entropy threshold controls the full physical
curvature norm on the large terminal closed-ball cylinder intersected with
exactly the original time domain. Its constant precedes all source geometry,
spatial poles, terminal times and positive scales. -/
theorem exists_large_cylinder_entropy_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : F.M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -δ ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-ε) * r ^ 2) (t + ε⁻¹ * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r),
                curvDerivNorm 0 (F.S.base.metric v) x ≤ ε * (r ^ 2)⁻¹ := by
  obtain ⟨δ, hδ, hnormalized⟩ :=
    exists_normalized_large_cylinder_entropy_threshold.{u, uE} (E := E) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro D F _ _ hinterval hregular hflow K p t r hr hwindow hN
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hr)
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have ht : t ∈ D.carrier := hwindow ⟨hgap.le, le_rfl⟩
  let Dhat := parabolicInterval D t c ht
  let Fhat := F.parabolicAt p t c hc ht
  let : CompactSpace Fhat.M := inferInstanceAs (CompactSpace F.M)
  let : ConnectedSpace Fhat.M := inferInstanceAs (ConnectedSpace F.M)
  let Khat := rescaledKernel (Module.finrank ℝ E) K c t
  have hintervalhat : OrdConnected Dhat.carrier :=
    parabolicInterval_ordConnected hinterval t c hc ht
  have hregularhat : interior Dhat.carrier ⊆ Dhat.regular :=
    parabolicInterval_interior_subset_regular hregular t c hc ht
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn
      Fhat.S.base.metric Dhat.carrier :=
    F.parabolicAt_isRicciFlowOn p hflow t c hc ht
  let Kcanonical := intervalHeatKernel Fhat.S.base.metric hintervalhat
    hflowhat.metric_local_extension
  have hK : IsEvolvingHeatKernelOn F.S.base.metric D.carrier K :=
    isEvolvingHeatKernelOn_intervalHeatKernel F.S.base.metric hinterval
      hflow.metric_local_extension
  have hKhat : IsEvolvingHeatKernelOn Fhat.S.base.metric Dhat.carrier Khat :=
    hK.parabolic_rescale hflow.metric_local_extension c hc t
  have hKcanonical : IsEvolvingHeatKernelOn Fhat.S.base.metric Dhat.carrier Kcanonical :=
    isEvolvingHeatKernelOn_intervalHeatKernel Fhat.S.base.metric hintervalhat
      hflowhat.metric_local_extension
  have hwindowhat : Icc (-1 : ℝ) 0 ⊆ Dhat.carrier := by
    apply parabolicInterval_Icc_subset_carrier t c hc ht
    simpa only [c, div_inv_eq_mul, neg_one_mul, zero_mul, add_zero, sub_eq_add_neg]
      using hwindow
  have hpair (y : Fhat.M) : Kcanonical Fhat.basepoint 0 y (-1) =
      Khat Fhat.basepoint 0 y (-1) := by
    exact hKhat.unique hKcanonical hintervalhat
      (show ((0, Fhat.basepoint), (-1, y)) ∈ kernelDomainOn Fhat.M Dhat.carrier from
        ⟨hwindowhat ⟨le_rfl, by norm_num⟩,
          hwindowhat ⟨by norm_num, le_rfl⟩, by norm_num⟩)
  have hscaled : c * ((t - r ^ 2) - t) = -1 := by
    dsimp only [c]
    field_simp [hr.ne']
    ring
  have hentropy : pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) 0 Fhat.basepoint =
      pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p := by
    have hsame : pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) 0 Fhat.basepoint =
        pointedNashEntropy Fhat.S.base.metric Khat (-1) 0 Fhat.basepoint := by
      simp only [pointedNashEntropy, hpair]
    rw [hsame]
    simpa only [hscaled, sub_self, mul_zero] using!
      pointedNashEntropy_parabolic_rescale (hK (t - r ^ 2) t hgap hwindow)
        le_rfl hgap le_rfl c hc t p
  have hbound := hnormalized Dhat Fhat hintervalhat hregularhat hflowhat hwindowhat
    (hentropy.symm ▸ hN)
  have hsqrt : Real.sqrt c = r⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hball : riemannianClosedBallOf (Fhat.S.base.metric 0) Fhat.basepoint ε⁻¹ =
      riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r) := by
    have hrad : Real.sqrt c * (ε⁻¹ * r) = ε⁻¹ := by
      rw [hsqrt]
      field_simp [hr.ne']
    change riemannianClosedBallOf (scaleMetric c hc (F.S.base.metric (t + 0 / c)))
      p ε⁻¹ = _
    simpa only [zero_div, add_zero, hrad] using
      riemannianClosedBallOf_scaleMetric c hc (F.S.base.metric t) p (ε⁻¹ * r)
  intro v hv x hx
  let vhat := c * (v-t)
  have hback : t + vhat / c = v := by
    dsimp only [vhat]
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hvhat : vhat ∈ Icc (-(1-ε)) ε⁻¹ ∩ Dhat.carrier := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hh := mul_le_mul_of_nonneg_left hv.1.1 hc.le
      have hid : c * (t - (1-ε) * r ^ 2) = c * t - (1-ε) := by
        dsimp only [c]
        field_simp [hr.ne']
      rw [hid] at hh
      dsimp only [vhat]
      nlinarith only [hh]
    · have hh := mul_le_mul_of_nonneg_left hv.1.2 hc.le
      have hid : c * (t + ε⁻¹ * r ^ 2) = c * t + ε⁻¹ := by
        dsimp only [c]
        field_simp [hr.ne']
      rw [hid] at hh
      dsimp only [vhat]
      nlinarith only [hh]
    · change t + vhat / c ∈ D.carrier
      simpa only [hback] using hv.2
  have hh := hbound vhat hvhat x (hball.symm ▸ hx)
  change curvDerivNorm 0 (scaleMetric c hc (F.S.base.metric (t + vhat / c))) x ≤ ε at hh
  rw [hback, curvDerivNorm_scaleMetric, pow_zero, mul_one] at hh
  simpa only [c] using (div_le_iff₀ hc).mp hh

/-- The physical-scale curvature conclusion with a dimensional threshold
chosen before every raw compact connected canonical-model source. The
solution predicate and full-domain kernel are produced from the actual
Ricci flow; neither is an auxiliary analytic hypothesis. -/
theorem exists_canonical_large_cylinder_entropy_threshold (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D)
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier),
          let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -δ ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-ε) * r ^ 2) (t + ε⁻¹ * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (ε⁻¹ * r),
                curvDerivNorm 0 (S.base.metric v) x ≤ ε * (r ^ 2)⁻¹ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_large_cylinder_entropy_threshold.{u, 0} (E := EuclideanSpace ℝ (Fin n)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hregular hflow K p t r hr hwindow hN
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hgap hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M, basepoint := p, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hbound D F hinterval hregular hflow p t r hr hwindow hN

end RicciFlow.Bamler.Regularity
