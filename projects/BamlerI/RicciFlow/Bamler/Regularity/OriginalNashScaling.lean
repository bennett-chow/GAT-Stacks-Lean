/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.OriginalNashThreshold
import RicciFlow.Bamler.Regularity.EntropyLargeCylinderScaling
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Physical original-reference entropy and regularity in dimension one

A dimension-one entropy threshold controls the original-reference Nash entropy
on the closed backward cylinder at every physical scale. The same full-domain
canonical kernel is identified with its normalized counterpart at every target
pair. The entropy has no scaling multiplier.

Combining the threshold with the accepted curvature theorem gives both
conclusions of Bamler I Theorem 10.3 in dimension one and `0 < ε ≤ 1`, with
closed terminal balls. The curvature interval includes admitted future times;
the entropy interval ends at the original terminal time. No convention for
`ε > 1`, general-dimensional entropy result or full Claim 10.7 is asserted.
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

/-- The original-reference dimension-one entropy threshold at arbitrary
physical scales. The constant precedes every geometric object, pole, time and
positive radius, and the original terminal slice is included. -/
theorem exists_original_nash_threshold_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) :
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
            ∀ v ∈ Icc (t - (1-ε) * r ^ 2) t ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r),
                -ε ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) v x := by
  obtain ⟨δ, hδ, hnormalized⟩ :=
    exists_normalized_original_nash_threshold_of_finrank_eq_one.{u, uE}
      (E := E) hdim ε hε hεone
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
  have hscaled : c * ((t - r ^ 2) - t) = -1 := by
    dsimp only [c]
    field_simp [hr.ne']
    ring
  have hpair (v : ℝ) (hv : v ∈ Dhat.carrier) (hvgap : -1 < v)
      (x y : Fhat.M) : Kcanonical x v y (-1) = Khat x v y (-1) := by
    exact hKhat.unique hKcanonical hintervalhat
      (show ((v, x), (-1, y)) ∈ kernelDomainOn Fhat.M Dhat.carrier from
        ⟨hwindowhat ⟨le_rfl, by norm_num⟩, hv, hvgap⟩)
  have hentropy (v : ℝ) (hv : t - r ^ 2 < v) (hvt : v ≤ t) (x : F.M) :
      pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x =
        pointedNashEntropy F.S.base.metric K (t - r ^ 2) v x := by
    have hvhat : c * (v-t) ∈ Dhat.carrier := by
      change t + (c * (v-t)) / c ∈ D.carrier
      rw [mul_div_cancel_left₀ _ hc.ne']
      have hback : t + (v-t) = v := by ring
      rw [hback]
      exact hwindow ⟨hv.le, hvt⟩
    have hvgap : -1 < c * (v-t) := by
      rw [← hscaled]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hv t) hc
    have hsame :
        pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x =
          pointedNashEntropy Fhat.S.base.metric Khat (-1) (c * (v-t)) x := by
      have hpoint (y : Fhat.M) : Kcanonical x (c * (v-t)) y (-1) =
          Khat x (c * (v-t)) y (-1) := hpair _ hvhat hvgap x y
      simp only [pointedNashEntropy, hpoint]
    rw [hsame]
    simpa only [hscaled] using!
      pointedNashEntropy_parabolic_rescale (hK (t - r ^ 2) t hgap hwindow)
        le_rfl hv hvt c hc t x
  have hentropy_base :
      pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) 0 Fhat.basepoint =
        pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p := by
    change pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) 0 p = _
    simpa only [sub_self, mul_zero] using hentropy t hgap le_rfl p
  have hbound := hnormalized Dhat Fhat hintervalhat hregularhat hflowhat hwindowhat
    (hentropy_base.symm ▸ hN)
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
  have hvhat : vhat ∈ Icc (-(1-ε)) 0 ∩ Dhat.carrier := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hh := mul_le_mul_of_nonneg_left hv.1.1 hc.le
      have hid : c * (t - (1-ε) * r ^ 2) = c * t - (1-ε) := by
        dsimp only [c]
        field_simp [hr.ne']
      rw [hid] at hh
      dsimp only [vhat]
      nlinarith only [hh]
    · exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hv.1.2)
    · change t + vhat / c ∈ D.carrier
      simpa only [hback] using hv.2
  have hsv : t - r ^ 2 < v := by
    nlinarith only [hv.1.1, mul_pos hε (sq_pos_of_pos hr)]
  have hh := hbound vhat hvhat x (hball.symm ▸ hx)
  change -ε ≤ pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x at hh
  rw [hentropy v hsv hv.1.2 x] at hh
  exact hh

/-- The dimensional threshold for raw compact connected one-dimensional
sources. Actual Ricci geometry produces the solution contract and full-domain
canonical kernel before the target pole, time and scale are chosen. -/
theorem exists_canonical_original_nash_threshold_dimension_one
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
      ⟨by norm_num⟩
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (M := M) D)
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier),
          let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -δ ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-ε) * r ^ 2) t ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (ε⁻¹ * r),
                -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) v x := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨by norm_num⟩
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_original_nash_threshold_of_finrank_eq_one.{u, 0}
      (E := EuclideanSpace ℝ (Fin 1)) (by norm_num) ε hε hεone
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hregular hflow K p t r hr hwindow hN
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hgap hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) D :=
    { M := M, basepoint := p, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hbound D F hinterval hregular hflow p t r hr hwindow hN

/-- Both source conclusions in dimension one: curvature on the admitted
past and future cylinder, and ORIGINAL-reference entropy on the closed past
cylinder. One threshold controls the same flow, pole, radius and kernel. -/
theorem exists_large_cylinder_curvature_and_original_nash_threshold_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) :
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
            (∀ v ∈ Icc (t - (1-ε) * r ^ 2) (t + ε⁻¹ * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r),
                curvDerivNorm 0 (F.S.base.metric v) x ≤ ε * (r ^ 2)⁻¹) ∧
            (∀ v ∈ Icc (t - (1-ε) * r ^ 2) t ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r),
                -ε ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) v x) := by
  obtain ⟨δc, hδc, hcurvature⟩ :=
    exists_large_cylinder_entropy_threshold.{u, uE} (E := E) ε hε
  obtain ⟨δN, hδN, hentropy⟩ :=
    exists_original_nash_threshold_of_finrank_eq_one.{u, uE} (E := E) hdim ε hε hεone
  refine ⟨min δc δN, lt_min hδc hδN, ?_⟩
  intro D F _ _ hinterval hregular hflow K p t r hr hwindow hN
  exact ⟨hcurvature D F hinterval hregular hflow p t r hr hwindow
      ((neg_le_neg (min_le_left δc δN)).trans hN),
    hentropy D F hinterval hregular hflow p t r hr hwindow
      ((neg_le_neg (min_le_right δc δN)).trans hN)⟩

/-- Both dimension-one physical source conclusions with a threshold chosen
before every raw canonical-model manifold and its original Ricci flow. -/
theorem exists_canonical_large_cylinder_curvature_and_original_nash_threshold_dimension_one
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
      ⟨by norm_num⟩
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (M := M) D)
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier),
          let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -δ ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t p →
            (∀ v ∈ Icc (t - (1-ε) * r ^ 2) (t + ε⁻¹ * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (ε⁻¹ * r),
                curvDerivNorm 0 (S.base.metric v) x ≤ ε * (r ^ 2)⁻¹) ∧
            (∀ v ∈ Icc (t - (1-ε) * r ^ 2) t ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (ε⁻¹ * r),
                -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) v x) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨by norm_num⟩
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_large_cylinder_curvature_and_original_nash_threshold_of_finrank_eq_one.{u, 0}
      (E := EuclideanSpace ℝ (Fin 1)) (by norm_num) ε hε hεone
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hregular hflow K p t r hr hwindow hN
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hgap hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) D :=
    { M := M, basepoint := p, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hbound D F hinterval hregular hflow p t r hr hwindow hN

end RicciFlow.Bamler.Regularity
