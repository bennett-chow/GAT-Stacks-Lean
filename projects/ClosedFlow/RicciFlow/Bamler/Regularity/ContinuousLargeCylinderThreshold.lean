/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyLargeCylinderScaling
import RicciFlow.Topology.Order.ContinuousAdmissibleScale

/-!
# Continuous large-cylinder curvature thresholds

The physical curvature conclusion of Bamler I Theorem 10.3 has a threshold
continuous in its positive error parameter, as required by the source's
Section 2 constant convention. The threshold takes values strictly between
zero and one and is chosen before every original geometry and physical scale.
The same full original kernel and reference `t-r²` are retained. This supplies
no spatial entropy conclusion. Above error one, the literal interval retains
the convention of the accepted physical theorem, without extending `P` notation.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- One continuous small threshold works at every positive error and every
physical scale, with the actual original kernel and both admitted closed time
faces. The fixed-model constant precedes all geometry. -/
theorem exists_continuous_large_cylinder_entropy_threshold :
    ∃ δ : C(Ioi (0 : ℝ), Ioo (0 : ℝ) 1),
      ∀ (ε : Ioi (0 : ℝ)) (D : RealTimeInterval)
        (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        interior D.carrier ⊆ D.regular →
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : F.M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -(δ ε : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1 - (ε : ℝ)) * r ^ 2) (t + (ε : ℝ)⁻¹ * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p ((ε : ℝ)⁻¹ * r),
                curvDerivNorm 0 (F.S.base.metric v) x ≤ (ε : ℝ) * (r ^ 2)⁻¹ := by
  let P : ℝ → ℝ → ℝ → Prop := fun ε _ d =>
    ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
      [CompactSpace F.M] [ConnectedSpace F.M]
      (hinterval : OrdConnected D.carrier),
      interior D.carrier ⊆ D.regular →
      ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
        let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
        ∀ (p : F.M) (t r : ℝ), 0 < r →
          Icc (t - r ^ 2) t ⊆ D.carrier →
          -d ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p →
          ∀ v ∈ Icc (t - (1 - ε) * r ^ 2) (t + ε⁻¹ * r ^ 2) ∩ D.carrier,
            ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r),
              curvDerivNorm 0 (F.S.base.metric v) x ≤ ε * (r ^ 2)⁻¹
  have hfeasible : ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ,
      ∃ d : ℝ, d ∈ Ioc 0 1 ∧ P ε Y d := by
    intro ε hε Y
    obtain ⟨d, hd, hP⟩ := exists_large_cylinder_entropy_threshold.{u, uE} (E := E) ε hε
    refine ⟨min d 1, ⟨lt_min hd zero_lt_one, min_le_right _ _⟩, ?_⟩
    intro D F _ _ hinterval hregular hflow K p t r hr hwindow hN
    exact hP D F hinterval hregular hflow p t r hr hwindow
      ((neg_le_neg (min_le_left d 1)).trans hN)
  have hscale : ∀ {ε Y d d' : ℝ}, 0 < ε → d ∈ Ioc 0 1 →
      0 < d' → d' ≤ d → P ε Y d → P ε Y d' := by
    intro ε Y d d' _ _ _ hdd hP D F _ _ hinterval hregular hflow K p t r hr hwindow hN
    exact hP D F hinterval hregular hflow p t r hr hwindow ((neg_le_neg hdd).trans hN)
  have herror : ∀ {ε ε' Y d : ℝ}, 0 < ε → ε ≤ ε' →
      d ∈ Ioc 0 1 → P ε Y d → P ε' Y d := by
    intro ε ε' Y d hε he _ hP D F _ _ hinterval hregular hflow K p t r hr hwindow hN
      v hv x hx
    have hi : ε'⁻¹ ≤ ε⁻¹ := inv_anti₀ hε he
    have htime : v ∈ Icc (t - (1 - ε) * r ^ 2) (t + ε⁻¹ * r ^ 2) ∩ D.carrier := by
      refine ⟨⟨?_, ?_⟩, hv.2⟩
      · have hh := mul_le_mul_of_nonneg_right he (sq_nonneg r)
        nlinarith only [hv.1.1, hh]
      · have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
        linarith only [hv.1.2, hh]
    have hball := riemannianClosedBallOf_mono (F.S.base.metric t) p
      (mul_le_mul_of_nonneg_right hi hr.le) hx
    exact (hP D F hinterval hregular hflow p t r hr hwindow hN v htime x hball).trans
      (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (sq_nonneg r)))
  have hbound : ∀ {ε Y Y' d : ℝ}, 0 < ε → Y' ≤ Y →
      d ∈ Ioc 0 1 → P ε Y d → P ε Y' d := by
    intro ε Y Y' d _ _ _ hP
    exact hP
  obtain ⟨d, hd⟩ := exists_continuous_admissible_scale P hfeasible (@hscale) (@herror) (@hbound)
  let δ : C(Ioi (0 : ℝ), ℝ) :=
    ⟨fun ε => d (ε, 0), d.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨⟨fun ε => ⟨δ ε, (hd (ε, 0)).1⟩, δ.continuous.subtype_mk _⟩, ?_⟩
  intro ε
  exact (hd (ε, 0)).2

/-- A continuous dimensional threshold for raw compact connected sources in
canonical Euclidean models. The actual solution predicate and full-domain
kernel come from the source Ricci-flow geometry. -/
theorem exists_canonical_continuous_large_cylinder_entropy_threshold (n : ℕ) (hn : 0 < n) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
    ∃ δ : C(Ioi (0 : ℝ), Ioo (0 : ℝ) 1),
      ∀ (ε : Ioi (0 : ℝ)) (M : Type u) [TopologicalSpace M]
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
            -(δ ε : ℝ) ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1 - (ε : ℝ)) * r ^ 2) (t + (ε : ℝ)⁻¹ * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p ((ε : ℝ)⁻¹ * r),
                curvDerivNorm 0 (S.base.metric v) x ≤ (ε : ℝ) * (r ^ 2)⁻¹ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨δ, hδ⟩ := exists_continuous_large_cylinder_entropy_threshold.{u, 0}
    (E := EuclideanSpace ℝ (Fin n))
  refine ⟨δ, ?_⟩
  intro ε M _ _ _ _ _ _ D S hinterval hregular hflow K p t r hr hwindow hN
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hgap hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M, basepoint := p, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hδ ε D F hinterval hregular hflow p t r hr hwindow hN

end RicciFlow.Bamler.Regularity
