/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.ContinuousLargeCylinderThreshold
import RicciFlow.Bamler.Regularity.OriginalScalarNashThreshold
import RicciFlow.Bamler.Regularity.OriginalPreterminalThreshold
import RicciFlow.Bamler.Regularity.OriginalNashScaling

/-!
# Continuous thresholds for the approved corrected entropy variants

The two explicitly approved corrected editions of Bamler I Theorem10.3 have
jointly continuous thresholds, chosen before all geometry. Each threshold gives
both the unchanged curvature conclusion and the corresponding original-reference
entropy conclusion: either an original-slice scalar lower bound and a closed
terminal face, or a fixed positive terminal buffer without a scalar assumption.
The actual full original kernel, source volume and physical scale are unchanged.
These are corrected-edition results, not exact original-source entropy closure.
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

private def scalarEntropyAdmissible (ε Λ d : ℝ) : Prop :=
  ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
    [CompactSpace F.M] [ConnectedSpace F.M] (hinterval : OrdConnected D.carrier)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
    let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
    ∀ (p : F.M) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ D.carrier →
      (∀ y, -Λ * (r^2)⁻¹ ≤ metricScalarAt (F.S.base.metric (t-r^2)) y) →
      -d ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p →
      ∀ v ∈ Icc (t-(1-ε)*r^2) t ∩ D.carrier,
        ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹*r),
          -ε ≤ pointedNashEntropy F.S.base.metric K (t-r^2) v x

private theorem continuous_scalar_entropy_selection :
    ∃ d : C((Ioi (0 : ℝ)) × ℝ, ℝ),
      ∀ p, d p ∈ Ioo 0 1 ∧
        scalarEntropyAdmissible.{u, uE} (E := E) (min (p.1 : ℝ) 1) (max p.2 0) (d p) := by
  let P := fun ε Y d => scalarEntropyAdmissible.{u, uE} (E := E) (min ε 1) (max Y 0) d
  have hfeasible : ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ,
      ∃ d : ℝ, d ∈ Ioc 0 1 ∧ P ε Y d := by
    intro ε hε Y
    obtain ⟨d, hd, hb⟩ := exists_original_nash_threshold_of_scalar_lower_bound.{u, uE}
      (E := E) (max Y 0) (min ε 1) (le_max_right _ _) (lt_min hε zero_lt_one)
      (min_le_right _ _)
    refine ⟨min d 1, ⟨lt_min hd zero_lt_one, min_le_right _ _⟩, ?_⟩
    intro D F _ _ hinterval hflow K p t r hr hw hscalar hN
    exact hb D F hinterval hflow p t r hr hw hscalar
      ((neg_le_neg (min_le_left d 1)).trans hN)
  have hscale : ∀ {ε Y d d' : ℝ}, 0 < ε → d ∈ Ioc 0 1 →
      0 < d' → d' ≤ d → P ε Y d → P ε Y d' := by
    intro ε Y d d' _ _ _ hdd hP D F _ _ hinterval hflow K p t r hr hw hscalar hN
    exact hP D F hinterval hflow p t r hr hw hscalar ((neg_le_neg hdd).trans hN)
  have herror : ∀ {ε ε' Y d : ℝ}, 0 < ε → ε ≤ ε' →
      d ∈ Ioc 0 1 → P ε Y d → P ε' Y d := by
    intro ε ε' Y d hε he _ hP D F _ _ hinterval hflow K p t r hr hw hscalar hN v hv x hx
    have hec : min ε 1 ≤ min ε' 1 := min_le_min_right 1 he
    have hi := inv_anti₀ (lt_min hε zero_lt_one) hec
    have htime : v ∈ Icc (t-(1-min ε 1)*r^2) t ∩ D.carrier := by
      refine ⟨⟨?_, hv.1.2⟩, hv.2⟩
      have hh := mul_le_mul_of_nonneg_right hec (sq_nonneg r)
      nlinarith only [hv.1.1, hh]
    have hball := riemannianClosedBallOf_mono (F.S.base.metric t) p
      (mul_le_mul_of_nonneg_right hi hr.le) hx
    exact (neg_le_neg hec).trans
      (hP D F hinterval hflow p t r hr hw hscalar hN v htime x hball)
  have hbound : ∀ {ε Y Y' d : ℝ}, 0 < ε → Y' ≤ Y →
      d ∈ Ioc 0 1 → P ε Y d → P ε Y' d := by
    intro ε Y Y' d _ hYY _ hP D F _ _ hinterval hflow K p t r hr hw hscalar hN
    apply hP D F hinterval hflow p t r hr hw _ hN
    intro y
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (max_le_max_right 0 hYY))
      (inv_nonneg.mpr (sq_nonneg r))).trans (hscalar y)
  exact exists_continuous_admissible_scale P hfeasible (@hscale) (@herror) (@hbound)

private def bufferedEntropyAdmissible (a d : ℝ) : Prop :=
  ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
    [CompactSpace F.M] [ConnectedSpace F.M] (hinterval : OrdConnected D.carrier),
    interior D.carrier ⊆ D.regular →
    ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
      let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
      ∀ (p : F.M) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ D.carrier →
        -d ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p →
        ∀ v ∈ Icc (t-(1-a)*r^2) (t-a*r^2) ∩ D.carrier,
          ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (a⁻¹*r),
            -a ≤ pointedNashEntropy F.S.base.metric K (t-r^2) v x

private theorem buffered_entropy_feasible {a : ℝ} (ha : 0 < a) (ha3 : a ≤ 1 / 3) :
    ∃ d : ℝ, 0 < d ∧ bufferedEntropyAdmissible.{u, uE} (E := E) a d := by
  by_cases hdim : Module.finrank ℝ E = 1
  · obtain ⟨d, hd, hb⟩ := exists_original_nash_threshold_of_finrank_eq_one.{u, uE}
      (E := E) hdim a ha (by linarith)
    refine ⟨d, hd, ?_⟩
    intro D F _ _ hinterval hregular hflow K p t r hr hw hN v hv x hx
    apply hb D F hinterval hregular hflow p t r hr hw hN v _ x hx
    refine ⟨⟨hv.1.1, ?_⟩, hv.2⟩
    have hh := mul_nonneg ha.le (sq_nonneg r)
    linarith only [hv.1.2, hh]
  · have hn : 2 ≤ Module.finrank ℝ E := by
      have hz := NeZero.ne (Module.finrank ℝ E)
      omega
    obtain ⟨d, hd, hb⟩ := exists_original_preterminal_nash_threshold.{u, uE}
      (E := E) hn a⁻¹ a (1-a) a (inv_nonneg.mpr ha.le) ha
      (by linarith) (by linarith) ha
    refine ⟨d, hd, ?_⟩
    intro D F _ _ hinterval _ hflow K p t r hr hw hN
    simpa only [sub_sub_cancel] using hb D F hinterval hflow p t r hr hw hN

private theorem continuous_buffered_entropy_selection :
    ∃ d : C(Ioi (0 : ℝ), ℝ), ∀ ε, d ε ∈ Ioo 0 1 ∧
      bufferedEntropyAdmissible.{u, uE} (E := E) (min (ε : ℝ) (1 / 3)) (d ε) := by
  let P := fun ε (_ : ℝ) d => bufferedEntropyAdmissible.{u, uE} (E := E) (min ε (1 / 3)) d
  have hfeasible : ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ,
      ∃ d : ℝ, d ∈ Ioc 0 1 ∧ P ε Y d := by
    intro ε hε Y
    obtain ⟨d, hd, hb⟩ := buffered_entropy_feasible.{u, uE} (E := E)
      (lt_min hε (by norm_num : (0 : ℝ) < 1 / 3)) (min_le_right _ _)
    refine ⟨min d 1, ⟨lt_min hd zero_lt_one, min_le_right _ _⟩, ?_⟩
    intro D F _ _ hinterval hregular hflow K p t r hr hw hN
    exact hb D F hinterval hregular hflow p t r hr hw
      ((neg_le_neg (min_le_left d 1)).trans hN)
  have hscale : ∀ {ε Y d d' : ℝ}, 0 < ε → d ∈ Ioc 0 1 →
      0 < d' → d' ≤ d → P ε Y d → P ε Y d' := by
    intro ε Y d d' _ _ _ hdd hP D F _ _ hinterval hregular hflow K p t r hr hw hN
    exact hP D F hinterval hregular hflow p t r hr hw ((neg_le_neg hdd).trans hN)
  have herror : ∀ {ε ε' Y d : ℝ}, 0 < ε → ε ≤ ε' →
      d ∈ Ioc 0 1 → P ε Y d → P ε' Y d := by
    intro ε ε' Y d hε he _ hP D F _ _ hinterval hregular hflow K p t r hr hw hN
      v hv x hx
    have hec : min ε (1 / 3) ≤ min ε' (1 / 3) := min_le_min_right _ he
    have hi := inv_anti₀ (lt_min hε (by norm_num : (0 : ℝ) < 1 / 3)) hec
    have htime : v ∈ Icc (t-(1-min ε (1 / 3))*r^2) (t-min ε (1 / 3)*r^2) ∩ D.carrier := by
      have hh := mul_le_mul_of_nonneg_right hec (sq_nonneg r)
      refine ⟨⟨?_, ?_⟩, hv.2⟩
      · nlinarith only [hv.1.1, hh]
      · linarith only [hv.1.2, hh]
    have hball := riemannianClosedBallOf_mono (F.S.base.metric t) p
      (mul_le_mul_of_nonneg_right hi hr.le) hx
    exact (neg_le_neg hec).trans
      (hP D F hinterval hregular hflow p t r hr hw hN v htime x hball)
  have hbound : ∀ {ε Y Y' d : ℝ}, 0 < ε → Y' ≤ Y →
      d ∈ Ioc 0 1 → P ε Y d → P ε Y' d := by
    intro ε Y Y' d _ _ _ hP
    exact hP
  obtain ⟨d, hd⟩ := exists_continuous_admissible_scale P hfeasible (@hscale) (@herror) (@hbound)
  exact ⟨⟨fun ε => d (ε, 0), d.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun ε => hd (ε, 0)⟩

/-- Approved variant A: one threshold, jointly continuous in positive error
and nonnegative original scalar severity, gives both curvature and original-
reference entropy. Error one includes the entire terminal spatial ball. -/
theorem exists_continuous_curvature_and_original_nash_threshold_of_scalar_lower_bound :
    ∃ δ : C((Ioi (0 : ℝ)) × (Ici (0 : ℝ)), Ioo (0 : ℝ) 1),
      ∀ (ε : Ioi (0 : ℝ)) (Λ : Ici (0 : ℝ)), (ε : ℝ) ≤ 1 →
        ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
          [CompactSpace F.M] [ConnectedSpace F.M] (hinterval : OrdConnected D.carrier),
          interior D.carrier ⊆ D.regular →
          ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
            let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
            ∀ (p : F.M) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ D.carrier →
              (∀ y, -(Λ : ℝ) * (r^2)⁻¹ ≤ metricScalarAt (F.S.base.metric (t-r^2)) y) →
              -(δ (ε, Λ) : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p →
              (∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) (t+(ε : ℝ)⁻¹*r^2) ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  curvDerivNorm 0 (F.S.base.metric v) x ≤ (ε : ℝ)*(r^2)⁻¹) ∧
              ∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) t ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  -(ε : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) v x := by
  obtain ⟨dN, hdN⟩ := continuous_scalar_entropy_selection.{u, uE} (E := E)
  obtain ⟨dR, hdR⟩ := exists_continuous_large_cylinder_entropy_threshold.{u, uE} (E := E)
  let f : C((Ioi (0 : ℝ)) × (Ici (0 : ℝ)), ℝ) :=
    ⟨fun p => min (dN (p.1, (p.2 : ℝ))) (dR p.1 : ℝ),
      (dN.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).min
        (continuous_subtype_val.comp (dR.continuous.comp continuous_fst))⟩
  have hf (p : (Ioi (0 : ℝ)) × (Ici (0 : ℝ))) : f p ∈ Ioo 0 1 :=
    ⟨lt_min (hdN (p.1, (p.2 : ℝ))).1.1 (dR p.1).property.1,
      (min_le_right _ _).trans_lt (dR p.1).property.2⟩
  refine ⟨⟨fun p => ⟨f p, hf p⟩, f.continuous.subtype_mk _⟩, ?_⟩
  intro ε Λ hεone D F _ _ hinterval hregular hflow K p t r hr hw hscalar hN
  have hNR : -(dR ε : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p :=
    (neg_le_neg (min_le_right _ _)).trans hN
  have hNN : -dN (ε, (Λ : ℝ)) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p :=
    (neg_le_neg (min_le_left _ _)).trans hN
  refine ⟨hdR ε D F hinterval hregular hflow p t r hr hw hNR, ?_⟩
  have hh := (hdN (ε, (Λ : ℝ))).2
  simp only [min_eq_left hεone, max_eq_left (show (0 : ℝ) ≤ Λ from Λ.property)] at hh
  exact hh D F hinterval hflow p t r hr hw hscalar hNN

/-- Approved variant B: one threshold continuous in both positive error and
terminal buffer gives unchanged curvature and buffered original-reference
entropy. The permitted endpoint `κ=1-ε` is a genuine singleton window. -/
theorem exists_continuous_curvature_and_original_preterminal_nash_threshold :
    ∃ δ : C((Ioi (0 : ℝ)) × (Ioi (0 : ℝ)), Ioo (0 : ℝ) 1),
      ∀ (ε κ : Ioi (0 : ℝ)), (ε : ℝ) < 1 → (κ : ℝ) ≤ 1-(ε : ℝ) →
        ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
          [CompactSpace F.M] [ConnectedSpace F.M] (hinterval : OrdConnected D.carrier),
          interior D.carrier ⊆ D.regular →
          ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
            let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
            ∀ (p : F.M) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ D.carrier →
              -(δ (ε, κ) : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p →
              (∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) (t+(ε : ℝ)⁻¹*r^2) ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  curvDerivNorm 0 (F.S.base.metric v) x ≤ (ε : ℝ)*(r^2)⁻¹) ∧
              ∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) (t-(κ : ℝ)*r^2) ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  -(ε : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) v x := by
  obtain ⟨dN, hdN⟩ := continuous_buffered_entropy_selection.{u, uE} (E := E)
  obtain ⟨dR, hdR⟩ := exists_continuous_large_cylinder_entropy_threshold.{u, uE} (E := E)
  let η : C((Ioi (0 : ℝ)) × (Ioi (0 : ℝ)), Ioi (0 : ℝ)) :=
    ⟨fun p => ⟨min (p.1 : ℝ) (min (p.2 : ℝ) (1 / 3)),
      lt_min p.1.property (lt_min p.2.property (by norm_num : (0 : ℝ) < 1 / 3))⟩,
      ((continuous_subtype_val.comp continuous_fst).min
        ((continuous_subtype_val.comp continuous_snd).min continuous_const)).subtype_mk _⟩
  let f : C((Ioi (0 : ℝ)) × (Ioi (0 : ℝ)), ℝ) :=
    ⟨fun p => min (dN (η p)) (dR p.1 : ℝ),
      (dN.continuous.comp η.continuous).min
        (continuous_subtype_val.comp (dR.continuous.comp continuous_fst))⟩
  have hf (p : (Ioi (0 : ℝ)) × (Ioi (0 : ℝ))) : f p ∈ Ioo 0 1 :=
    ⟨lt_min (hdN (η p)).1.1 (dR p.1).property.1,
      (min_le_right _ _).trans_lt (dR p.1).property.2⟩
  refine ⟨⟨fun p => ⟨f p, hf p⟩, f.continuous.subtype_mk _⟩, ?_⟩
  intro ε κ _ _ D F _ _ hinterval hregular hflow K p t r hr hw hN
  have hNR : -(dR ε : ℝ) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p :=
    (neg_le_neg (min_le_right _ _)).trans hN
  have hNN : -dN (η (ε, κ)) ≤ pointedNashEntropy F.S.base.metric K (t-r^2) t p :=
    (neg_le_neg (min_le_left _ _)).trans hN
  refine ⟨hdR ε D F hinterval hregular hflow p t r hr hw hNR, ?_⟩
  have hηe : (η (ε, κ) : ℝ) ≤ ε := min_le_left _ _
  have hηk : (η (ε, κ) : ℝ) ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : (η (ε, κ) : ℝ) ≤ 1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hh := (hdN (η (ε, κ))).2
  rw [min_eq_left hη3] at hh
  intro v hv x hx
  have htime : v ∈ Icc (t-(1-(η (ε, κ) : ℝ))*r^2)
      (t-(η (ε, κ) : ℝ)*r^2) ∩ D.carrier := by
    refine ⟨⟨?_, ?_⟩, hv.2⟩
    · have he := mul_le_mul_of_nonneg_right hηe (sq_nonneg r)
      nlinarith only [hv.1.1, he]
    · have hk := mul_le_mul_of_nonneg_right hηk (sq_nonneg r)
      linarith only [hv.1.2, hk]
  have hball := riemannianClosedBallOf_mono (F.S.base.metric t) p
    (mul_le_mul_of_nonneg_right (inv_anti₀ (η (ε, κ)).property hηe) hr.le) hx
  exact (neg_le_neg hηe).trans
    (hh D F hinterval hregular hflow p t r hr hw hNN v htime x hball)

/-- The dimensional raw-source version of approved variant A. Actual Ricci
geometry produces the solution certificate; the same continuous threshold
precedes all original domains, scalar-controlled geometries and scales. -/
theorem exists_canonical_continuous_curvature_and_original_nash_threshold_of_scalar_lower_bound
    (n : ℕ) (hn : 0 < n) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
    ∃ δ : C((Ioi (0 : ℝ)) × (Ici (0 : ℝ)), Ioo (0 : ℝ) 1),
      ∀ (ε : Ioi (0 : ℝ)) (Λ : Ici (0 : ℝ)), (ε : ℝ) ≤ 1 →
        ∀ (M : Type u) [TopologicalSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
          [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
          [T2Space M] [CompactSpace M] [ConnectedSpace M]
          (D : RealTimeInterval)
          (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D)
          (hinterval : OrdConnected D.carrier),
          ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier),
            let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
            ∀ (p : M) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ D.carrier →
              (∀ y, -(Λ : ℝ) * (r^2)⁻¹ ≤ metricScalarAt (S.base.metric (t-r^2)) y) →
              -(δ (ε, Λ) : ℝ) ≤ pointedNashEntropy S.base.metric K (t-r^2) t p →
              (∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) (t+(ε : ℝ)⁻¹*r^2) ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  curvDerivNorm 0 (S.base.metric v) x ≤ (ε : ℝ)*(r^2)⁻¹) ∧
              ∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) t ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  -(ε : ℝ) ≤ pointedNashEntropy S.base.metric K (t-r^2) v x := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨δ, hδ⟩ :=
    exists_continuous_curvature_and_original_nash_threshold_of_scalar_lower_bound.{u, 0}
    (E := EuclideanSpace ℝ (Fin n))
  refine ⟨δ, ?_⟩
  intro ε Λ he M _ _ _ _ _ _ D S hinterval hflow K p t r hr hw hscalar hN
  have hgap : t-r^2 < t := by nlinarith [sq_pos_of_pos hr]
  let D' : RealTimeInterval :=
    { carrier := D.carrier, regular := interior D.carrier, initial := D.initial,
      initial_mem := D.initial_mem, regular_subset := interior_subset,
      regular_isOpen := isOpen_interior,
      regular_mem_nhds := fun h => mem_interior_iff_mem_nhds.mp h }
  let S' : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D' :=
    { base.metric := S.base.metric }
  have hS : IsSolutionOn S' := hflow.isSolutionOn_of_ordConnected (S := S') hinterval hgap hw
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D' :=
    { M := M, basepoint := p, S := S', isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hδ ε Λ he D' F hinterval (fun _ h => h) hflow p t r hr hw hscalar hN

/-- The dimensional raw-source version of approved variant B, with positive
dimensions including one and both closed buffered time faces. No scalar bound
is supplied, and the same threshold also gives the unchanged curvature bound. -/
theorem exists_canonical_continuous_curvature_and_original_preterminal_nash_threshold
    (n : ℕ) (hn : 0 < n) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
    ∃ δ : C((Ioi (0 : ℝ)) × (Ioi (0 : ℝ)), Ioo (0 : ℝ) 1),
      ∀ (ε κ : Ioi (0 : ℝ)), (ε : ℝ) < 1 → (κ : ℝ) ≤ 1-(ε : ℝ) →
        ∀ (M : Type u) [TopologicalSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
          [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
          [T2Space M] [CompactSpace M] [ConnectedSpace M]
          (D : RealTimeInterval)
          (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D)
          (hinterval : OrdConnected D.carrier),
          ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier),
            let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
            ∀ (p : M) (t r : ℝ), 0 < r → Icc (t-r^2) t ⊆ D.carrier →
              -(δ (ε, κ) : ℝ) ≤ pointedNashEntropy S.base.metric K (t-r^2) t p →
              (∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) (t+(ε : ℝ)⁻¹*r^2) ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  curvDerivNorm 0 (S.base.metric v) x ≤ (ε : ℝ)*(r^2)⁻¹) ∧
              ∀ v ∈ Icc (t-(1-(ε : ℝ))*r^2) (t-(κ : ℝ)*r^2) ∩ D.carrier,
                ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p ((ε : ℝ)⁻¹*r),
                  -(ε : ℝ) ≤ pointedNashEntropy S.base.metric K (t-r^2) v x := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨δ, hδ⟩ := exists_continuous_curvature_and_original_preterminal_nash_threshold.{u, 0}
    (E := EuclideanSpace ℝ (Fin n))
  refine ⟨δ, ?_⟩
  intro ε κ he hk M _ _ _ _ _ _ D S hinterval hflow K p t r hr hw hN
  have hgap : t-r^2 < t := by nlinarith [sq_pos_of_pos hr]
  let D' : RealTimeInterval :=
    { carrier := D.carrier, regular := interior D.carrier, initial := D.initial,
      initial_mem := D.initial_mem, regular_subset := interior_subset,
      regular_isOpen := isOpen_interior,
      regular_mem_nhds := fun h => mem_interior_iff_mem_nhds.mp h }
  let S' : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D' :=
    { base.metric := S.base.metric }
  have hS : IsSolutionOn S' := hflow.isSolutionOn_of_ordConnected (S := S') hinterval hgap hw
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D' :=
    { M := M, basepoint := p, S := S', isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hδ ε κ he hk D' F hinterval (fun _ h => h) hflow p t r hr hw hN

end RicciFlow.Bamler.Regularity
