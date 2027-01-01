/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.OriginalShells

/-! Genuine global smooth quotient necks between the ends of a broad volume pinching window. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry VolumeScales
  Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "X" Q => positiveRadius × RoundSphereQuotient.Q Q

/-- A single volume-drop bound across a broad finite dyadic window produces actual marked
smooth shell charts from one finite catalogue at every intervening scale. -/
theorem exists_C1_shell_family_on_pinched_dyadic_interval {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3),
      (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4) ∧
      ∀ ε : ℝ, 0 < ε → ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ q ∈ riemannianBallOf g p 1, ∀ α N : ℕ, dyadicRadius α ≤ t →
      logVolumeRatio g 1 q (L * dyadicRadius α) -
        logVolumeRatio g 1 q (dyadicRadius (α + N) / L) ≤ η →
      ∃ (Q : Fin (N + 1) → RoundSphereQuotient.{0, 0} V 3)
        (e : ∀ i, PartialDiffeomorph J (𝓡 4) (X (Q i)) M ∞),
        (∀ i, Q i ∈ models) ∧ ∀ i, IsMarkedC1RoundShellApproximation (Q i)
          (scaleMetric ((dyadicRadius (α + i))⁻¹ ^ 2)
            (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g) q (1/4) 3 ε (e i) := by
  obtain ⟨models,horder,H⟩ := exists_C1_roundShell_embeddings_of_pinched_volume_window hv
  refine ⟨models,horder,?_⟩
  intro ε hε
  obtain ⟨L,η,t,hL,hη,ht,h⟩ := H (1/4) 3 (by norm_num) (by norm_num) ε hε
  refine ⟨L,η,t,hL,hη,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvol q hq α N hα hpin
  have hL' := zero_lt_one.trans_le hL
  have hm := logVolumeRatio_monotoneOn g hg (δ := 1) zero_le_one
    (by simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic) q
  have hs (i : Fin (N+1)) := dyadicRadius_antitone (show α ≤ α+i by omega)
  have hstep (i : Fin (N+1)) := h M g hg hRic p hvol q hq _ (dyadicRadius_pos (α+i))
    ((hs i).trans hα) (show _ ≤ η by
      have h₁ := hm (mul_pos hL' (dyadicRadius_pos (α+i))) (mul_pos hL' (dyadicRadius_pos α))
        (mul_le_mul_of_nonneg_left (hs i) hL'.le)
      have h₂ := hm (div_pos (dyadicRadius_pos (α+N)) hL') (div_pos (dyadicRadius_pos (α+i)) hL')
        (div_le_div_of_nonneg_right (dyadicRadius_antitone (show α+i ≤ α+N by omega)) hL'.le)
      exact (sub_le_sub h₁ h₂).trans hpin)
  choose Q hQ e he using hstep
  exact ⟨Q,e,hQ,he⟩

/-- One smooth quotient neck captures the full original annulus and has a controlled
target enclosure, starting only from the curvature, noncollapse, and broad window
pinching of the original four-manifold. Its model group order is quantitatively bounded. -/
theorem exists_marked_neck_on_pinched_dyadic_interval {v : ℝ} (hv : 0 < v)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 512) :
    ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ q ∈ riemannianBallOf g p 1, ∀ α N : ℕ, dyadicRadius α ≤ t →
      logVolumeRatio g 1 q (L * dyadicRadius α) -
        logVolumeRatio g 1 q (dyadicRadius (α + N) / L) ≤ η →
      ∃ (Q : RoundSphereQuotient.{0, 0} V 3)
        (P : PartialDiffeomorph J (𝓡 4) (X Q) M ∞),
        let ρ := fun z : X Q => z.1.val
        let d := fun y : M => (riemannianEDistOf g y q).toReal
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4 ∧
        P.source = ρ ⁻¹' Ioo ((1/2 - 3*δ) * dyadicRadius (α+N)) ((2 + 3*δ) * dyadicRadius α) ∧
        d ⁻¹' Ioo ((1/2) * dyadicRadius (α+N)) (2 * dyadicRadius α) ⊆ P.target ∧
        P.target ⊆ d ⁻¹' Ioo ((1/2 - 6*δ) * dyadicRadius (α+N)) ((2 + 6*δ) * dyadicRadius α) := by
  obtain ⟨models,horder,hfamily⟩ := exists_C1_shell_family_on_pinched_dyadic_interval hv
  obtain ⟨ε,hε,_,hglue⟩ := exists_neck_of_original_dyadic_shells models hδ hδ'
  obtain ⟨L,η,t,hL,hη,ht,h⟩ := hfamily ε hε
  refine ⟨L,η,t,hL,hη,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvol q hq α N hα hpin
  obtain ⟨Q,e,hQ,he⟩ := h M g hg hRic p hvol q hq α N hα hpin
  obtain ⟨_,P,hs,hin,hout,_⟩ := hglue M g q α N Q e hQ he
  exact ⟨Q 0,P,horder _ (hQ 0),by simpa using hs,by simpa using hin,by simpa using hout⟩

end DifferentialGeometry.FourManifold
