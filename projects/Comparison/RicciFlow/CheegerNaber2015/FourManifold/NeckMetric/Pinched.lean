/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.OriginalCore
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Pinched

/-! A global scale-invariant C¹ metric bound on a single marked original dyadic neck. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure DifferentialGeometry.Geometry VolumeScales
  Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- Original curvature, noncollapse and a single broad-window volume drop suffice for
one smooth marked quotient neck with arbitrarily small scale-invariant C¹ error on the
entire lifted annulus, independently of the number of intervening dyadic scales. -/
theorem exists_C1_neck_on_pinched_dyadic_interval {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) :
    ∃ L η t w : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧ 0 < w ∧ 2 * w ≤ τ ∧ w ≤ 1 / 8 ∧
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
        (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞),
        let ρ := fun z : positiveRadius × Q.Q => z.1.val
        let d := fun y : M => (riemannianEDistOf g y q).toReal
        let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4 ∧
        P.source = ρ ⁻¹' Ioo ((1/2 - w) * dyadicRadius (α+N)) ((2+w) * dyadicRadius α) ∧
        d ⁻¹' Ioo ((1/2) * dyadicRadius (α+N)) (2 * dyadicRadius α) ⊆ P.target ∧
        P.target ⊆ d ⁻¹' Ioo ((1/2 - 2*w) * dyadicRadius (α+N)) ((2 + 2*w) * dyadicRadius α) ∧
        ∀ x : V, (1/2-w) * dyadicRadius (α+N) < ‖x‖ → ‖x‖ < (2+w) * dyadicRadius α →
          ‖G x - cartesianFlatMetric‖ + 2 * ‖x‖ * ‖fderiv ℝ G x‖ < τ := by
  obtain ⟨C,hC,hmet⟩ := exists_metric_bound_on_corrected_dyadic_cores
  let δ := min (τ/(16*C)) (1/1024)
  have hδ : 0 < δ := lt_min (div_pos hτ (by linarith)) (by norm_num)
  have hδ' : δ ≤ 1/1024 := min_le_right ..
  have hδ'' : δ ≤ 1/512 := by linarith
  have hτ' := (le_div_iff₀ (show 0 < 16*C by linarith)).mp
    (show δ ≤ τ/(16*C) from min_le_left ..)
  have hδC := mul_le_mul_of_nonneg_right hC hδ.le
  obtain ⟨models,horder,hfamily⟩ := exists_C1_shell_family_on_pinched_dyadic_interval hv
  obtain ⟨ε,hε,hεδ,hglue⟩ := exists_neck_of_original_dyadic_shells models hδ hδ''
  obtain ⟨L,η,t,hL,hη,ht,h⟩ := hfamily ε hε
  refine ⟨L,η,t,3*δ,hL,hη,ht,by linarith,by linarith,by linarith,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hvol q hq α N hα hpin
  obtain ⟨Q,e,hQ,he⟩ := h M g hg hRic p hvol q hq α N hα hpin
  obtain ⟨H,P,hs,hin,hout,hP⟩ := hglue M g q α N Q e hQ he
  have hM := hmet M g q α N Q e δ hδ.le hδ'' (fun i => (he i).mono hεδ) H
  refine ⟨Q 0,P,horder _ (hQ 0),by simpa using hs,by simpa using hin,?_,?_⟩
  · convert hout using 1
    ring_nf
  · intro x hx hx'
    obtain ⟨h₁,h₂⟩ := cartesian_metric_bound_on_glued_neck (Q 0) g α N
      (show 0 ≤ 3*δ by linarith) (by linarith) _ P hP hM x hx hx'
    have hn : 2+3*δ ≤ 3 := by linarith
    have hnn : 0 ≤ C*δ := mul_nonneg (by linarith) hδ.le
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hn hnn)
    linarith

end DifferentialGeometry.FourManifold
