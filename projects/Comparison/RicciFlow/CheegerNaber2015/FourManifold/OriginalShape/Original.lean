/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.Slice

/-! The native boundary shape bound and curvature moment on the same original domain. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Geometry.Curvature
  Integral.Measure Tensor0SBundle
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩

/-- There is an original compact smooth sublevel with controlled boundary shape, area and
ambient first curvature moment on each sufficiently pinched small scale. -/
theorem exists_domains_with_bounded_second_form {v : ℝ} (hv : 0 < v) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} V₄ 3)) (C D : ℝ≥0∞),
      C ≠ ⊤ ∧ D ≠ ⊤ ∧ (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤
        euclideanUnitBallVolume 4) ∧ ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ (s : ℝ) (hs : 0 < s), s ≤ t →
      logVolumeRatio g 1 x (L*s) - logVolumeRatio g 1 x (s/L) ≤ η →
      let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
      ∃ Q ∈ models, ∃ (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (u : M → ℝ)
        (r : positiveRadius), r.val ∈ Ico (23 / 16 : ℝ) (25 / 16) ∧
        IsMarkedC1RoundShellApproximation Q G x (1 / 2) 2 (1 / 64) e ∧
        IsBoundaryRadius Q G x e u ∧ HasControlledBoundarySlice Q G e r C ∧
        HasMeasuredQuotientSlice Q G e r D ∧
        (∀ y, u y = r.val → ∀ v w : TangentSpace (𝓡 4) y, G.inner y v v = 1 →
          G.inner y w w = 1 → mfderiv (𝓡 4) 𝓘(ℝ) u y w = 0 →
          |levelSecondForm G u y v w| ≤ 104) ∧
        riemannianBallOf G x 1 ⊆ {z | u z < r.val} ∧
        {z | u z ≤ r.val} ⊆ riemannianBallOf G x 2 ∧ IsCompact {z | u z ≤ r.val} ∧
        frontier {z | u z < r.val} = range (fun q : Q.Q => e (r,q)) := by
  obtain ⟨models,C,D,hC,hD,horder,L,η,t,hL,hη,ht,H⟩ :=
    exists_measured_domains_of_pinched_volume_window hv
  refine ⟨models,C,D,hC,hD,horder,L,η,t,hL,hη,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hp x hx s hs hst hpin
  obtain ⟨Q,hQ,e,u,r,hr,he,hu,hS,hm,hd⟩ := H M g hg hRic p hp x hx s hs hst hpin
  exact ⟨Q,hQ,e,u,r,hr,he,hu,hS,hm,hS.original_second_form hu he ⟨hr.1,hr.2.le⟩,hd⟩

end DifferentialGeometry.FourManifold
