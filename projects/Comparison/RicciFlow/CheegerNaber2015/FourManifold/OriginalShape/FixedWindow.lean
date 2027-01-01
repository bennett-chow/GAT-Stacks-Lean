/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.Slice
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.TwoBall
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowModel.Tolerance

/-! The analytic and boundary conclusions of Theorem 8.78 on its printed unit-scale window. -/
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

/-- Under the unit-scale pinching and Ricci hypotheses of Theorem 8.78 there is a compact
original smooth sublevel. Its outward shape, area and absolute first curvature moment have
simultaneous uniform bounds. Its frontier is the original marked spherical space form. -/
theorem exists_measured_boundary_of_fixed_window {v : ℝ} (hv : 0 < v) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} V₄ 3)) (C D : ℝ≥0∞),
      C ≠ ⊤ ∧ D ≠ ⊤ ∧ (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * v ≤ euclideanUnitBallVolume 4) ∧
      ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
        [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      |logVolumeRatio g δ p 4 - logVolumeRatio g δ p (1 / 4)| < δ₀ →
      ∃ Q ∈ models, ∃ (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (u : M → ℝ)
        (r : positiveRadius), r.val ∈ Ico (23 / 16 : ℝ) (25 / 16) ∧
        IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 (1 / 64) e ∧
        IsBoundaryRadius Q g p e u ∧ HasControlledBoundarySlice Q g e r C ∧
        HasMeasuredQuotientSlice Q g e r D ∧
        (∀ y, u y = r.val → ∀ v w : TangentSpace (𝓡 4) y, g.inner y v v = 1 →
          g.inner y w w = 1 → mfderiv (𝓡 4) 𝓘(ℝ) u y w = 0 →
          |levelSecondForm g u y v w| ≤ 104) ∧
        riemannianBallOf g p 1 ⊆ {z | u z < r.val} ∧
        closure {z | u z < r.val} = {z | u z ≤ r.val} ∧
        {z | u z ≤ r.val} ⊆ riemannianBallOf g p 2 ∧ IsCompact {z | u z ≤ r.val} ∧
        frontier {z | u z < r.val} = range (fun q : Q.Q => e (r,q)) := by
  classical
  obtain ⟨models,horder,H⟩ := exists_finite_round_shell_models_of_fixed_window hv
  let N := models.sup (fun Q => Nat.card Q.Γ) + 1
  obtain ⟨C,hC,HC⟩ := exists_controlled_boundary_slice_of_marked_shell N (Nat.succ_pos _)
  obtain ⟨K,hK,HK⟩ := exists_two_ball_curvature_moment hv
  obtain ⟨t,ht,_,Ht⟩ := H (a := 1/2) (u := 2) (ε := 1/64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨models,C,C*(1+K),hC,ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨by simp,hK⟩),
    horder,min t (1/4),lt_min ht (by norm_num),?_⟩
  intro δ hδ hδt M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hpin
  have hδ' : δ ≤ t := hδt.trans (min_le_left ..)
  have hv' : ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) :=
    ENNReal.ofReal_le_of_le_toReal hvol
  obtain ⟨Q,hQ,_,⟨e,he⟩,_,_⟩ := Ht M g hg p δ hδ.le hδ' hRic hv' (hpin.le.trans (min_le_left ..))
  have hN : Nat.card Q.Γ ≤ N := (Finset.le_sup (f := fun Q => Nat.card Q.Γ) hQ).trans
    (Nat.le_succ _)
  obtain ⟨r,hr,hS⟩ := HC M Q g p e (1/64) he le_rfl hN
  obtain ⟨u,hu⟩ := he.toIsMarkedRoundShellApproximation.exists_boundary_radius le_rfl
  have hK' := HK M g hg p (fun z => by linarith [hRic z,hδt.trans (min_le_right ..)]) hvol
  obtain ⟨_,hin,hout,hfr,_,_⟩ := hu.domain ⟨hr.1,hr.2.le⟩ he.source
  have hr' : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hreg (z : M) (hz : u z = r.val) : ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt
      (𝓡 4) u z := by
    obtain ⟨w,hw⟩ := hu.exists_unit_derivative he.source z (hz ▸ hr')
    intro h
    change mfderiv (𝓡 4) 𝓘(ℝ) u z = 0 at h
    rw [h] at hw
    exact zero_ne_one (show (0:ℝ) = 1 from hw)
  have hcl := DifferentialGeometry.Topology.Morse.closure_lt_sublevel_eq_sublevel
    u r.val hu.smooth hreg
  exact ⟨Q,hQ,e,u,r,hr,he,hu,hS,measuredQuotientSlice_of_two_ball_bound he le_rfl hr hS hK',
    hS.original_second_form hu he ⟨hr.1,hr.2.le⟩,hin,hcl,hcl ▸ hout,
    hu.isCompact_sublevel hg (by linarith [hr.2]),hfr⟩

end DifferentialGeometry.FourManifold
