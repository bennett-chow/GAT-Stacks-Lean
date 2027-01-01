/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.QuotientMoment
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.CompactManifold

/-! Original ball-enclosing smooth sublevels with a uniformly measured spherical boundary. -/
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

/-- A single finite intrinsic area-plus-curvature bound holds over the original quotient
boundaries in every noncollapsed four-manifold at sufficiently small broad-pinched scales.
The domains enclose the normalized unit ball and have compact closure inside the two-ball. -/
theorem exists_measured_domains_of_pinched_volume_window {v : ℝ} (hv : 0 < v) :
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
        riemannianBallOf G x 1 ⊆ {z | u z < r.val} ∧
        {z | u z ≤ r.val} ⊆ riemannianBallOf G x 2 ∧ IsCompact {z | u z ≤ r.val} ∧
        frontier {z | u z < r.val} = range (fun q : Q.Q => e (r,q)) := by
  classical
  obtain ⟨models,horder,H⟩ := exists_C1_roundShell_embeddings_of_pinched_volume_window hv
  let N := models.sup (fun Q => Nat.card Q.Γ) + 1
  obtain ⟨C,hC,HC⟩ := exists_controlled_boundary_slice_of_marked_shell N (Nat.succ_pos _)
  obtain ⟨K,hK,HK⟩ := exists_blowup_two_ball_lintegral_curvature_bound hv
  obtain ⟨L,η,t,hL,hη,ht,hφ⟩ := H (1/2) 2 (by norm_num) (by norm_num) (1/64) (by norm_num)
  refine ⟨models,C,C*(1+K),hC,ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨by simp,hK⟩),
    horder,L,η,min t (1/2),hL,hη,lt_min ht (by norm_num),?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hp x hx s hs hst hpin
  obtain ⟨Q,hQ,e,he⟩ := hφ M g hg hRic p hp x hx s hs (hst.trans (min_le_left ..)) hpin
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hN : Nat.card Q.Γ ≤ N := (Finset.le_sup (f := fun Q => Nat.card Q.Γ) hQ).trans
    (Nat.le_succ _)
  obtain ⟨r,hr,hS⟩ := HC M Q G x e (1/64) he le_rfl hN
  obtain ⟨u,hu⟩ := he.toIsMarkedRoundShellApproximation.exists_boundary_radius le_rfl
  have hK' := HK M g hg p hRic hp x (riemannianBallOf_mono g p (by norm_num) hx)
    s hs (hst.trans (min_le_right ..))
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
    hin,hcl ▸ hout,hu.isCompact_sublevel (hg.scaleMetric _ _) (by linarith [hr.2]),hfr⟩

end DifferentialGeometry.FourManifold
