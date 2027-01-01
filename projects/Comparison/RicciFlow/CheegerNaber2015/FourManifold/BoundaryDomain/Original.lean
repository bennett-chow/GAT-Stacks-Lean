/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Regular
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Slice

/-! Original quantitative domains with marked spherical boundary and controlled second form. -/
noncomputable section
open Set Metric Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Geometry.Curvature
  Integral.Measure Tensor0SBundle
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A ball-enclosing open sublevel in the original four-manifold and its compact
regular closed sublevel. The same marked shell controls the exact boundary and shape. -/
def HasControlledQuotientDomain (Q : RoundSphereQuotient E 3) (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : M) (C : ℝ≥0∞) : Prop :=
  ∃ (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (u : M → ℝ)
    (r : positiveRadius), r.val ∈ Ico (23 / 16 : ℝ) (25 / 16) ∧
    IsBoundaryRadius Q g p e u ∧ HasControlledBoundarySlice Q g e r C ∧
    (∀ x, u x ∈ Ioo (11 / 8 : ℝ) (13 / 8) →
      ∃ v : TangentSpace (𝓡 4) x, mfderiv (𝓡 4) 𝓘(ℝ) u x v = 1) ∧
    let s := {x | u x < r.val}
    let j := fun z : Q.Q => e (r,z)
    IsOpen s ∧ riemannianBallOf g p 1 ⊆ s ∧ closure s ⊆ riemannianBallOf g p 2 ∧
      frontier s = range j ∧ ContMDiff (𝓡 3) (𝓡 4) ∞ j ∧ IsEmbedding j ∧
      IsCompact {x | u x ≤ r.val}

/-- Under one pinching test on an original broad volume window, some realized spherical
quotient bounds a genuine smooth domain, containing the normalized unit ball with closure in
the two-ball. Its boundary shape and a mixed curvature integral are uniformly controlled. -/
theorem exists_controlled_domains_of_pinched_volume_window {v : ℝ} (hv : 0 < v) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} E 3)) (C : ℝ≥0∞), C ≠ ⊤ ∧
      (∀ Q ∈ models,
        (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤ euclideanUnitBallVolume 4) ∧
      ∃ L η t : ℝ, 1 ≤ L ∧ 0 < η ∧ 0 < t ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ (s : ℝ) (hs : 0 < s), s ≤ t →
      logVolumeRatio g 1 x (L*s) - logVolumeRatio g 1 x (s/L) ≤ η →
      ∃ Q ∈ models, HasControlledQuotientDomain Q
        (scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g) x C := by
  classical
  obtain ⟨models,horder,H⟩ := exists_C1_roundShell_embeddings_of_pinched_volume_window hv
  let N := models.sup (fun Q => Nat.card Q.Γ) + 1
  obtain ⟨C,hC,HC⟩ := exists_controlled_boundary_slice_of_marked_shell N (Nat.succ_pos _)
  obtain ⟨L,η,t,hL,hη,ht,hφ⟩ := H (1/2) 2 (by norm_num) (by norm_num) (1/64) (by norm_num)
  refine ⟨models,C,hC,horder,L,η,t,hL,hη,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hp x hx s hs hst hpin
  obtain ⟨Q,hQ,e,he⟩ := hφ M g hg hRic p hp x hx s hs hst hpin
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  have hN : Nat.card Q.Γ ≤ N := (Finset.le_sup (f := fun Q => Nat.card Q.Γ) hQ).trans
    (Nat.le_succ _)
  obtain ⟨r,hr,hS⟩ := HC M Q G x e (1/64) he le_rfl hN
  obtain ⟨u,hu⟩ := he.toIsMarkedRoundShellApproximation.exists_boundary_radius le_rfl
  obtain ⟨ho,hin,hout,hfr,hj,hj'⟩ := hu.domain ⟨hr.1,hr.2.le⟩ he.source
  exact ⟨Q,hQ,e,u,r,hr,hu,hS,hu.exists_unit_derivative he.source,ho,hin,hout,hfr,hj,hj',
    hu.isCompact_sublevel (hg.scaleMetric _ _) (by linarith [hr.2])⟩

end DifferentialGeometry.FourManifold
