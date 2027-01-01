/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFixedSliceDimensionDefectTubes

/-! # The model-coordinate tube estimate on each actual soliton slice -/
noncomputable section
open Set Metric Function MeasureTheory Bamler Bamler.MetricFlow
open scoped Manifold Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Cubic Euclidean tubular volume under every Lipschitz coordinate map on a bounded
part of a four-dimensional slice. -/
def HasCubicCoordinateTubeBound {X : Type*} [MetricSpace X] (o : X) (S : Set X) : Prop :=
  ∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
    LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
      volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ S) ∩ U))) < ⊤ ∧
      volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ S) ∩ U))) ≤ C * r ^ 3

/-- Transfer the tube estimate to the original slice of a soliton using its exact
distance factor. The estimate concerns the same set of earlier physical points. -/
theorem solitonModel_physical_slice_cubic_tubes
    {I : Set ℝ} {F : MetricFlow.{u} I} {hI : IsSolitonTimes I} {μ : F.ConjugateHeatFlow}
    {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) (s : I) (neg : (s : ℝ) < 0) (o : X) (S : Set (F.Slice s))
    (tubes : HasCubicCoordinateTubeBound o (A.phiInv s ⁻¹' S)) :
    HasCubicCoordinateTubeBound (A.phiInv s o) S := by
  intro k U f L hf
  let a := solitonScale s
  have pos : 0 < (a : ℝ) := solitonScale_pos neg
  have scale (x y : X) : dist (A.phiInv s x) (A.phiInv s y) = a * dist x y := by
    rw [A.dist_eq,A.phi_phiInv,A.phi_phiInv]
  have lip : LipschitzWith a (A.phiInv s) := LipschitzWith.of_dist_le_mul fun x y => (scale x y).le
  obtain ⟨m,hm⟩ := exists_nat_gt ((k : ℝ) / (a : ℝ))
  let W := A.phiInv s ⁻¹' (closedBall (A.phiInv s o) (k : ℝ) ∩ U)
  have into : MapsTo (A.phiInv s) W U := fun _ hx => hx.2
  have ht := tubes m W (f ∘ A.phiInv s) (L*a) (hf.comp lip.lipschitzOnWith into)
  have same : (f ∘ A.phiInv s) '' ((closedBall o (m : ℝ) ∩ (A.phiInv s ⁻¹' S)) ∩ W) =
      f '' ((closedBall (A.phiInv s o) (k : ℝ) ∩ S) ∩ U) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hxW : A.phiInv s x ∈ closedBall (A.phiInv s o) (k : ℝ) ∩ U := hx.2
      exact ⟨A.phiInv s x,⟨⟨hxW.1,hx.1.2⟩,hxW.2⟩,rfl⟩
    · rintro ⟨y,⟨⟨hb,hs⟩,hu⟩,rfl⟩
      have back := A.phiInv_phi s y
      have d := scale (A.phi s y) o
      rw [back] at d
      have room := (div_lt_iff₀ pos).mp hm
      have bound : dist y (A.phiInv s o) ≤ k := hb
      have small : dist (A.phi s y) o ≤ m := by nlinarith only [d,room,bound,pos]
      have inW : A.phi s y ∈ W := by
        change A.phiInv s (A.phi s y) ∈ closedBall (A.phiInv s o) (k : ℝ) ∩ U
        rw [back]
        exact ⟨hb,hu⟩
      have bad : A.phiInv s (A.phi s y) ∈ S := back.symm ▸ hs
      exact ⟨A.phi s y,⟨⟨small,bad⟩,inW⟩,congrArg f back⟩
  simpa only [same] using ht

end RicciFlow.VolumeDichotomy
