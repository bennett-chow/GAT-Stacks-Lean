/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckLabels.Global
import RicciFlow.CheegerNaber2015.Stratification.ConeSplitting
import RicciFlow.CheegerNaber2015.Stratification.ModelClosure

/-! Transfer either marked or compact-ball comparisons to a fixed isometric quotient model. -/
noncomputable section
open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {Q D T : RoundSphereQuotient E 3}

theorem HasMarkedQuotientIsometry.refl (Q : RoundSphereQuotient E 3) :
    HasMarkedQuotientIsometry Q Q := by
  let := deckFintype Q
  exact ⟨IsometryEquiv.refl _,rfl⟩

theorem HasMarkedQuotientIsometry.symm (h : HasMarkedQuotientIsometry Q D) :
    HasMarkedQuotientIsometry D Q := by
  let := deckFintype Q
  let := deckFintype D
  obtain ⟨F,hF⟩ := h
  exact ⟨F.symm,hF ▸ F.symm_apply_apply _⟩

theorem HasMarkedQuotientIsometry.trans (h : HasMarkedQuotientIsometry Q D)
    (h' : HasMarkedQuotientIsometry D T) : HasMarkedQuotientIsometry Q T := by
  let := deckFintype Q
  let := deckFintype D
  let := deckFintype T
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := h'
  exact ⟨F.trans G,(congrArg G hF).trans hG⟩

/-- Use the very same tolerance and radius after changing the representative of the quotient. -/
theorem HasRoundQuotientApproximation.of_marked_isometry {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {x : M}
    {R : ℝ≥0} {ε : ℝ} (H : HasRoundQuotientApproximation g hg x Q R ε)
    (h : HasMarkedQuotientIsometry Q D) : HasRoundQuotientApproximation g hg x D R ε := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let := deckFintype Q
  let := deckFintype D
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  let := properSpace_euclideanOrbitSpace D.ρ.range
  let q := orbitProjection Q.ρ.range 0
  let d := orbitProjection D.ρ.range 0
  obtain ⟨F,hF⟩ := h
  have hp : F q = d := hF
  let e : closedBall q R ≃ᵢ closedBall d R := {
    toFun := fun z => ⟨F z.val,by rw [mem_closedBall,← hp,F.dist_eq]; exact z.property⟩
    invFun := fun z => ⟨F.symm z.val,by
      rw [mem_closedBall,← F.dist_eq,F.apply_symm_apply,hp]; exact z.property⟩
    left_inv := fun z => Subtype.ext (F.symm_apply_apply z.val)
    right_inv := fun z => Subtype.ext (F.apply_symm_apply z.val)
    isometry_toFun := Isometry.of_dist_eq (fun _ _ => F.dist_eq _ _) }
  obtain ⟨hgh,f,hf⟩ := H
  constructor
  · have ha := ghDistClosedBalls_triangle x q d R
    rw [← hp,ghDistClosedBalls_isometry,add_zero] at ha
    rw [hp] at ha
    exact ha.trans_lt hgh
  · refine ⟨fun z => e (f z),⟨?_,?_,?_⟩⟩
    · change dist (F _) d ≤ ε
      rw [← hp,F.dist_eq]; exact hf.center
    · intro a b
      exact (congrArg (fun v : ℝ => |v - dist a b|) (e.dist_eq (f a) (f b))).le.trans
        (hf.distortion a b)
    · intro z
      obtain ⟨b,hb⟩ := hf.dense (e.symm z)
      refine ⟨b,?_⟩
      exact ((congrArg (dist (e (f b))) (e.apply_symm_apply z)).symm.trans
        (e.dist_eq (f b) (e.symm z))).le.trans hb

/-- Enlarging the common tolerance preserves the compact-ball and marked comparisons. -/
theorem HasRoundQuotientApproximation.mono {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {x : M}
    {R : ℝ≥0} {a b : ℝ} (H : HasRoundQuotientApproximation g hg x Q R a) (hb : a ≤ b) :
    HasRoundQuotientApproximation g hg x Q R b := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := deckFintype Q
  obtain ⟨h,f,hf⟩ := H
  exact ⟨h.trans_le hb,f,hf.center.trans hb,fun u w => (hf.distortion u w).trans hb,
    fun z => (hf.dense z).imp fun _ hh => hh.trans hb⟩

end DifferentialGeometry.FourManifold
