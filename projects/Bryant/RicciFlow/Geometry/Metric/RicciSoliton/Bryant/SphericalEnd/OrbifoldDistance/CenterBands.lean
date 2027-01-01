/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.SteadyOneEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedPinchedNeck

/-!
# Physical orbifold balls captured by a regular marked collar

The distances of regular endpoints agree by the regular minimizing lens.
Closure of a bounded collar lies in a compact subset of the regular locus.
Thus a ball whose regular points are captured by that collar consists entirely
of regular points, even if the ambient singular set is unbounded.
-/
open Set Metric Manifold Function Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open BryantBlueprint BryantBlueprint.SphericalEnd BryantLaw
noncomputable section
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] {A : Atlas X}
  (g : RiemannianMetric A)

/-- Distances between two regular endpoints agree exactly with the ambient orbifold metric. -/
theorem regularEDist_eq_ambient (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (hseg : HasArclengthSegments X) (x y : A.regularOpen) :
    riemannianEDistOf g.regularMetric x y = edist x.val y.val := by
  refine le_antisymm (?_) (g.edist_val_le_regularEDist hd x y)
  exact g.auxEDist_le_of_eqOn_minimizingLens hd hseg x y g.regularMetric isOpen_univ
    (subset_univ _) (fun _ _ => rfl)

/-- An intrinsic regular ball is the restriction of the actual ambient ball. -/
theorem regularBall_eq_preimage (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (hseg : HasArclengthSegments X) (x : A.regularOpen) (r : ℝ) :
    riemannianBallOf g.regularMetric x r = Subtype.val ⁻¹' ball x.val r := by
  ext y
  change riemannianEDistOf g.regularMetric x y < ENNReal.ofReal r ↔ dist y.val x.val < r
  rw [g.regularEDist_eq_ambient hd hseg x y, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm]

/-- Capture of the full ambient ball, with no regularity assumption on its points. -/
theorem ambient_ball_subset_collar (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (hseg : HasArclengthSegments X) (e : BryantLaw.RoundLink × ℝ → A.regularOpen)
    (he : Continuous e) (z : A.regularOpen) (r b : ℝ)
    (hcap : riemannianBallOf g.regularMetric z r ⊆ openCollarBand e b) :
    ball z.val r ⊆ openCollarBand (Subtype.val ∘ e) b := by
  let K := (Subtype.val ∘ e) '' (univ ×ˢ Icc (-b) b)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image
    (continuous_subtype_val.comp he)
  have hi : ball z.val r ∩ A.regularOpen ⊆ openCollarBand (Subtype.val ∘ e) b := by
    intro y hy
    let v : A.regularOpen := ⟨y,hy.2⟩
    have hv : v ∈ riemannianBallOf g.regularMetric z r := by
      rw [g.regularBall_eq_preimage hd hseg]
      exact hy.1
    obtain ⟨q,hq,heq⟩ := hcap hv
    exact ⟨q,hq,congrArg Subtype.val heq⟩
  have hbounded : openCollarBand (Subtype.val ∘ e) b ⊆ K := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q,⟨hq.1,Ioo_subset_Icc_self hq.2⟩,rfl⟩
  intro y hy
  have hyK := (closure_minimal (hi.trans hbounded) hK.isClosed)
    (isOpen_ball.inter_closure ⟨hy,A.dense_regularOpen y⟩)
  obtain ⟨q,_,hq⟩ := hyK
  apply hi ⟨hy,?_⟩
  exact hq ▸ (e q).2

/-- All metric buffers of a single pinched level neck hold after interpreting the
collar in the ambient space. In particular, its sixfold ball is entirely regular. -/
theorem ambient_bands_of_pinched_neck (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (hseg : HasArclengthSegments X) {f : C^∞⟮model, A.regularOpen; ℝ⟯} {z : A.regularOpen}
    {r R b η : ℝ} (N : PinchedLevelNeck g.regularMetric f z r R b η) :
    let e := (Subtype.val : A.regularOpen → X) ∘ N.collar
    IsOpenEmbedding e ∧ collarBand e ⊆ ball z.val r ∧
      ball z.val (6*r) ⊆ openCollarBand e b ∧ openCollarBand e b ⊆ ball z.val R := by
  refine ⟨A.regularOpen.isOpen.isOpenEmbedding_subtypeVal.comp N.openEmbedding,?_,
    g.ambient_ball_subset_collar hd hseg _ N.openEmbedding.continuous z _ b N.capture,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (g.regularBall_eq_preimage hd hseg z r).subset (N.short ⟨q,hq,rfl⟩)
  · rintro _ ⟨q,hq,rfl⟩
    exact (g.regularBall_eq_preimage hd hseg z R).subset (N.observed ⟨q,hq,rfl⟩)

end BryantOrbifold.RiemannianMetric
