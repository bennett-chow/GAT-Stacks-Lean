/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSpatialCoverAtRadius
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonPoleWindow
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonSpatialDiameter
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments

/-! # Spatial singular covers of an actual tangent from drift on dense soliton trajectories -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

include P in
/-- On the original closed presentation, the two closed radius theorems and the first-moment
bound on a dense set of trajectories give the spatial cover used in tangent geometry.
The drift coefficient may depend on the model ball. -/
theorem tangent_spatial_covers_of_dense_trajectory_drift
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (Z : Set X) (dense : Dense Z)
    (drift : ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (hst : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ Z,
        (∫⁻ z, edist (S.phiInv s x) z ∂Q.flow.kernel
          ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ hst (S.phiInv t x)) ≤
          (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞)) :
    TangentSpatialMinkowskiCoverStatement 4 Q := by
  let tq (t : Iio (0 : ℝ)) : ↥(Q.times ∩ Iio (0 : ℝ)) :=
    ⟨t,full.ge (mem_Iic.mpr t.2.le),t.2⟩
  let e (t : Iio (0 : ℝ)) : X ≃ᵈ (closedLimitStrictPast Q full).Slice t := by
    let : NeZero (solitonScale (tq t)) := ⟨(solitonScale_pos t.2).ne'⟩
    exact (ScaledMetric.dilationEquiv (solitonScale (tq t)) X).trans
      (S.slice (tq t)).symm.toDilationEquiv
  let p := Classical.choice (Q.nonempty_slice ⟨0,full.ge (mem_Iic.mpr le_rfl)⟩)
  have model : MetricSingularSpatialCovers 4 X := by
    apply P.spatial_singular_covers_on_negative_slab hdim full pole hH h17 hthree p o e
    · intro k
      obtain ⟨A,win⟩ := solitonModel_terminal_window_on_negative_slab Q full pole hH p S o k
      exact ⟨⟨-3,by norm_num⟩,A,win⟩
    · intro k
      obtain ⟨D,ref⟩ := drift (k + 1)
      refine ⟨2 + 4 * (D : ℝ), by positivity, 1 / 2, by norm_num, ?_⟩
      intro r _ small t ht c x hx y hy hitx hity
      have localMoment (s v : ↥(Q.times ∩ Iio (0 : ℝ))) (hsv : s ≤ v)
          (hs : (s : ℝ) ∈ Icc (-3) (-1)) (hv : (v : ℝ) ∈ Icc (-2) (-1)) :=
        solitonModel_first_moment_on_closure S s v hsv _ _ (ref s v hsv hs hv)
      have incl : closedBall o (k : ℝ) ⊆ closure (ball o ((k + 1 : ℕ) : ℝ) ∩ Z) :=
        (closedBall_subset_ball (by exact_mod_cast Nat.lt_succ_self k)).trans
          (dense.open_subset_closure_inter isOpen_ball)
      have bound := solitonModel_starBall_slice_diameter_of_local_first_moment Q S
        (closedBall o k) D (fun s v hsv hs hv z hz => localMoment s v hsv hs hv z (incl hz))
        (tq t) ht r (by exact_mod_cast small.le) c x y hx hy hitx hity
      simpa only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat] using bound
  intro t ht
  exact model.map_dilation (e ⟨t,ht⟩)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
