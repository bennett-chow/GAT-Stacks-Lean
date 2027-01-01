/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpecifiedFourDimensionalTrajectoryApplication

/-! # Exact conditional application on the specified four-dimensional action

The function hypotheses below are literal frozen provider OUTPUTS, not axioms
or asserted provider proofs. The radius-only final theorem remains separate.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
attribute [local instance] ClosedLimitSolitonTrajectories.metric
  ClosedLimitSolitonTrajectories.measurable ClosedLimitSolitonTrajectories.borel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
-- Definitional clock and native-fiber transport unfolds the same four-dimensional geometry.
/-- The actual normalization is invoked once at the original terminal pole.
Its SAME tuple feeds the literal frozen trajectory output and accepted kernels.
This remains explicitly conditional on provider outputs, not their production. -/
theorem original_closed_trajectory_of_frozen_normalized_outputs
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (terminal : Q.HasSingletonSlice 0) (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (radius : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    :
    let _S := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let b : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let past (t : T) : Iio (0 : ℝ) := ⟨t,t.2.2⟩
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s 4
    ∀ (_masses :
      ∀ s : Iio (0 : ℝ),
          let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr s.2.le)⟩
          let U : Set (Q.flow.Slice τ) :=
            ⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
              range ((K j.val).lim.slice ⟨s, interior_subset j.property⟩)
          (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) U = 1 ∧
            ∀ (t : Q.times) (st : τ < t) (x : Q.flow.Slice t),
              Q.flow.kernel τ t st.le x U = 1),
      (wholeUnit : V (past b) = ⊤) →
      (trajectory : let n : ℕ := 4;
        let T := Q.times ∩ Iio (0 : ℝ)
        let S := P.originalOpenPairs none
        let atTime (s : Iio (0 : ℝ)) : S.times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
        let q (s : Iio (0 : ℝ)) : T := ⟨s,(atTime s).2.2,s.2⟩
        let charts := range fun i => (K i).lim
        let Y := CoveredRegularSpacetime S.flow charts n
        let J := coveredSpacetimeModel n
        let cc := (P.original_strict_past_setting full (dim.symm ▸ conc)).hConcentrated none
        letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated cc
        let ord := (P.original_strict_past_setting full (dim.symm ▸ conc)).ordConnected_times none
        let F := coveredDistinguishedPotential S ord charts n W
        let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s n
        let i (s : Iio (0 : ℝ)) (y : V s) := SliceManifold.toSlice (F := S.flow) (atTime s).2 y.val
        (∀ (s t : S.times) (st : s < t) (x : S.flow.Slice t),
          S.flow.kernel s t st.le x (⋃ i : {j // (s : ℝ) ∈ interior (K j).lim.times},
            range ((K i.val).lim.slice ⟨s,interior_subset i.property⟩)) = 1) →
        ∀ {hT : IsSolitonTimes T} {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
          (A : SolitonModel hT (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
          (o : X) (G : SmoothRiemannianMetric J Y), CoveredSpacetime.HasTimeProductMetric G →
          let Z := CoveredSpacetime.characteristic G F
          ∀ (e : (s : Iio (0 : ℝ)) → V s → Y),
          (∀ s y, CoveredRegularSpacetime.nativePoint (e s y) = (y.val : S.flow.regularPart)) →
          ∀ (D : (s t : Iio (0 : ℝ)) → V s → V t),
          (∀ s t y, e t (D s t y) = maximalIntegralCurve Z (e s y) ((t : ℝ)-s)) →
          (∀ s t y, A.phiInv (q t) (A.phi (q s) (i s y)) = i t (D s t y)) →
          (S.conjugate.probability (atTime ⟨-1,by norm_num⟩) : Measure _)
            (range (i ⟨-1,by norm_num⟩)) = 1 →
          (∀ (bad : Set X) (pot : X → ℝ), IsClosed bad → Continuous pot →
            (∀ s : S.times, A.phiInv ⟨s,s.2.2,s.2.1⟩ ⁻¹' (range
              (SliceManifold.toSlice (F := S.flow) (n := 4) s.2))ᶜ = bad) →
            (∀ (z : SliceManifold S.flow (-1 : ℝ) 4), pot (A.phi (q ⟨-1,by norm_num⟩)
              (SliceManifold.toSlice (F := S.flow)
              (n := 4) (atTime ⟨-1,by norm_num⟩).2 z)) =
                distinguishedUnitPotential (Q := Q) 4 full
                  (SliceManifold.toSlice (F := S.flow) (n := 4) (atTime ⟨-1,by norm_num⟩).2 z)) →
            ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X),
              Topology.IsOpenEmbedding j → (∀ p : M.M, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
                edist (j x) (j y) = riemannianEDistOf M.metric x y) →
              ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (pot ∘ j) →
              HasRegularSolitonKernelEquations A bad M j (pot ∘ j)) →
          ∃ B : ClosedLimitSolitonTrajectories Q, ∀ (s : Q.times) (hs : (s : ℝ) < 0),
            ∀ x : B.space, IsMetricRegularPoint 4 x →
              Q.flow.IsRegularPoint ⟨s,B.action.phiInv ⟨s,s.2,hs⟩ x⟩ ) →
      (normalizer : Q.flow.Slice ⟨0,full.ge (mem_Iic.mpr le_rfl)⟩ →
        let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
        let ord : R.times.OrdConnected :=
          (show R.times = Iio (0 : ℝ) from
            inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
        let n : ℕ := 4
        let A : Set R.flow.RegularChart := range fun j => (K j).lim
        let X := CoveredRegularSpacetime R.flow A n
        let J := coveredSpacetimeModel n
        let c : R.flow.IsHConcentrated (bamlerHn n) :=
          IsHConcentrated.restrict Q.flow conc inter_subset_right
        letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
        let F := coveredDistinguishedPotential R ord A n W
        let V (s : Iio (0 : ℝ)) : Opens (SliceManifold R.flow s n) :=
          P.originalAtlasSliceDomain σ K s n
        (∀ (s t : R.times) (before : s < t) (y : R.flow.Slice t),
          R.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
            range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
        (∀ s : R.times, (R.conjugate.probability s : Measure _)
          (range fun x : V ⟨s,s.2.1⟩ => SliceManifold.toSlice (F := R.flow) s.2 x.val) = 1) →
        let T := Q.times ∩ Iio (0 : ℝ)
        let past (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
        let S := tangentNegativeFlow Q
        let base : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
        let i (s : T) (v : V (past s)) : S.Slice s :=
          SliceManifold.toSlice (F := R.flow) (show (s : ℝ) ∈ R.times from ⟨s.2.2,s.2.1⟩) v.val
        ∃ (G : SmoothRiemannianMetric J X) (e : (s : Iio (0 : ℝ)) → V s → X),
          CoveredSpacetime.HasTimeProductMetric G ∧
          (∀ s, Topology.IsClosedEmbedding (e s)) ∧
          (∀ s v, CoveredRegularSpacetime.nativePoint (e s v) = (v.val : R.flow.regularPart)) ∧
          let Z := CoveredSpacetime.characteristic G F
          ∃ (hT : IsSolitonTimes T)
            (A : SolitonModel hT S (tangentNegativeConjugate Q) (NormalizedSlice hT S base))
            (D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t),
            (∀ s t y, e t (D s t y) = maximalIntegralCurve Z (e s y) ((t : ℝ)-s)) ∧
            (∀ r s t x, D s t (D r s x) = D r t x) ∧
            (∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
              ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
              scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
                (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
                ((SliceManifold.metric R.flow s n).restrictOpen (V s))) ∧
            ∀ s t y, A.phiInv t (A.phi s (i s y)) = i t (D (past s) (past t) y) ) →
      (reference : ∀ {hT : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
        [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (A : SolitonModel hT (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
        (bad : Set X) (pot : X → ℝ),
        let S := P.originalOpenPairs none
        let b : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨-1,full.ge (by norm_num),by norm_num⟩
        let s : S.times := ⟨b,b.2.2,b.2.1⟩
        let e := SliceManifold.toSlice (F := S.flow) (n := 4) s.2
        let V := P.originalAtlasSliceDomain σ K b 4
        V = ⊤ →
        (S.conjugate.probability s : Measure _) (range fun v : V => e v.val) = 1 →
        A.phiInv b ⁻¹' (range e)ᶜ = bad →
        (∀ z, pot (A.phi b (e z)) = distinguishedUnitPotential (Q := Q) 4 full (e z)) →
        Nonempty (SliceManifold S.flow b 4) ∧
          (∀ x, x ∉ bad → ∃ v : V, A.phi b (e v.val) = x) ∧
          ∀ (x : X) (v : V), A.phi b (e v.val) = x →
            distinguishedUnitPotential (Q := Q) 4 full (e v.val) = pot x ) →
      ∃ B : ClosedLimitSolitonTrajectories Q, ∀ (s : Q.times) (hs : (s : ℝ) < 0),
        ∀ x : B.space, IsMetricRegularPoint 4 x →
          Q.flow.IsRegularPoint ⟨s,B.action.phiInv ⟨s,s.2,hs⟩ x⟩ := by
  classical
  intro S T b past V masses wholeUnit trajectory normalizer reference
  have kernels (s t : S.times) (st : s < t) (y : S.flow.Slice t) :
      S.flow.kernel s t st.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1 :=
    (masses ⟨s,s.2.1⟩).2 ⟨t,t.2.2⟩ st y
  have mass (s : S.times) : (S.conjugate.probability s : Measure _)
      (range fun y : V ⟨s,s.2.1⟩ => SliceManifold.toSlice (F := S.flow) s.2 y.val) = 1 :=
    (congrArg (S.conjugate.probability s : Measure _) (P.original_atlas_slice_range
      σ K s dim)).trans (masses ⟨s,s.2.1⟩).1
  let pole := Classical.choice (Q.nonempty_slice ⟨0,full.ge (mem_Iic.mpr le_rfl)⟩)
  obtain ⟨G,e,prod,_,point,hT,A,D,endpoint,_,scale,orbit⟩ := normalizer pole kernels mass
  exact P.original_closed_trajectory_of_specified_four_dimensional_outputs dim full terminal conc
    radius vanish good σ mono K W A masses wholeUnit trajectory
    (fun bad pot => reference A bad pot) G prod e point D endpoint scale orbit

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
