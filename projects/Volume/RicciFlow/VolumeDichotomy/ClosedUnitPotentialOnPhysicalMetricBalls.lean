/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUnitDistinguishedPotentialGradient
import RicciFlow.VolumeDichotomy.ClosedCalibratedPotentialAcrossDenseIsometricDomain
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas

/-! # Bounded distinguished potential on unit-slice ambient balls -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1000000 in
-- Apply the intrinsic distance equality on its chosen full-mass atlas, then extend by density.
/-- On each ambient ball, one bound controls the actual distinguished unit potential at
every regular point. The center can be any point of the completed physical slice. -/
theorem unit_distinguished_potential_bounded_on_physical_balls
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : R.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    ∀ (o : Q.flow.Slice ⟨-1,full.ge (by norm_num)⟩) (r : ℝ), ∃ M : ℝ,
      ∀ x : SliceManifold R.flow (-1) 4, dist (e x) o ≤ r →
        distinguishedUnitPotential 4 full (e x) ≤ M := by
  intro R s e
  let τ : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let g := SliceManifold.metric R.flow (-1) 4
  let f (x : SliceManifold R.flow (-1) 4) := distinguishedUnitPotential 4 full (e x) - W
  obtain ⟨σ,_,ι,_,K,_,_,_,iso⟩ := P.exists_original_isometric_atlas_of_full_heat_mass
    full hdim pole conc future h17 hthree
  let V := P.originalAtlasSliceDomain σ K (-1) 4
  obtain ⟨de,metric,mass,_⟩ := iso τ
  have emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := R.flow) s.2 (by decide : 4 ≠ 0)
  have image : e ⁻¹' range (fun x : V => e x.val) = V.carrier := by
    ext x
    exact ⟨fun ⟨y,hit⟩ => emb.injective hit ▸ y.2,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have dense : Dense V.carrier := image ▸ de.preimage emb.isOpenMap
  have sm := P.unit_distinguished_potential_gradient_on_native_slice hdim full pole conc
    h17 hthree hε good W anchor
  have growth := calibrated_potential_sqrt_bound_via_dense_isometric_domain g f sm.1 sm.2 e
    emb.continuous V dense metric
  obtain ⟨_,a,rfl⟩ := nonempty_of_measure_ne_zero (ne_of_eq_of_ne mass one_ne_zero)
  intro o r
  let C := Real.sqrt (1 + f a.val) + |r| + dist o (e a.val)
  refine ⟨C ^ 2 + W,?_⟩
  intro x hx
  have step := growth x a.val
  rw [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg,Real.dist_eq] at step
  have tri := dist_triangle (e x) o (e a.val)
  have difference := le_abs_self (Real.sqrt (1 + f x) - Real.sqrt (1 + f a.val))
  have root : Real.sqrt (1 + f x) ≤ C := by
    dsimp only [C]
    have move := difference.trans (step.trans (tri.trans
      (add_le_add_left (hx.trans (le_abs_self r)) (dist o (e a.val)))))
    linarith only [move]
  have floor := (normGradSqFun_nonneg g f x).trans (sm.2 x)
  have sq := sq_le_sq' ((neg_nonpos.mpr ((Real.sqrt_nonneg _).trans root)).trans
    (Real.sqrt_nonneg _)) root
  have pos : 0 ≤ 1 + f x := by linarith only [floor]
  rw [Real.sq_sqrt pos] at sq
  dsimp only [f] at sq
  linarith only [sq]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
