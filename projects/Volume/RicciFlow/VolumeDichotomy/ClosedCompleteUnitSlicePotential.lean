/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialOnPhysicalMetricBalls

/-! # The canonical continuous potential on the complete physical unit slice -/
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

/-- The original distinguished potential on the regular locus of the unit slice has a
unique continuous extension to all points of that physical slice, with the same
entropy floor and a globally 1-Lipschitz shifted square root. -/
theorem original_unit_distinguished_potential_continuous_extension
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : R.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    ∃ F : Q.flow.Slice ⟨-1,full.ge (by norm_num)⟩ → ℝ, Continuous F ∧
      (∀ x, F (e x) = distinguishedUnitPotential (Q := Q) 4 full (e x)) ∧
      (∀ y, W ≤ F y) ∧ LipschitzWith 1 (fun y => Real.sqrt (1 + (F y - W))) ∧
      ∀ H, Continuous H →
        (∀ x, H (e x) = distinguishedUnitPotential (Q := Q) 4 full (e x)) → H = F := by
  intro R s e
  let τ : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let g := SliceManifold.metric R.flow (-1) 4
  let f (x : SliceManifold R.flow (-1) 4) := distinguishedUnitPotential (Q := Q) 4 full (e x) - W
  obtain ⟨σ,_,ι,_,K,_,_,_,iso⟩ := P.exists_original_isometric_atlas_of_full_heat_mass
    full hdim pole conc future h17 hthree
  let V := P.originalAtlasSliceDomain σ K (-1) 4
  obtain ⟨de,metric,mass,_⟩ := iso τ
  have emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := R.flow) s.2
    (by decide : 4 ≠ 0)
  have image : e ⁻¹' range (fun x : V => e x.val) = V.carrier := by
    ext x
    exact ⟨fun ⟨y,hit⟩ => emb.injective hit ▸ y.2,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have dense : Dense V.carrier := image ▸ de.preimage emb.isOpenMap
  have sm := P.unit_distinguished_potential_gradient_on_native_slice hdim full pole conc
    h17 hthree hε good W anchor
  have growth := calibrated_potential_sqrt_bound_via_dense_isometric_domain g f sm.1 sm.2 e
    emb.continuous V dense metric
  let b (y : Q.flow.Slice ⟨-1,full.ge (by norm_num)⟩) : ℝ :=
    Real.sqrt (1 + (distinguishedUnitPotential (Q := Q) 4 full y - W))
  have lip : LipschitzOnWith 1 b (range e) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [ENNReal.coe_one,one_mul]
    change edist (Real.sqrt (1 + f x)) (Real.sqrt (1 + f y)) ≤ edist (e x) (e y)
    exact growth x y
  obtain ⟨w,lipschitz,agree⟩ := lip.extend_real
  have dn : DenseRange e := de.mono (by rintro _ ⟨a,rfl⟩; exact ⟨a.val,rfl⟩)
  have lower (x : SliceManifold R.flow (-1) 4) : 1 ≤ w (e x) := by
    rw [← agree (mem_range_self x)]
    have nonneg := (normGradSqFun_nonneg g f x).trans (sm.2 x)
    change 1 ≤ Real.sqrt (1 + f x)
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + f x by linarith),Real.sqrt_nonneg (1 + f x)]
  have lowerAll : ∀ y, 1 ≤ w y := by
    intro y
    exact closure_minimal (s := range e) (t := {z | 1 ≤ w z})
      (by rintro _ ⟨x,rfl⟩; exact lower x) (isClosed_le continuous_const lipschitz.continuous)
      (dn y)
  let F := fun y => (w y)^2 - 1 + W
  have cont : Continuous F :=
    ((lipschitz.continuous.pow 2).sub continuous_const).add continuous_const
  have points (x : SliceManifold R.flow (-1) 4) :
      F (e x) = distinguishedUnitPotential (Q := Q) 4 full (e x) := by
    have nonneg := (normGradSqFun_nonneg g f x).trans (sm.2 x)
    dsimp only [F]
    rw [← agree (mem_range_self x)]
    change (Real.sqrt (1 + f x))^2 - 1 + W = _
    rw [Real.sq_sqrt (by linarith only [nonneg])]
    dsimp only [f]
    ring
  refine ⟨F,cont,points,fun y => ?_,?_,?_⟩
  · dsimp only [F]
    nlinarith [lowerAll y]
  · have same : (fun y => Real.sqrt (1 + (F y-W))) = w := by
      funext y
      rw [show 1 + (F y-W) = (w y)^2 by dsimp only [F]; ring]
      exact Real.sqrt_sq (zero_le_one.trans (lowerAll y))
    rwa [same]
  · intro H cH atPoints
    exact dn.equalizer cH cont (funext fun a => (atPoints a).trans (points a).symm)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
