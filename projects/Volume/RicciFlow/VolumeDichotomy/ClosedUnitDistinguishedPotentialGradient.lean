/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialGradientOffZeroRadius
import RicciFlow.VolumeDichotomy.ClosedAncientUnitDistinguishedSoliton

/-! # Gradient control on the whole native regular part of the distinguished unit slice -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual terminal probability potential minus the source Nash limit satisfies
the normalized pointwise gradient bound at every native regular point of the unit slice. -/
theorem unit_distinguished_potential_gradient_on_native_slice
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : R.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    let g := SliceManifold.metric R.flow (-1) 4
    let f (x : SliceManifold R.flow (-1) 4) := distinguishedUnitPotential 4 full (e x) - W
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f ∧ ∀ x, normGradSqFun g f x ≤ f x := by
  intro R s e g f
  obtain ⟨sm,_⟩ := P.ancient_unit_slice_distinguished_soliton_equation hdim full pole conc
    h17 hthree hε good
  have smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f := sm.sub contMDiff_const
  refine ⟨smooth,?_⟩
  let τ : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let t : Q.times := ⟨-1,full.ge (by norm_num)⟩
  let μ := (Q.conjugate.probability t : Measure (Q.flow.Slice t))
  let : IsProbabilityMeasure μ := (Q.conjugate.probability t).property
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport t)
  let A := {y : Q.flow.Slice t | (⟨τ,y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
    P.originalZeroRadiusLocus full}
  have null : μ A = 0 := (P.original_zero_radius_slice_measure hdim full pole conc h17 hthree τ).1
  have dense : Dense Aᶜ := μ.dense_of_ae (measure_eq_zero_iff_ae_notMem.mp null)
  have emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := R.flow) s.2 (by decide : 4 ≠ 0)
  have valid : e ⁻¹' Aᶜ ⊆ {x | normGradSqFun g f x ≤ f x} := by
    intro x hx
    let hc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    have bound := P.unit_potential_gradient_off_zero_radius full hc pole hε good W anchor (e x) hx
    dsimp only at bound
    rw [hdim] at bound
    obtain ⟨z,point,grad⟩ := bound
    exact (emb.injective point) ▸ grad
  have closed : IsClosed {x | normGradSqFun g f x ≤ f x} :=
    isClosed_le (normGradSqFun_continuous g smooth) smooth.continuous
  exact fun x => closed.closure_subset_iff.mpr valid ((dense.preimage emb.isOpenMap) x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
