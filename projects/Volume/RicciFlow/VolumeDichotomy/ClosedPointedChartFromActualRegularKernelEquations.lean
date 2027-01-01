/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelKernelData
import RicciFlow.VolumeDichotomy.ClosedOriginalForwardTestOnThePointedCollar
import RicciFlow.VolumeDichotomy.ClosedOriginalBackwardTestOnThePointedCollar
import RicciFlow.VolumeDichotomy.ClosedPointedOrbitHasFourDimensionalCollarTime

/-! # From the original regular kernel equations to a native spacetime chart -/

noncomputable section
open Set Filter Function Topology MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The two weighted differential equations on the regular overlap supply a
native chart through the prescribed pointed orbit, even when its basepoint
belongs to the fixed cubic defect in the metric model. -/
theorem original_pointed_chart_time_from_regular_soliton_kernel_equations
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X, (∫⁻ y, edist (A.phiInv s x) y
        ∂(tangentNegativeFlow Q).kernel s t st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ)-s)))
    (bad : Set X) (closed : IsClosed bad) (tubes : HasCubicCoordinateTubeBound o bad)
    (defect : ∀ s : (P.originalOpenPairs none).times, A.phiInv ⟨s,s.2.2,s.2.1⟩ ⁻¹' (range
      (SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) (n := 4) s.2))ᶜ = bad)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (pot : X → ℝ) (smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (pot ∘ j))
    (sol : gradientRicciSoliton M.metric ⟨pot ∘ j,smooth⟩ 1)
    (localHeat : HasRegularSolitonKernelEquations A bad M j (pot ∘ j)) :
    ∃ r : Iio (0 : ℝ), (r : ℝ) ∈ Icc (-2) (-1) ∧
      (closedLimitStrictPast Q full).HasLocalDimension
        ⟨r,A.phiInv ⟨r,full.ge (mem_Iic.mpr r.2.le),r.2⟩ (j M.basepoint)⟩ 4 := by
  have inc : Ioo (-2 : ℝ) (-1) ⊆ Q.times ∩ Iio (0 : ℝ) := fun t ht =>
    ⟨full.ge (mem_Iic.mpr (ht.2.trans (by norm_num)).le),ht.2.trans (by norm_num)⟩
  have forward := original_forward_test_on_pointed_soliton_collar A o bad closed tubes inc
    M j hj distances pot smooth
  have backward := P.original_backward_test_on_pointed_soliton_collar dim full terminal conc reg
    vanish good A o bad closed tubes M j hj distances pot smooth sol defect
  obtain ⟨t,inside,hit⟩ := original_pointed_orbit_has_four_dimensional_collar_time
    A o a b ha hb drift inc M j hj distances pot smooth sol (by
      intro s c d sc cd v cv bounded
      exact forward s c d sc cd v cv bounded (localHeat.1 _ s.2.1 v cv bounded)) (by
      intro c d e cd de m
      apply backward c d e cd de m
      intro age hage
      apply localHeat.2 _ e.2.1 m age
      refine ⟨?_,hage.2⟩
      have h : (-(e : ℝ) - d)/2 < age := hage.1
      have prior : (d : ℝ) < e := de
      linarith)
  exact ⟨⟨t,t.2.2⟩,Ioo_subset_Icc_self inside,
    (tangent_negative_local_dimension_iff_strict_past full t _ 4).mp hit⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
