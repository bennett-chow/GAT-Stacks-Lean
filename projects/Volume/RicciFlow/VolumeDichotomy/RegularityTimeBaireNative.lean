/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireCommonChart
import RicciFlow.VolumeDichotomy.RegularityUnitCoordinate

/-! # A common closed-time patch for each actual normalized heat-coordinate test -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For an arbitrary original coordinate the same time patch controls its
time derivative, spatial values, gradient energy and frozen-slice Laplacian
on an entire compact chart core. The patch is chosen before a spatial test. -/
theorem SingleHeatCoordinateTest.exists_common_chart_time_patch
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} {μ : ℝ → Measure M}
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn μ ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε))
    (α : M) {z : E} (χ : ContDiffBump z)
    (houter : closedBall z χ.rOut ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ (chartAt E α).source)
    (hsmall : extChartAt 𝓘(ℝ, E) α '' C ⊆ ball z χ.rIn)
    {S : Set ℝ} (hS : IsClosed S) (hne : S.Nonempty) (hSJ : S ⊆ Icc c d) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t/q) x
    ∃ a b L : ℝ, a < b ∧ (S ∩ Ioo a b).Nonempty ∧ 0 ≤ L ∧
      ∀ t ∈ S ∩ Ioo a b, ∀ s ∈ Icc c d, ∀ x ∈ C, |v t x| ≤ L ∧
        |deriv (fun τ => v τ x) t| ≤ L ∧ normGradSqFun (G s) (v t) x ≤ L ∧
        |laplacian (LeviCivita (G s)) (G s) (v t) x| ≤ L := by
  intro q G v
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hdn := (hband ⟨hcd.le,le_rfl⟩).2
  have hG := localSignScaledMetric_locallySmoothOn (a := c) hn hq
    (hdn.trans_lt ((neg_lt_zero.mpr hY.epsilon_pos).trans hq))
  have hh (t : ℝ) (ht : t ∈ S) (x : M) := ((hY.unit_tests.1 t (hband (hSJ ht))).2 x).1
  have ht (x : M) : ContinuousOn (fun t => v t x) S :=
    fun t ht => (hh t ht x).continuousAt.continuousWithinAt
  have hv (t : ℝ) (ht : t ∈ S) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) := by
    have hj := hband (hSJ ht)
    have htime : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
      rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right hj.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right hj.2 (sq_nonneg _)⟩
    exact contMDiff_const.mul (hY.spatial_smooth _ htime)
  obtain ⟨a,b,L,hab,hpatch,hL,hbound⟩ := exists_closed_time_patch_uniform_chart_core
    hG hcd α χ houter hC hCs hsmall hS hne v ht hv
  refine ⟨a,b,L,hab,hpatch,hL,?_⟩
  intro t ht s hs x hx
  have hc := hbound t ht s hs x hx
  refine ⟨hc.1,?_,hc.2⟩
  rw [(hh t ht.1 x).deriv]
  exact (hbound t ht t (hSJ ht.1) x hx).2.2

/-- The common time-patch conclusion on the relative open slab, including bad
sets which accumulate at either end. Every open interval meeting the closure
of the given times meets the original set of times as well. -/
theorem SingleHeatCoordinateTest.exists_relative_chart_time_patch
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} {μ : ℝ → Measure M}
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn μ ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε))
    (α : M) {z : E} (χ : ContDiffBump z)
    (houter : closedBall z χ.rOut ⊆ (extChartAt 𝓘(ℝ, E) α).target)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ (chartAt E α).source)
    (hsmall : extChartAt 𝓘(ℝ, E) α '' C ⊆ ball z χ.rIn)
    {S : Set (Ioo c d)} (hne : S.Nonempty) :
    let q := (r^2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t/q) x
    ∃ (V : Set (Ioo c d)) (L : ℝ), IsOpen V ∧ V.OrdConnected ∧ (S ∩ V).Nonempty ∧ 0 ≤ L ∧
      ∀ t ∈ S ∩ V, ∀ s ∈ Icc c d, ∀ x ∈ C, |v t.val x| ≤ L ∧
        |deriv (fun τ => v τ x) t.val| ≤ L ∧ normGradSqFun (G s) (v t.val) x ≤ L ∧
        |laplacian (LeviCivita (G s)) (G s) (v t.val) x| ≤ L := by
  intro q G v
  let T := Subtype.val '' S
  have hTK : T ⊆ Icc c d := by
    rintro y ⟨x,_,rfl⟩
    exact Ioo_subset_Icc_self x.property
  have hneT : (closure T).Nonempty := (hne.image Subtype.val).mono subset_closure
  obtain ⟨a,b,L,_,⟨t,htT,htI⟩,hL,hbound⟩ :=
    hY.exists_common_chart_time_patch hcd hband α χ houter hC hCs hsmall
      isClosed_closure hneT (closure_minimal hTK isClosed_Icc)
  have hhit := (_root_.mem_closure_iff.mp htT) (Ioo a b) isOpen_Ioo htI
  obtain ⟨y,hyI,x,hxS,rfl⟩ := hhit
  refine ⟨Subtype.val ⁻¹' Ioo a b,L,isOpen_Ioo.preimage continuous_subtype_val,
    ⟨fun _ hs _ ht _ hu => ⟨lt_of_lt_of_le hs.1 hu.1,lt_of_le_of_lt hu.2 ht.2⟩⟩,
    ⟨x,hxS,hyI⟩,hL,?_⟩
  intro t ht s hs y hy
  exact hbound t.val ⟨subset_closure ⟨t,ht.1,rfl⟩,ht.2⟩ s hs y hy

end RicciFlow.VolumeDichotomy
