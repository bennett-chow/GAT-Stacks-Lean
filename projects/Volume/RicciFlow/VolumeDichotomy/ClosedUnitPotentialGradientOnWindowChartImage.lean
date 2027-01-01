/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPotentialRestriction
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGrowth
import RicciFlow.VolumeDichotomy.ClosedTangentNativeChartShrinkerEquation
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # The physical gradient bound on the strict-past unit slice -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1000000 in
-- Compare the genuine native gradient under the lifted restricted-time chart.
/-- On the image of a unit-time comparison chart the strict-past distinguished
potential satisfies the normalized gradient inequality, on its native slice metric. -/
theorem unit_potential_gradient_at_window_chart_image
    (full : Q.times = Iic 0) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) {a b : ℝ} (hb : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (ht : (-1 : ℝ) ∈ interior K.lim.times) (y : K.lim.Carrier) :
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let s : S.times := ⟨-1,by norm_num,full.ge (by norm_num)⟩
    let n := Module.finrank ℝ E
    let f (x : SliceManifold S.flow (-1) n) :=
      distinguishedUnitPotential n full (SliceManifold.toSlice (F := S.flow) s.2 x) - W
    ∃ x : SliceManifold S.flow (-1) n,
      SliceManifold.toSlice (F := S.flow) s.2 x = K.lim.slice ⟨-1,interior_subset ht⟩ y ∧
      normGradSqFun (SliceManifold.metric S.flow (-1) n) f x ≤ f x := by
  intro S s n f
  let R := restrictFamily P.poleRows (Ioo a b) none
  have op : IsOpen R.times := (times none).symm ▸ isOpen_Ioo
  let inc : R.times ⊆ S.times := fun _ hs => ⟨((times none).le hs).2.trans_le hb,hs.2⟩
  have left (r : R.times) : IsLeftAccumulationTime R.times r :=
    isLeftAccumulationTime_of_isOpen op r.property
  let φ := K.lim.liftTimeRestrictionOfLeftAccumulation (F := S.flow) (hJI := inc)
    (op.preimage continuous_subtype_val) left
  have tm : (-1 : ℝ) ∈ φ.openTimes :=
    ⟨interior_subset ht,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  have dim : φ.dim = n := P.original_window_convergence_chart_dimension times σ hσ K
    (interior_subset ht) (by norm_num) y
  let V : Opens K.lim.Carrier := ⊤
  let : SigmaCompactSpace V := RegularChart.sigmaCompactSpace_opens K.lim V
  let U : Opens φ.Carrier := ⊤
  let : SigmaCompactSpace U := (inferInstance : SigmaCompactSpace V)
  let e (z : U) := φ.toSliceManifold tm dim z.val
  let j := (Subtype.val : U → φ.Carrier)
  let emb := φ.toSliceManifold tm dim
  let hj := isLocalDiffeomorph_subtype_val (I := 𝓡 φ.dim) U
  let he := φ.isLocalDiffeomorph_toSliceManifold tm dim
  let hcomp := isLocalDiffeomorph_comp he hj
  let g := SliceManifold.metric S.flow (-1) n
  let m := (φ.metric (-1)).restrictOpen U
  have pull : localPullMetric g e hcomp = m := by
    change localPullMetric g (emb ∘ j) hcomp = _
    rw [← localPullMetric_comp g emb j he hj hcomp,φ.localPullMetric_sliceMetric tm dim,
      localPullMetric_subtype_val]
  let hS : S.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
  have interiorTime : (-1 : ℝ) ∈ interior S.times := by
    change (-1 : ℝ) ∈ interior (Iio 0 ∩ Q.times)
    rw [full,inter_eq_left.mpr Iio_subset_Iic_self,isOpen_Iio.interior_eq]
    norm_num
  let w (z : SliceManifold S.flow (-1) n) := -Real.log (nonterminalDensity hS S.conjugate
    (z : S.flow.regularPart)) - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1))) - W
  have same : f = w := by
    funext z
    change -Real.log (nonterminalDensity hS S.conjugate
      ⟨s,SliceManifold.toSlice (F := S.flow) s.2 z⟩) - _ - W = _
    rw [SliceManifold.mk_toSlice s.2 z]
  have sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f := by
    rw [same]
    exact ((nativeSlice_distinguished_density_positive_and_smooth S hS interiorTime n).2.2.sub
      contMDiff_const).sub contMDiff_const
  let z : U := ⟨y,mem_univ _⟩
  refine ⟨e z,rfl,?_⟩
  have transport := normGradSqFun_localPull g e hcomp f z (sm.mdifferentiableAt (by simp))
  rw [pull] at transport
  rw [← transport]
  let hR : R.times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
  let v := pullFun K.lim id (nonterminalDensity hR R.conjugate)
  let pot (q : V) := -Real.log (v (-1,q.val)) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1))) - W
  have eq : f ∘ e = pot := funext fun q =>
    (P.original_window_calibrated_unit_potential_eq_distinguished full hb (times none) σ K ht
      q.val W).symm
  change normGradSqFun m (f ∘ e) z ≤ (f ∘ e) z
  rw [eq]
  have bound := (P.tangent_regular_chart_calibrated_potential_growth hε good anchor hb times
    σ hσ K V ht (⟨y,mem_univ _⟩ : V)).2.2
  change (0 - (-1 : ℝ)) * normGradSqFun m pot z ≤ pot z at bound
  simpa only [sub_neg_eq_add,zero_add,one_mul] using bound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
