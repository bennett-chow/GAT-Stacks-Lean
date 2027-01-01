/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Observable

/-! Identify the boundary of the smooth sublevel domain with the actual quotient sphere. -/
noncomputable section
open Set Metric Manifold Filter TopologicalSpace Topology
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient E 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {u : M → ℝ}

/-- Every slicing level in the fixed inner range is exactly the indicated spherical quotient
in the original manifold. All such slices use one globally smooth function. -/
theorem IsBoundaryRadius.level_eq {r : positiveRadius}
    (H : IsBoundaryRadius Q g p e u) (hr : r.val ∈ Ioo (11 / 8 : ℝ) (13 / 8)) :
    {x | u x = r.val} = range (fun z : Q.Q => e (r,z)) := by
  ext x
  constructor
  · intro hx
    change u x = r.val at hx
    let d := (riemannianEDistOf g x p).toReal
    have h₁ : 9/8 < d := by
      by_contra! h
      have hh := H.inside x h
      linarith [hr.1]
    have h₂ : d < 15/8 := by
      by_contra! h
      have hh := H.outside x h
      linarith [hr.2]
    obtain ⟨he,_,h⟩ := H.original x ⟨h₁.le,h₂.le⟩
    have ht := (collarRadiusProfile_compare hr (e.symm x).1.val).2.mp (h.symm.trans hx)
    refine ⟨(e.symm x).2,?_⟩
    change e (r,(e.symm x).2) = x
    rw [show (r,(e.symm x).2) = e.symm x from Prod.ext (Subtype.ext ht.symm) rfl]
    exact e.right_inv he
  · rintro ⟨z,rfl⟩
    have hz : (r,z) ∈ roundShell Q (1/2) 2 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    exact (H.model _ hz).trans ((collarRadiusProfile_compare hr r.val).2.mpr rfl)

/-- The level is the frontier of the strict sublevel, and bounds a domain between the
original unit and two-balls. The angular embedding is smooth and has the subspace topology. -/
theorem IsBoundaryRadius.domain {r : positiveRadius} [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] (H : IsBoundaryRadius Q g p e u) (hr : r.val ∈ Icc (23 / 16 : ℝ) (25 / 16))
    (he : roundShell Q (1 / 2) 2 ⊆ e.source) :
    let s := {x | u x < r.val}
    let j := fun z : Q.Q => e (r,z)
    IsOpen s ∧ riemannianBallOf g p 1 ⊆ s ∧ closure s ⊆ riemannianBallOf g p 2 ∧
      frontier s = range j ∧ ContMDiff (𝓡 3) (𝓡 4) ∞ j ∧ IsEmbedding j := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  let s := {x | u x < r.val}
  let j (z : Q.Q) := e (r,z)
  have hr' : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hrz (z : Q.Q) : (r,z) ∈ roundShell Q (1/2) 2 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hOpen : IsOpen s := isOpen_lt H.smooth.continuous continuous_const
  have hj : ContMDiff (𝓡 3) (𝓡 4) ∞ j := fun z =>
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds (he (hrz z)))).comp z
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨hOpen,?_,?_,?_,hj,(hj.continuous.isClosedEmbedding ?_).isEmbedding⟩
  · rw [riemannianBallOf_eq_toPseudoMetricSpace_ball]
    intro x hx
    change dist x p < (1:ℝ) at hx
    change u x < r.val
    rw [H.inside x (by change dist x p ≤ _; linarith)]
    linarith [hr.1]
  · have hsub : closure s ⊆ {x | u x ≤ r.val} :=
      closure_minimal (fun x (hx : u x < _) => hx.le)
        (isClosed_le H.smooth.continuous continuous_const)
    rw [riemannianBallOf_eq_toPseudoMetricSpace_ball]
    intro x hx
    change dist x p < 2
    by_contra! h
    have hh := H.outside x (by change _ ≤ dist x p; linarith)
    have hle : u x ≤ r.val := hsub hx
    linarith [hr.2]
  · apply Subset.antisymm
    · exact (frontier_lt_subset_eq H.smooth.continuous continuous_const).trans (H.level_eq hr').le
    · rintro _ ⟨z,rfl⟩
      rw [hOpen.frontier_eq]
      have hval : u (j z) = r.val := (H.model _ (hrz z)).trans
        (collarRadiusProfile_middle ⟨hr'.1.le,hr'.2.le⟩)
      refine ⟨?_,fun h => (ne_of_lt (show u (j z) < r.val from h)) hval⟩
      let a (n : ℕ) := 1 / ((n:ℝ)+1)
      have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
      have hA (n : ℕ) : a n ≤ 1 := by
        dsimp [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      let t (n : ℕ) : positiveRadius := ⟨r.val - a n/64,show 0 < r.val - a n/64 by
        linarith [hr.1,hA n]⟩
      have ht (n : ℕ) : (t n).val ∈ Icc (11/8:ℝ) (13/8) := by
        exact ⟨by dsimp [t]; linarith [hr.1,hA n],by dsimp [t]; linarith [hr.2,ha n]⟩
      have hlim : Tendsto t atTop (𝓝 r) := by
        apply tendsto_subtype_rng.mpr
        change Tendsto (fun n : ℕ => r.val - a n / 64) atTop (𝓝 r.val)
        simpa only [sub_zero,zero_div] using ((tendsto_const_nhds (x := r.val)).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (64:ℝ)))
      have hez := e.contMDiffOn_toFun.continuousOn.continuousAt
        (e.open_source.mem_nhds (he (hrz z)))
      have htend := hez.tendsto.comp (hlim.prodMk_nhds (tendsto_const_nhds (x := z)))
      apply mem_closure_of_tendsto htend
      apply Eventually.of_forall
      intro n
      change u (e (t n,z)) < r.val
      have hz : (t n,z) ∈ roundShell Q (1/2) 2 := ⟨by linarith [(ht n).1],by linarith [(ht n).2]⟩
      rw [H.model _ hz,collarRadiusProfile_middle (ht n)]
      change r.val-a n/64 < r.val
      linarith [ha n]
  · intro x y hh
    exact congrArg Prod.snd (e.injOn (he (hrz x)) (he (hrz y)) hh)

end DifferentialGeometry.FourManifold
