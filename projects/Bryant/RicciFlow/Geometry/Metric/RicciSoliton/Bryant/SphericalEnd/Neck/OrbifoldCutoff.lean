/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth compact cutoffs on an isolated orbifold

In a centered orthogonal uniformizer the squared Euclidean radius is invariant
on projection fibers. A smooth bump in that variable descends, and vanishes
outside a compact subset of the chart. Finite unions of these bumps separate
each compact set from the complement of any open neighborhood.
-/

noncomputable section
open Filter Set Function Metric Manifold
open scoped Topology ContDiff Manifold

namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X]

private def Chart.radialTest (c : Chart X) (b : ContDiffBump (0 : ℝ)) (x : X) : ℝ := by
  classical
  exact if h : x ∈ range c.project then b (‖h.choose.val‖ ^ 2) else 0

private theorem Chart.radialTest_project (c : Chart X) (b : ContDiffBump (0 : ℝ)) (v : c.Domain) :
    c.radialTest b (c.project v) = b (‖v.val‖ ^ 2) := by
  classical
  have h : c.project v ∈ range c.project := mem_range_self v
  rw [Chart.radialTest, dite_eq_left h]
  obtain ⟨γ, _, hγ⟩ := (c.fibers h.choose v).mp h.choose_spec
  rw [← hγ, LinearIsometryEquiv.norm_map]

private def Chart.radialSupport (c : Chart X) (r : ℝ) : Set X :=
  c.project '' {v | ‖v.val‖ ≤ r}

private theorem Chart.isCompact_radialSupport (c : Chart X) {r : ℝ} (hr : r < c.radius) :
    IsCompact (c.radialSupport r) := by
  apply IsCompact.image _ c.continuous_project
  rw [Subtype.isCompact_iff]
  have he : (Subtype.val '' {v : c.Domain | ‖v.val‖ ≤ r}) = closedBall (0 : V) r := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, by simpa [ballOpen, dist_zero_right] using hx.trans_lt hr⟩, hx, rfl⟩
  rw [he]
  exact isCompact_closedBall _ _

private theorem Chart.radialTest_eq_zero (c : Chart X) (b : ContDiffBump (0 : ℝ))
    {r : ℝ} (hr : 0 < r) (hbr : b.rOut = r ^ 2) {x : X} (hx : x ∉ c.radialSupport r) :
    c.radialTest b x = 0 := by
  by_cases h : x ∈ range c.project
  · obtain ⟨v, rfl⟩ := h
    have hv : r < ‖v.val‖ := lt_of_not_ge (fun hle => hx ⟨v, hle, rfl⟩)
    rw [c.radialTest_project]
    apply b.zero_of_le_dist
    rw [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _), hbr]
    nlinarith [sq_nonneg (‖v.val‖ - r)]
  · simp [Chart.radialTest, h]

private theorem Atlas.radialTest_smooth [T2Space X] (A : Atlas X) (p : X)
    (b : ContDiffBump (0 : ℝ)) {r : ℝ} (hr : 0 < r) (hrc : r < (A.chart p).radius)
    (hbr : b.rOut = r ^ 2) (q : X) :
    ContMDiff model 𝓘(ℝ) ∞ ((A.chart p).radialTest b ∘ (A.chart q).project) := by
  let c := A.chart p
  intro v
  by_cases hx : (A.chart q).project v ∈ range c.project
  · obtain ⟨w, hw⟩ := hx
    obtain ⟨T⟩ := A.compatible q p v w hw.symm
    have hpull : ContMDiff model 𝓘(ℝ) ∞ (fun u : c.Domain => b (‖u.val‖ ^ 2)) :=
      (b.contDiff.comp (contDiff_norm_sq ℝ)).contMDiff.comp contMDiff_subtype_val
    have hT := T.lift.contMDiffOn.contMDiffAt (T.lift.open_source.mem_nhds T.source)
    apply (hpull.contMDiffAt.comp v hT).congr_of_eventuallyEq
    filter_upwards [T.lift.open_source.mem_nhds T.source] with z hz
    change c.radialTest b ((A.chart q).project z) = b (‖(T.lift z).val‖ ^ 2)
    rw [← T.over_base z hz, c.radialTest_project]
  · have hk : (A.chart q).project v ∉ c.radialSupport r := by
      rintro ⟨y, _, h⟩
      exact hx ⟨y, h⟩
    have hzero := (A.chart q).continuous_project.continuousAt
      ((c.isCompact_radialSupport hrc).isClosed.isOpen_compl.mem_nhds hk)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with y hy
    exact c.radialTest_eq_zero b hr hbr hy

/-- A local orbifold bump takes values in [0,1], equals one near its center,
and has compact support in the specified open set, including at singular centers. -/
theorem Atlas.exists_smooth_bump [T2Space X] (A : Atlas X) {U : Set X} (hU : IsOpen U)
    {p : X} (hp : p ∈ U) :
    ∃ φ : SmoothFunction A, (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝 p, φ x = 1) ∧ HasCompactSupport (φ : X → ℝ) ∧ tsupport φ ⊆ U := by
  let c := A.chart p
  have hc : c.project c.origin = p := A.center p
  have hu : c.origin ∈ c.project ⁻¹' U := by rwa [mem_preimage, hc]
  obtain ⟨δ, hδ, hB⟩ :=
    Metric.mem_nhds_iff.mp ((hU.preimage c.continuous_project).mem_nhds hu)
  let r := min c.radius δ / 2
  have hr : 0 < r := by dsimp [r]; positivity [c.radius_pos]
  have hrc : r < c.radius := by dsimp [r]; linarith [c.radius_pos, min_le_left c.radius δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right c.radius δ]
  let b : ContDiffBump (0 : ℝ) :=
    ⟨r ^ 2 / 2, r ^ 2, by positivity, by nlinarith [sq_pos_of_pos hr]⟩
  let φ : SmoothFunction A := ⟨c.radialTest b, A.radialTest_smooth p b hr hrc rfl⟩
  have hs : tsupport φ ⊆ c.radialSupport r :=
    closure_minimal (fun x hx => not_not.mp fun h =>
      hx (c.radialTest_eq_zero b hr (rfl : b.rOut = r ^ 2) h))
      (c.isCompact_radialSupport hrc).isClosed
  refine ⟨φ, ?_, ?_, (c.isCompact_radialSupport hrc).of_isClosed_subset (isClosed_tsupport _) hs,
    ?_⟩
  · intro x
    by_cases hx : x ∈ range c.project
    · obtain ⟨v, rfl⟩ := hx
      change c.radialTest b _ ∈ _
      rw [c.radialTest_project]
      exact ⟨b.nonneg, b.le_one⟩
    · change c.radialTest b x ∈ _
      simp [Chart.radialTest, hx]
  · rw [← hc, c.eventually_project_iff]
    have hc' : Continuous (fun v : c.Domain => ‖v.val‖ ^ 2) := by fun_prop
    have he := hc'.continuousAt (x := c.origin)
    have hone : ∀ᶠ v in 𝓝 c.origin, b (‖v.val‖ ^ 2) = 1 :=
      he.eventually (by simpa [Chart.origin] using
        (show ∀ᶠ y in 𝓝 (0 : ℝ), b y = 1 from b.eventuallyEq_one))
    filter_upwards [hone] with v hv
    exact (c.radialTest_project b v).trans hv
  · apply hs.trans
    rintro _ ⟨v, hv, rfl⟩
    apply hB
    change dist v.val 0 < δ
    rw [dist_zero_right]
    exact hv.trans_lt hrδ

/-- A compact set in an orbifold has a smooth [0,1]-valued cutoff with compact
support in any prescribed open neighborhood. The function equals one on that set. -/
theorem Atlas.exists_smooth_cutoff [T2Space X] (A : Atlas X)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : SmoothFunction A, HasCompactSupport (φ : X → ℝ) ∧ EqOn (φ : X → ℝ) 1 K ∧
      tsupport φ ⊆ U ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  classical
  choose b h01 hnear hcomp hsupp using fun p : K =>
    A.exists_smooth_bump hU (hKU p.property)
  let W (p : K) := interior {x | b p x = 1}
  have hp (p : K) : p.val ∈ W p := mem_interior_iff_mem_nhds.mpr (hnear p)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover W (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩)
  let φ : SmoothFunction A :=
    ⟨fun x => 1 - ∏ i ∈ S, (1 - b i x), fun p =>
      contMDiff_const.sub (contMDiff_finsetProd (fun i _ =>
        contMDiff_const.sub ((b i).smooth_lift p)))⟩
  let D := ⋃ i ∈ S, tsupport (b i)
  have hD : IsCompact D := S.finite_toSet.isCompact_biUnion (fun i _ => hcomp i)
  have hφD : tsupport φ ⊆ D := by
    apply closure_minimal _ hD.isClosed
    intro x hx
    by_contra h
    have hzero (i) (hi : i ∈ S) : b i x = 0 := notMem_support.mp (fun hmem =>
      h (mem_iUnion₂.mpr ⟨i, hi, subset_closure hmem⟩))
    have hprod : ∏ i ∈ S, (1 - b i x) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [hzero i hi, sub_zero]
    exact hx (by change 1 - ∏ i ∈ S, (1 - b i x) = 0; rw [hprod, sub_self])
  refine ⟨φ, hD.of_isClosed_subset (isClosed_tsupport _) hφD, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxW⟩ := mem_iUnion₂.mp (hS hx)
    have hxi : b i x = 1 := interior_subset (s := {y | b i y = 1}) hxW
    change 1 - ∏ j ∈ S, (1 - b j x) = 1
    rw [Finset.prod_eq_zero hi (sub_eq_zero.mpr hxi.symm), sub_zero]
  · exact hφD.trans (iUnion₂_subset fun i _ => hsupp i)
  · intro x
    have h0 (i) (_ : i ∈ S) : 0 ≤ 1 - b i x := sub_nonneg.mpr (h01 i x).2
    have h1 (i) (_ : i ∈ S) : 1 - b i x ≤ 1 := sub_le_self _ (h01 i x).1
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ h0 h1), sub_le_self _ (Finset.prod_nonneg h0)⟩

end BryantOrbifold
