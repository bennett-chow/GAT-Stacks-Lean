import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Smooth zero, addition and finite sums in bundles with a varying base point. -/

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞}

theorem ContMDiffWithinAt.zero_bundle
    {b : M → B} {U : Set M} {x : M} (hb : ContMDiffWithinAt IM IB n b U x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (0 : V (b y))) U x := by
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hb, ?_⟩
  let e := trivializationAt F V (b x)
  have he : ∀ᶠ y in 𝓝[U] x, b y ∈ e.baseSet :=
    hb.continuousWithinAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (b x)))
  refine (contMDiffWithinAt_const (I := IM) (I' := 𝓘(𝕜, F)) (n := n)
    (x := x) (s := U) (c := (0 : F))).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he] with y hy
    exact (e.linear 𝕜 hy).map_zero
  · exact (e.linear 𝕜 (mem_baseSet_trivializationAt F V (b x))).map_zero

theorem ContMDiffAt.zero_bundle
    {b : M → B} {x : M} (hb : ContMDiffAt IM IB n b x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (0 : V (b y))) x := by
  rw [← contMDiffWithinAt_univ] at hb ⊢
  exact hb.zero_bundle

theorem ContMDiffOn.zero_bundle
    {b : M → B} {U : Set M} (hb : ContMDiffOn IM IB n b U) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (0 : V (b y))) U :=
  fun x hx => (hb x hx).zero_bundle

theorem ContMDiff.zero_bundle
    {b : M → B} (hb : ContMDiff IM IB n b) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (0 : V (b x))) :=
  fun x => (hb x).zero_bundle

theorem ContMDiffWithinAt.add_bundle
    {b : M → B} {s t : ∀ x, V (b x)} {U : Set M} {x : M}
    (hs : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (s y)) U x)
    (ht : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (t y)) U x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (s y + t y)) U x := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hs ht ⊢
  refine ⟨hs.1, ?_⟩
  let e := trivializationAt F V (b x)
  have he : ∀ᶠ y in 𝓝[U] x, b y ∈ e.baseSet :=
    hs.1.continuousWithinAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (b x)))
  refine (hs.2.add ht.2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [he] with y hy
    exact (e.linear 𝕜 hy).map_add (s y) (t y)
  · exact (e.linear 𝕜 (mem_baseSet_trivializationAt F V (b x))).map_add (s x) (t x)

theorem ContMDiffAt.add_bundle
    {b : M → B} {s t : ∀ x, V (b x)} {x : M}
    (hs : ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (s y)) x)
    (ht : ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (t y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (s y + t y)) x := by
  rw [← contMDiffWithinAt_univ] at hs ht ⊢
  exact hs.add_bundle ht

theorem ContMDiffOn.add_bundle
    {b : M → B} {s t : ∀ x, V (b x)} {U : Set M}
    (hs : ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (s y)) U)
    (ht : ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (t y)) U) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (s y + t y)) U :=
  fun x hx => (hs x hx).add_bundle (ht x hx)

theorem ContMDiff.add_bundle
    {b : M → B} {s t : ∀ x, V (b x)}
    (hs : ContMDiff IM (IB.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (s x)))
    (ht : ContMDiff IM (IB.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (t x))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (s x + t x)) :=
  fun x => (hs x).add_bundle (ht x)

theorem ContMDiffWithinAt.sum_bundle
    {b : M → B} {U : Set M} {x : M} (hb : ContMDiffWithinAt IM IB n b U x)
    {ι : Type*} {u : ι → ∀ y, V (b y)} (S : Finset ι)
    (hu : ∀ i ∈ S, ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (u i y)) U x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (∑ i ∈ S, u i y)) U x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using hb.zero_bundle (F := F)
  | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hu i (Finset.mem_insert_self i S)).add_bundle
        (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem ContMDiffAt.sum_bundle
    {b : M → B} {x : M} (hb : ContMDiffAt IM IB n b x)
    {ι : Type*} {u : ι → ∀ y, V (b y)} (S : Finset ι)
    (hu : ∀ i ∈ S, ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (u i y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (∑ i ∈ S, u i y)) x := by
  simp only [← contMDiffWithinAt_univ] at hb hu ⊢
  exact hb.sum_bundle S hu

theorem ContMDiffOn.sum_bundle
    {b : M → B} {U : Set M} (hb : ContMDiffOn IM IB n b U)
    {ι : Type*} {u : ι → ∀ y, V (b y)} (S : Finset ι)
    (hu : ∀ i ∈ S, ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (u i y)) U) :
    ContMDiffOn IM (IB.prod 𝓘(𝕜, F)) n
      (fun y => TotalSpace.mk' F (b y) (∑ i ∈ S, u i y)) U :=
  fun x hx => (hb x hx).sum_bundle S (fun i hi => hu i hi x hx)

theorem ContMDiff.sum_bundle
    {b : M → B} (hb : ContMDiff IM IB n b)
    {ι : Type*} {u : ι → ∀ x, V (b x)} (S : Finset ι)
    (hu : ∀ i ∈ S, ContMDiff IM (IB.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (u i x))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (∑ i ∈ S, u i x)) :=
  fun x => (hb x).sum_bundle S (fun i hi => hu i hi x)

