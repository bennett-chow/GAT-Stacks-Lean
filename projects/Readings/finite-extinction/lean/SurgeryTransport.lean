/-
Copyright (c) 2026 The DifferentialGeometry contributors and Bennett Chow.
Authors: The DifferentialGeometry contributors, Bennett Chow (Codex-assisted)

Chapter 14 of the Ricci Flow Stacks Project. Save this file beside lakefile.toml
in DifferentialGeometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Run: lake lean SurgeryTransport.lean

The comparison-support and cut-cap arguments adapt results of the
DifferentialGeometry contributors. The upstream notices and Apache License,
Version 2.0, are included at the end.
-/
import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumTopology
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.Covering.Fiber.Equivalence
import DifferentialGeometry.Topology.Covering.Smooth.Manifold
import DifferentialGeometry.Topology.Homotopy.Map
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparison
import DifferentialGeometry.Topology.Manifold.BicollarComponents
import Mathlib.GroupTheory.OrderOfElement
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LoopClass
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedOrientedStage
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.Homology.CoveringTransferExact
import DifferentialGeometry.Topology.Homotopy.SphereNaturality
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.ComparisonLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.EssentialClass
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SphericalCappingCompletion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncestryCore

/-! # Fundamental groups of the components of a cut-cap trace

The compact-cover argument adapts `Topology/FiberBundle/Compact.lean`. The component
argument adapts `Topology/ThreeManifold/CutCapConnectedSumTopology.lean`.
-/

noncomputable section FiniteExtinctionSource

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.FiniteExtinction

/-- A finite-sheeted surjective cover of a compact Hausdorff space is compact.
Take finitely many compact neighborhoods inside evenly covered sets. -/
theorem compact_of_finite_cover {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] {p : E → B}
    (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hf : ∀ b, Finite (p ⁻¹' {b})) : CompactSpace E := by
  classical
  let (b : B) : Nonempty (p ⁻¹' {b}) := ⟨⟨(hs b).choose, (hs b).choose_spec⟩⟩
  let t (b : B) := (hp b).toTrivialization
  choose K hcompact hinterior hsub using fun b : B =>
    exists_compact_subset (t b).open_baseSet (hp b).mem_toTrivialization_baseSet
  have hpre (b : B) : IsCompact (p ⁻¹' K b) := by
    let : Finite (p ⁻¹' {b}) := hf b
    let F := (p ⁻¹' {b} : Set E)
    have hin : K b ×ˢ (univ : Set F) ⊆ (t b).target :=
      fun _ h => (t b).mem_target.mpr (hsub b h.1)
    have hc := ((hcompact b).prod (isCompact_univ (X := F))).image_of_continuousOn
      ((t b).toOpenPartialHomeomorph.continuousOn_symm.mono hin)
    convert hc using 1
    ext z
    constructor
    · intro hz
      have hs' : z ∈ (t b).source := (t b).mem_source.mpr (hsub b hz)
      have hzK : ((t b).toOpenPartialHomeomorph z).1 ∈ K b := by
        rw [(t b).proj_toFun z hs']
        exact hz
      exact ⟨t b z, ⟨hzK, mem_univ _⟩,
        (t b).toOpenPartialHomeomorph.left_inv hs'⟩
    · rintro ⟨⟨y, i⟩, ⟨hy, _⟩, rfl⟩
      change p ((t b).toOpenPartialHomeomorph.symm (y, i)) ∈ K b
      rwa [(t b).proj_symm_apply' (hsub b hy)]
  obtain ⟨s, _, hcover⟩ := isCompact_univ.elim_nhds_subcover K
    (fun b _ => mem_interior_iff_mem_nhds.mp (hinterior b))
  have hc := s.isCompact_biUnion fun b _ => hpre b
  have hall : (⋃ b ∈ s, p ⁻¹' K b) = univ := by
    apply eq_univ_of_forall
    intro z
    simpa only [mem_iUnion, mem_preimage] using hcover (mem_univ (p z))
  exact ⟨hall ▸ hc⟩

/-- A covering map detects based homotopies of three-cubes. The zero vertex
provides the common point on the boundary required by homotopy lifting. -/
private theorem injective_pi_three_of_cover {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) (e : E) :
    Function.Injective (homotopyGroupMapHom (N := Fin 3) ⟨p, hp.continuous⟩ e) := by
  intro a b
  induction a using Quotient.inductionOn with | h f =>
    induction b using Quotient.inductionOn with | h g =>
      intro heq
      apply Quotient.sound
      have hzero : (0 : Fin 3 → unitInterval) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
      exact (hp.homotopicRel_iff_comp ⟨0, hzero, (f.2 _ hzero).trans (g.2 _ hzero).symm⟩).mpr
        (Quotient.exact heq)

/-- A finite fundamental group gives an infinite-order class in `π₃(M, x)`.
Upstairs the orientation class has an infinite-order Hurewicz preimage. -/
theorem exists_infinite_order_pi_three (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.Carrier] (x : M.Carrier) [Finite (FundamentalGroup M.Carrier x)] :
    ∃ a : HomotopyGroup (Fin 3) M.Carrier x, Function.Injective (fun n : ℤ => a ^ n) := by
  classical
  let : Inhabited M.Carrier := ⟨x⟩
  let : LocallyPathConnectedSpace M.Carrier := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let : PathConnectedSpace M.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : SemilocallySimplyConnectedSpace M.Carrier := manifold_semilocallySimplyConnectedSpace
    (I := 𝓡 3)
  let p := (UniversalCover.proj : UniversalCover M.Carrier → M.Carrier)
  have hp : IsCoveringMap p := UniversalCover.proj_isCoveringMap
  have hs : Function.Surjective p := fun b =>
    ⟨⟨b, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x b)⟩, rfl⟩
  let : CompactSpace (UniversalCover M.Carrier) := compact_of_finite_cover hp hs fun b => by
    let : Finite (FundamentalGroup M.Carrier b) := Finite.of_equiv _
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x b).toEquiv
    let e : p ⁻¹' {b} := ⟨(hs b).choose, (hs b).choose_spec⟩
    exact Finite.of_equiv _ (UniversalCover.fibreEquivFundamentalGroup hp b e).symm
  obtain ⟨o⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected
      (M := UniversalCover M.Carrier) (E := EuclideanSpace ℝ (Fin 3)) (n := 3) (by simp)
  let e : UniversalCover M.Carrier := UniversalCover.basePoint
  let liftedOrientation := TangentOrientationSection.ofManifoldOrientation o
  let a := positiveHomotopyClass liftedOrientation e
  let φ := homotopyGroupMapHom (N := Fin 3) ⟨p, hp.continuous⟩ e
  refine ⟨φ a, ?_⟩
  intro i j hij
  apply positiveHomotopyClass_infiniteOrder liftedOrientation e
  apply injective_pi_three_of_cover hp e
  simpa only [map_zpow] using (show φ a ^ i = φ a ^ j from hij)

private theorem finite_pi_one_of_component (M : ClosedOrientedManifold 3)
    (h : ∀ K (y : (M.component K).Carrier), Finite (FundamentalGroup (M.component K).Carrier y))
    (x : M.Carrier) : Finite (FundamentalGroup M.Carrier x) := by
  have hc := h (ConnectedComponents.mk x)
  change ∀ y : M.componentSet (ConnectedComponents.mk x), Finite (FundamentalGroup _ y) at hc
  rw [M.componentSet_mk] at hc
  let := hc ⟨x, mem_connectedComponent⟩
  exact Finite.of_surjective _ (surjective_fundamentalGroup_connectedComponent x)

private theorem finite_pi_one_on_fiber {W : Type*} (V : W → Type*) [∀ w, TopologicalSpace (V w)]
    {X : Type*} [TopologicalSpace X] (D : (Σ w, V w) ≃ₜ X)
    (h : ∀ p, Finite (FundamentalGroup X p)) (w : W) (y : V w) :
    Finite (FundamentalGroup (V w) y) := by
  let e := fundamentalGroupMulEquivOfHomotopyEquiv D.toHomotopyEquiv (⟨w, y⟩ : Σ v, V v) _ rfl
  let := h (D ⟨w, y⟩)
  exact Finite.of_injective _ (e.injective.comp (injective_fundamentalGroup_sigmaMk V w y))

/-- The capped pieces occur among the free-product factors of their incoming component. -/
private theorem finite_pi_one_after_cut {M Q : ClosedOrientedManifold 3}
    (E : SphericalCutCapTransition M Q) (h : ∀ p, Finite (FundamentalGroup M.Carrier p))
    (q : Q.Carrier) : Finite (FundamentalGroup Q.Carrier q) := by
  classical
  have hc (K : ConnectedComponents E.capped.Carrier) (y : (E.capped.component K).Carrier) :
      Finite (FundamentalGroup (E.capped.component K).Carrier y) := by
    obtain ⟨H⟩ := E.nonempty_pairedBall_homeomorph
    let := E.capped.finite_components
    obtain ⟨W, _, assign, L, k, hm, _, _, ⟨J⟩⟩ :=
      PairedBallGluing.exists_finite_connectedSum_quotient E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a, t)) E.pairwise_disjoint_capComponentBallChart_image
    let factors := fun w => (L w).map E.capped.component ++
      List.replicate (k w) (sphereTwoTimesCircleLift.ulift)
    let V := fun w => (finiteConnectedSum (factors w)).Carrier
    let w := assign K
    let p := chosenPoint (finiteConnectedSum (factors w))
    let := finite_pi_one_on_fiber V (J.symm.trans H) h w p
    let xs := fun i : Fin (factors w).length => chosenPoint ((factors w).get i)
    obtain ⟨e⟩ := fundamentalGroup_finiteConnectedSum_freeProduct (factors w) xs p
    have hf (i : Fin (factors w).length) : ∀ z : ((factors w).get i).Carrier,
        Finite (FundamentalGroup ((factors w).get i).Carrier z) := by
      intro z
      let := Finite.of_injective _ (e.symm.injective.comp (Monoid.CoprodI.of_injective i))
      exact Finite.of_equiv _
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (xs i) z).toEquiv
    have hmem : E.capped.component K ∈ factors w :=
      List.mem_append_left _ (List.mem_map.mpr ⟨K, (hm w K).mpr rfl, rfl⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hfi := hf i
    rw [hi] at hfi
    exact hfi y
  let z := E.presentation.symm (Sum.inl q)
  let := finite_pi_one_of_component E.capped hc z
  let e := fundamentalGroupMulEquivOfHomotopyEquiv E.presentation.toHomeomorph.toHomotopyEquiv
    z (Sum.inl q) (E.presentation.apply_symm_apply _)
  let inclusion : C(Q.Carrier, Q.Carrier ⊕ E.discarded.Carrier) := ⟨Sum.inl, continuous_inl⟩
  let retraction : C(Q.Carrier ⊕ E.discarded.Carrier, Q.Carrier) :=
    ⟨Sum.elim id (fun _ => q), continuous_id.sumElim continuous_const⟩
  exact Finite.of_injective _ (e.symm.injective.comp
    (injective_fundamentalGroup_map_of_leftInverse inclusion retraction (fun _ => rfl) q))

/-- Every component reached by a finite cut-cap history with connected finite-π₁ input
again has finite `π₁` and an infinite-order class in `π₃`. The trace and stage
are arbitrary. No terminal extinction assumption occurs in this statement. -/
theorem retained_component_has_essential_class (T : FiniteCutCapTrace)
    [ConnectedSpace (T.stage 0).Carrier] (x : (T.stage 0).Carrier)
    [Finite (FundamentalGroup (T.stage 0).Carrier x)] (j : Fin (T.eventCount + 1))
    (K : ConnectedComponents (T.stage j).Carrier) (y : ((T.stage j).component K).Carrier) :
    Finite (FundamentalGroup ((T.stage j).component K).Carrier y) ∧
      ∃ a : HomotopyGroup (Fin 3) ((T.stage j).component K).Carrier y,
        Function.Injective (fun n : ℤ => a ^ n) := by
  let : LocallyPathConnectedSpace (T.stage 0).Carrier := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) (T.stage 0).Carrier
  let : PathConnectedSpace (T.stage 0).Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  have hstage (i : Fin (T.eventCount + 1)) :
      ∀ q, Finite (FundamentalGroup (T.stage i).Carrier q) := by
    induction i using Fin.induction with
    | zero =>
      intro q
      exact Finite.of_equiv _ (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x q).toEquiv
    | succ i ih => exact finite_pi_one_after_cut (T.transition i) ih
  let := finite_pi_one_on_fiber (fun K => ((T.stage j).component K).Carrier)
    (T.stage j).componentUnionHomeomorph (hstage j) K y
  exact ⟨inferInstance,
    exists_infinite_order_pi_three ((T.stage j).component K).toClosedOrientedManifold y⟩

end RicciFlow.Book.FiniteExtinction

end FiniteExtinctionSource

/-! # Surgery comparison maps for finite fundamental group

The separating-sphere and comparison-support constructions adapt the pinned
library's cover-cycle, exterior-region and surgery-comparison arguments.
An integral winding number rules out a nonseparating two-sided collar.
-/

noncomputable section FiniteSurgeryComparisonSource

open CategoryTheory Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace RicciFlow.Book.SurgeryComparison

private theorem cover_cycle_infinite
    {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ x₁ : X) (hx₀U : x₀ ∈ U) (hx₁U : x₁ ∈ U)
    (hx₀V : x₀ ∈ V) (hx₁V : x₁ ∈ V)
    (pU : Path (⟨x₀, hx₀U⟩ : U) ⟨x₁, hx₁U⟩)
    (pV : Path (⟨x₀, hx₀V⟩ : V) ⟨x₁, hx₁V⟩)
    (label : V → Multiplicative ℤ)
    (hlabel : ∀ (x y : ↑(U ∩ V)) (_ : Path x y),
      label ⟨x.1, x.2.2⟩ = label ⟨y.1, y.2.2⟩)
    (hne : label ⟨x₁, hx₁V⟩ * (label ⟨x₀, hx₀V⟩)⁻¹ ≠ 1) :
    ¬ Finite (FundamentalGroup X x₀) := by
  intro hfinite
  let G := Multiplicative ℤ
  let F := coverCycleLocalFunctorData U V label hlabel
  let E := F.extension hU hV hcover
  let pUA : Path x₀ x₁ := pU.map continuous_subtype_val
  let pVA : Path x₀ x₁ := pV.map continuous_subtype_val
  have hfunU := F.extension_comp_left hU hV hcover
  have hmapU := congrArg
    (fun H : CategoryTheory.Functor (FundamentalGroupoid U) (SingleObj G) =>
      H.map (Path.Homotopic.Quotient.mk pU)) hfunU
  have hfunV := F.extension_comp_right hU hV hcover
  have hmapV := congrArg
    (fun H : CategoryTheory.Functor (FundamentalGroupoid V) (SingleObj G) =>
      H.map (Path.Homotopic.Quotient.mk pV)) hfunV
  dsimp only [Functor.comp_map] at hmapU hmapV
  rw [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map] at hmapU hmapV
  dsimp only [F, coverCycleLocalFunctorData] at hmapU hmapV
  simp only [SingleObj.differenceFunctor_map, inv_one, mul_one] at hmapU hmapV
  change E.map (Path.Homotopic.Quotient.mk
      (pU.map continuous_subtype_val)) = (1 : G) at hmapU
  change E.map (Path.Homotopic.Quotient.mk
      (pV.map continuous_subtype_val)) =
    label ⟨x₁, hx₁V⟩ * (label ⟨x₀, hx₀V⟩)⁻¹ at hmapV
  change E.map (Path.Homotopic.Quotient.mk pUA) = (1 : G) at hmapU
  change E.map (Path.Homotopic.Quotient.mk pVA) =
    label ⟨x₁, hx₁V⟩ * (label ⟨x₀, hx₀V⟩)⁻¹ at hmapV
  let q : FundamentalGroup X x₀ :=
    (Path.Homotopic.Quotient.mk pVA) ≫ (Groupoid.inv (Path.Homotopic.Quotient.mk pUA))
  let w : FundamentalGroup X x₀ →* Multiplicative ℤ := E.mapEnd _
  have ht : IsOfFinOrder (w q) := by
    obtain ⟨n, hn, hq⟩ := (isOfFinOrder_of_finite q).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hq, map_one]⟩
  apply hne
  have hzero : E.map (X := FundamentalGroupoid.mk x₀) (Y := FundamentalGroupoid.mk x₀) q =
      (1 : Multiplicative ℤ) := ht.eq_one'
  dsimp only [q] at hzero
  simp only [E.map_comp, Groupoid.inv_eq_inv, Functor.map_inv, hmapU, hmapV,
    SingleObj.comp_as_mul, SingleObj.inv_as_inv] at hzero
  change (1 : Multiplicative ℤ)⁻¹ * _ = 1 at hzero
  simpa only [inv_one, one_mul] using hzero

/-- A two-sided collared hypersurface separates if the ambient fundamental group is finite. -/
theorem collar_separates_of_finite_pi_one {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] {e : S → X} (h : TwoSidedCollar e)
    [CompactSpace S] [Nonempty S] [T2Space X] [LocallyPathConnectedSpace X]
    (finiteGroup : ∀ x : X, Finite (FundamentalGroup X x)) :
    ¬ IsConnected h.complement := by
  intro hconnected
  let _ : ConnectedSpace h.complement := isConnected_iff_connectedSpace.mp hconnected
  let _ : LocallyPathConnectedSpace h.complement := h.isOpen_complement.locallyPathConnectedSpace
  let _ : PathConnectedSpace h.complement := PathConnectedSpace.of_locallyPathConnectedSpace
  let s : S := Classical.choice inferInstance
  let x₀ : X := h.toFun (s, -1)
  let x₁ : X := h.toFun (s, 1)
  have hx₀U : x₀ ∈ h.complement := h.toFun_mem_complement_of_ne_zero s (by norm_num)
  have hx₁U : x₁ ∈ h.complement := h.toFun_mem_complement_of_ne_zero s (by norm_num)
  have hx₀V : x₀ ∈ h.range := ⟨(s, -1), rfl⟩
  have hx₁V : x₁ ∈ h.range := ⟨(s, 1), rfl⟩
  let pU : Path (⟨x₀, hx₀U⟩ : h.complement) ⟨x₁, hx₁U⟩ :=
    PathConnectedSpace.somePath _ _
  let pV : Path (⟨x₀, hx₀V⟩ : h.range) ⟨x₁, hx₁V⟩ := h.verticalPath s
  have htime₀ : h.time ⟨x₀, hx₀V⟩ = -1 := by
    change h.time ⟨h.toFun (s, -1), _⟩ = -1
    exact h.time_mk (s, -1)
  have htime₁ : h.time ⟨x₁, hx₁V⟩ = 1 := by
    change h.time ⟨h.toFun (s, 1), _⟩ = 1
    exact h.time_mk (s, 1)
  let label (y : h.range) : Multiplicative ℤ :=
    if h.sideLabel y = 1 then 1 else Multiplicative.ofAdd 1
  apply cover_cycle_infinite h.complement h.range h.isOpen_complement h.isOpen_range
    h.complement_union_range x₀ x₁ hx₀U hx₁U hx₀V hx₁V pU pV label
    (fun x y p => by simp only [label, h.sideLabel_constant_on_overlap_path x y p])
    _ (finiteGroup x₀)
  simp [label, TwoSidedCollar.sideLabel, htime₀, htime₁]

private theorem exists_sphericalSide_of_finite (P : OrientedThreeStage.{u})
    [ConnectedSpace P.Carrier]
    (finiteGroup : ∀ x : P.Carrier, Finite (FundamentalGroup P.Carrier x))
    (C : SmoothSphericalRegion P) (b : C.Boundary) :
    Nonempty (SphericalSide C b) := by
  classical
  let : LocallyPathConnectedSpace P.Carrier :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace P.Carrier
  let : LocallyConnectedSpace P.Carrier :=
    ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier
  obtain ⟨h⟩ := DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (fun y : Sphere 2 => (C.sphere b y).1) (C.sphere_smooth b)
  let n := h.toTwoSidedCollar
  have sep := collar_separates_of_finite_pi_one n finiteGroup
  have hBopen : IsOpen n.negativeSide := n.isOpen_negativeSide
  have hDopen : IsOpen n.positiveSide := n.isOpen_positiveSide
  have hBconn : IsConnected n.negativeSide :=
    isConnected_connectedComponent.image (Subtype.val : n.complement → P.Carrier)
      continuous_subtype_val.continuousOn
  have hDconn : IsConnected n.positiveSide :=
    isConnected_connectedComponent.image (Subtype.val : n.complement → P.Carrier)
      continuous_subtype_val.continuousOn
  have hBsub : n.negativeSide ⊆
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := n.negativeSide_subset_complement
  have hDsub : n.positiveSide ⊆
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := n.positiveSide_subset_complement
  have hBdisj : Disjoint n.negativeSide n.positiveSide :=
    n.disjoint_negativeSide_positiveSide_of_disconnected sep
  have hunionSplit : n.complement = n.negativeSide ∪ n.positiveSide :=
    n.complement_eq_negativeSide_union_positiveSide
  have hunion : n.negativeSide ∪ n.positiveSide =
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := hunionSplit.symm
  have hunionComm : n.positiveSide ∪ n.negativeSide =
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := by
    rw [Set.union_comm]; exact hunion
  have hBcl : closure n.negativeSide =
      n.negativeSide ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
    n.closure_negativeSide_of_disconnected sep
  have hDcl : closure n.positiveSide =
      n.positiveSide ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
    n.closure_positiveSide_of_disconnected sep
  have hsplit : C.interiorImage ⊆ n.negativeSide ∨ C.interiorImage ⊆ n.positiveSide :=
    interiorImage_subset_side_of_union P C b hBopen hDopen hBdisj hunionSplit
  have hregion : ∀ S T : Set P.Carrier, Disjoint S T →
      closure T = T ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1) →
      S ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ →
      C.interiorImage ⊆ T → Disjoint S C.region := by
    intro S T hST hTcl hSsub hW
    refine Set.disjoint_left.mpr fun z hzS hzR => ?_
    have hcl : C.region ⊆ closure T := by
      rw [← C.closure_interiorImage_eq_region]
      exact closure_mono hW
    rw [hTcl] at hcl
    rcases hcl hzR with hzT | hzrange
    · exact hST.le_bot ⟨hzS, hzT⟩
    · exact hSsub hzS hzrange
  rcases hsplit with hW | hW
  · refine ⟨SphericalSide.mk n.positiveSide n.negativeSide hDopen hBopen hDconn hBconn
      hBdisj.symm (hregion n.positiveSide n.negativeSide hBdisj.symm hBcl hDsub hW) hunionComm
      hDcl hBcl hW⟩
  · refine ⟨SphericalSide.mk n.negativeSide n.positiveSide hBopen hDopen hBconn hDconn
      hBdisj (hregion n.negativeSide n.positiveSide hBdisj hDcl hBsub hW) hunion
      hBcl hDcl hW⟩


private theorem exists_exteriorRegions_of_finite (P : OrientedThreeStage.{u})
    [ConnectedSpace P.Carrier]
    (finiteGroup : ∀ x : P.Carrier, Finite (FundamentalGroup P.Carrier x))
    (C : SmoothSphericalRegion P) :
    Nonempty (ExteriorRegions C) := by
  classical
  let : LocallyConnectedSpace P.Carrier :=
    ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier
  let side (b : C.Boundary) := Classical.choice (exists_sphericalSide_of_finite P finiteGroup C b)
  refine rfs_exterior_branches_of_boundary_sides P C
    (fun b => (side b).outer)
    (fun b => (side b).isOpen_outer)
    (fun b => (side b).isConnected_outer)
    (fun b => Set.disjoint_iff_inter_eq_empty.mp (side b).disjoint_outer_region)
    (fun b => (side b).closure_outer) ?_ ?_
  · intro b x
    exact SphereSeparation.exists_embeddedSphereSideNormalChart_of_isOpen_side
      (C.sphere_smooth b) (side b).isOpen_outer
      (side b).isOpen_inner (side b).outer_subset_compl
      (side b).disjoint_outer_inner (side b).union_eq_compl
      (side b).closure_outer (side b).closure_inner x
  · refine DifferentialGeometry.Topology.union_iUnion_closure_eq_univ_of_local_side
      (fun b => Set.range (fun y : Sphere 2 => (C.sphere b y).1))
      (fun b => (side b).outer) C.region C.compact.isClosed C.connected.nonempty
      C.frontier_subset_spheres (fun b => (side b).isOpen_outer) ?_ ?_
    · intro b z hz
      rw [(side b).closure_outer] at hz
      rcases hz.1 with h | h
      · exact h
      · obtain ⟨y, hy⟩ := h
        exact absurd (hy ▸ (C.sphere b y).2) hz.2
    · intro b p hp
      obtain ⟨y, rfl⟩ := hp
      exact (side b).exists_nhds_inter_compl_region_subset y


variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

private theorem comparison_support_of_finite_region_data
    (finiteGroup : ∀ x : (G.Parent c).Carrier, Finite (FundamentalGroup (G.Parent c).Carrier x))
    (S : SmoothSphericalRegion (G.Parent c))
    (hregion : S.region = Set.range (G.transition.childCoreIntoParent c) ∪
      ⋃ b, Set.range (G.collarMap c b))
    (hlabel : G.ChildBoundary c ≃ S.Boundary)
    (hboundary : ∀ b : G.ChildBoundary c,
      (Subtype.val : S.region → (G.Parent c).Carrier) '' Set.range (S.sphere (hlabel b)) =
        Set.range (fun y : Sphere 2 => G.collarMap c b
          (y, ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩))) :
    Nonempty (G.ComparisonSupport c) := by
  let : ConnectedSpace (G.Parent c).Carrier :=
    (H.stage i.castSucc).component_connected (G.transition.childParent c)
  exact ⟨{
     level := G.comparisonLevel c
     level_lower := G.comparisonLevel_lower c
     level_below_tip := G.comparisonLevel_below_tip c
     level_negative := G.comparisonLevel_negative c
     collarParameter := G.collarParameter c
     collarParameter_eq := G.collarParameter_apply c
     collar := G.collarMap c
     collar_eq := G.collarMap_apply c
     collar_core_intersection := G.collarMap_inter_childCore_range_of_subset_ne_zero c (by
       intro b y t ht
       by_contra hne
       obtain ⟨z, hz⟩ := ht
       have hzval : (z.1.1 : (H.stage i.castSucc).Carrier) =
           ((G.static b.1).neck.chart (G.collarParameter c b (y, t)).1).1 := by
         have h1 : (G.transition.childCoreIntoParent c z).1 = (G.collarMap c b (y, t)).1 :=
           congrArg Subtype.val hz
         exact h1.trans (G.collarMap_apply c b (y, t))
       have hneg : (G.collarParameter c b (y, t)).1.1.2 < 0 := by
         rw [G.collarParameter_apply c b (y, t)]
         exact lt_of_le_of_ne t.2.2 hne
       exact G.staticNeckChart_ne_childCore_of_coordinate_negative b.1 c b.2
         (G.collarParameter c b (y, t)).1 hneg z hzval.symm)
     collar_disjoint := G.collarMap_pairwise_disjoint c
     support := S
     support_eq := hregion
     support_terminal := G.support_terminal_of_region c S hregion
     boundaryLabel := hlabel
     boundary_eq := hboundary
     exterior := Classical.choice (exists_exteriorRegions_of_finite (G.Parent c) finiteGroup S)
     localCollapse := G.localCollapseMap c
     localCollapse_eq := fun _ _ => rfl
     tip := G.tipPoint c
     tip_eq := fun _ => rfl }⟩

/-- The retained region and its collars give a comparison support on a finite-π₁ parent. -/
theorem comparison_support_of_finite
    (finiteGroup : ∀ x : (G.Parent c).Carrier, Finite (FundamentalGroup (G.Parent c).Carrier x)) :
    Nonempty (G.ComparisonSupport c) := by
  obtain ⟨S, hlabel, hregion, hboundary⟩ := G.exists_smoothSphericalRegion_supportRegion c
  exact comparison_support_of_finite_region_data G c finiteGroup S hregion hlabel hboundary


end RicciFlow.Book.SurgeryComparison

end FiniteSurgeryComparisonSource

/-!
# A nonzero-degree map carries the original nonzero three-dimensional class forward

A finite covering detects the Hurewicz image of the given class. The transfer
establishes nonzero degree for its projection, without requiring a choice of sign
for that degree. Applying naturality to the surgery map then detects the transported class.
The compact-neighborhood argument for finite covers is adapted from
`Topology/FiberBundle/Compact.lean` by the DifferentialGeometry contributors (Apache 2.0).
-/

noncomputable section SurgeryClassTransportSource

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology CategoryTheory
open DifferentialGeometry.Geometry.Riemannian.Topology DifferentialGeometry.Homology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology Simplicial

namespace RicciFlow.Book.SurgeryClassTransport

universe u

private abbrev chainCoefficients : ModuleCat.{u} ℤ :=
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.integralCoefficients.{u}

/-- A based sphere with simply connected domain lifts after fixing its lifted basepoint. -/
private theorem surjective_higher_homotopy_of_cover (n : ℕ)
    [SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)]
    [LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)]
    {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] (p : C(E, B)) (hp : IsCoveringMap p) (e : E) :
    Function.Surjective (basedHomotopyMap (N := Fin (n + 1)) p e) := by
  intro a
  induction a using Quotient.inductionOn with | h γ =>
    let f := genLoopSphereHomeomorph n (p e) γ
    obtain ⟨g, ⟨hg, hproj⟩, _⟩ := hp.existsUnique_continuousMap_lifts f.val
      (cubeSphereBasepoint n) e f.property.symm
    let β := (genLoopSphereHomeomorph n e).symm ⟨g, hg⟩
    refine ⟨Quotient.mk _ β, congrArg (Quotient.mk _) ?_⟩
    apply (genLoopSphereHomeomorph n (p e)).injective
    apply Subtype.ext
    change (genLoopSphereHomeomorph n (p e) (genLoopBasedMap p e (p e) rfl β)).val = f.val
    rw [genLoopSphereHomeomorph_natural]
    change p.comp ((genLoopSphereHomeomorph n e)
      ((genLoopSphereHomeomorph n e).symm ⟨g, hg⟩)).val = _
    rw [Homeomorph.apply_symm_apply]
    exact ContinuousMap.ext (congrFun hproj)

/-- Pushing down the sum of all lifts counts each simplex once per sheet. -/
private theorem transfer_comp_projection {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : IsCoveringMap p) (hf : ∀ b, (p ⁻¹' {b}).Finite)
    (d : ℕ) (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) :
    singularTransfer (C := ModuleCat.{u} ℤ) p hp hf chainCoefficients.{u} ≫
      SSet.chainComplexMap (TopCat.toSSet.map p) chainCoefficients.{u} =
      d • 𝟙 ((TopCat.toSSet.obj B).chainComplex chainCoefficients.{u}) := by
  classical
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro σ
  let := finite_singularSimplex_lifts p hp hf σ
  let : Fintype (SingularSimplexLifts p σ) := Fintype.ofFinite _
  have hcard : Fintype.card (SingularSimplexLifts p σ) = d := by
    rw [← Nat.card_eq_fintype_card, natCard_singularSimplex_lifts p hp, hd]
  change _ ≫ (singularTransferMap p hp hf chainCoefficients.{u} n ≫ _) = _
  rw [← Category.assoc, ι_singularTransferMap, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
  have hlift (τ : SingularSimplexLifts p σ) :
      (TopCat.toSSet.map p).app _ τ.val = σ := τ.property
  simp only [SSet.ι_chainComplexMap_f, hlift, Finset.sum_const, Finset.card_univ, hcard]
  simp

/-- The image of homology pushforward contains `d` times every class of the base. -/
private theorem exists_pushforward_eq_sheet_multiple {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] (p : C(E, B)) (hp : IsCoveringMap p) (hf : ∀ b, (p ⁻¹' {b}).Finite)
    (d : ℕ) (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (z : IntegralHomology B 3) :
    ∃ c : IntegralHomology E 3, integralHomologyMap 3 p c = d • z := by
  let tr := singularTransfer (C := ModuleCat.{u} ℤ) (TopCat.ofHom p) hp hf chainCoefficients.{u}
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 3
  refine ⟨H.map tr z, ?_⟩
  have he := congrArg H.map (transfer_comp_projection (TopCat.ofHom p) hp hf d hd)
  rw [Functor.map_comp, Functor.map_nsmul, H.map_id] at he
  exact congrArg (fun α => α z) he

/-- A nonzero-degree map between closed oriented connected 3-manifolds is injective on H₃. -/
private theorem injective_top_homology {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ M]
    [IsManifold ThreeModel ∞ N] [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [ConnectedSpace M] [ConnectedSpace N] (oM : TangentOrientationSection M)
    (oN : TangentOrientationSection N) (f : C(M, N)) (hd : orientedDegree oM oN f ≠ 0) :
    Function.Injective (integralHomologyMap 3 f) := by
  intro a b hab
  obtain ⟨i, rfl⟩ := (fundamentalClass_generator oM).surjective a
  obtain ⟨j, rfl⟩ := (fundamentalClass_generator oM).surjective b
  simp only [map_zsmul, orientedDegree_spec oM oN f, smul_smul] at hab
  have h := (fundamentalClass_generator oN).injective hab
  exact congrArg (fun n : ℤ => n • fundamentalClass oM) (mul_right_cancel₀ hd h)

/-- On a closed connected oriented 3-manifold with finite fundamental group, `π₂` vanishes
and the integral Hurewicz homomorphism in degree three is injective. -/
theorem finite_cover_hurewicz (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]
    (x : M.Carrier) [Finite (FundamentalGroup M.Carrier x)] :
    Subsingleton (HomotopyGroup (Fin 2) M.Carrier x) ∧ Function.Injective (hurewiczThree x) := by
  classical
  let : Inhabited M.Carrier := ⟨x⟩
  let : LocallyPathConnectedSpace M.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let : PathConnectedSpace M.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : SemilocallySimplyConnectedSpace M.Carrier :=
    manifold_semilocallySimplyConnectedSpace (I := 𝓡 3)
  let p : C(UniversalCover M.Carrier, M.Carrier) :=
    ⟨UniversalCover.proj, UniversalCover.proj_continuous⟩
  have hp : IsCoveringMap p := UniversalCover.proj_isCoveringMap
  have hs : Function.Surjective p := fun b =>
    ⟨⟨b, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x b)⟩, rfl⟩
  let d := Nat.card (FundamentalGroup M.Carrier x)
  have hpos : 0 < d := Nat.card_pos
  have equivFiber (b : M.Carrier) : (p ⁻¹' {b}) ≃ FundamentalGroup M.Carrier x :=
    (UniversalCover.fibreEquivFundamentalGroup hp b ⟨(hs b).choose, (hs b).choose_spec⟩).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected b x).toEquiv
  have hf (b : M.Carrier) : Finite (p ⁻¹' {b}) := Finite.of_equiv _ (equivFiber b).symm
  let : CompactSpace (UniversalCover M.Carrier) :=
    RicciFlow.Book.FiniteExtinction.compact_of_finite_cover hp hs hf
  obtain ⟨o⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected
      (M := UniversalCover M.Carrier) (E := EuclideanSpace ℝ (Fin 3)) (n := 3) (by simp)
  let oU := TangentOrientationSection.ofManifoldOrientation o
  let oM := TangentOrientationSection.ofManifoldOrientation M.orientation
  -- The transfer sends the fundamental class downstairs to a class whose image is d[M].
  have hdeg : orientedDegree oU oM p ≠ 0 := by
    intro hzero
    obtain ⟨c, hc⟩ := exists_pushforward_eq_sheet_multiple p hp
      (fun b => Set.finite_coe_iff.mp (hf b)) d (fun b => Nat.card_congr (equivFiber b))
      (fundamentalClass oM)
    obtain ⟨i, rfl⟩ := (fundamentalClass_generator oU).surjective c
    rw [map_zsmul, orientedDegree_spec oU oM, hzero, zero_smul, zsmul_zero] at hc
    have h : (0 : ℤ) • fundamentalClass oM = (d : ℤ) • fundamentalClass oM := by
      simpa using hc
    have hd := (fundamentalClass_generator oM).injective h
    omega
  let e : UniversalCover M.Carrier := UniversalCover.basePoint
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1) :=
    sphereTwoSimplyConnectedSpace
  let : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) SphereTwo
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 2))) 1) :=
    sphereThreeSimplyConnectedSpace
  let : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 2))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  constructor
  · let := (rfs_homotopy_groups e).1
    exact (surjective_higher_homotopy_of_cover 1 p hp e).subsingleton
  · intro a b hab
    obtain ⟨a', rfl⟩ := surjective_higher_homotopy_of_cover 2 p hp e a
    obtain ⟨b', rfl⟩ := surjective_higher_homotopy_of_cover 2 p hp e b
    apply congrArg (basedHomotopyMap p e)
    apply (rfs_homotopy_groups e).2.injective
    apply injective_top_homology oU oM p hdeg
    change hurewiczThree (p e) (basedHomotopyMap p e a') =
      hurewiczThree (p e) (basedHomotopyMap p e b') at hab
    simpa only [hurewiczThree_natural] using hab

/-- For every specified nonzero class `ξ`, its image under this particular nonzero-degree
map is nonzero. This includes degree-one maps to retained surgery components. -/
-- BEGIN READER map_ne_one_of_degree_ne_zero
theorem map_ne_one_of_degree_ne_zero (M N : ClosedOrientedManifold.{u} 3)
    [ConnectedSpace M.Carrier] [ConnectedSpace N.Carrier] (f : C(M.Carrier, N.Carrier))
    (hd : orientedDegree (TangentOrientationSection.ofManifoldOrientation M.orientation)
      (TangentOrientationSection.ofManifoldOrientation N.orientation) f ≠ 0)
    (x : M.Carrier) [Finite (FundamentalGroup M.Carrier x)]
    (ξ : HomotopyGroup (Fin 3) M.Carrier x) (hξ : ξ ≠ 1) :
    basedHomotopyMap f x ξ ≠ 1 := by
  intro heq
  apply hξ
  apply (finite_cover_hurewicz M x).2
  apply injective_top_homology _ _ f hd
  rw [← hurewiczThree_natural, heq, hurewiczThree_one, hurewiczThree_one, map_zero]
-- END READER map_ne_one_of_degree_ne_zero

end RicciFlow.Book.SurgeryClassTransport

end SurgeryClassTransportSource

/-!
# The disk width of a transported class

The sphere family consists of contractible loops. Forgetting the based condition
on a sphere is compatible with pushing the family through a continuous map.
For a Lipschitz map the pinned library estimates filling disks and regularizes
the composed families before taking the min–max. The path-of-basepoints argument adapts
the sphere factor and cube transport constructions of the DifferentialGeometry contributors in the
Apache 2.0 licensed library’s
`Surgery/Topology/FreeLoopClass.lean` and `Topology/Homotopy/ExtensionUniqueness.lean`.
-/

noncomputable section SurgeryWidthTransportSource

open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Surgery.Topology Extinction.Width

namespace RicciFlow.Book.SurgeryWidthTransport

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem contractible_of_joined {c d : ContinuousFreeLoop X} (p : Joined c d)
    (hc : IsContractibleLoop c) : IsContractibleLoop d := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨x, ((DifferentialGeometry.Topology.homotopic_iff_joined c d).mpr p).symm.trans hx⟩

/-- A homotopy between families of contractible loops stays in that component. -/
private theorem inclusion_injective :
    Function.Injective (FreeHomotopyClass.map (contractibleLoopInclusion (X := X)) :
      FreeContractibleSphereClass X → FreeSphereClass X) := by
  intro ξ ζ
  induction ξ using Quotient.inductionOn with
  | h a =>
    induction ζ using Quotient.inductionOn with
    | h b =>
      intro hab
      obtain ⟨H⟩ := (FreeHomotopyClass.mk_eq_mk_iff _ _).mp hab
      have hctr (t : unitInterval) (z : Sphere 2) : IsContractibleLoop (H (t, z)) := by
        have hpath : Joined (0 : unitInterval) t :=
          ⟨⟨⟨fun s => s * t, continuous_id.mul continuous_const⟩, zero_mul t, one_mul t⟩⟩
        have hp := hpath.map
          (H.continuous.comp (continuous_id.prodMk (continuous_const (y := z))))
        apply contractible_of_joined hp
        change IsContractibleLoop (H (0, z))
        rw [H.apply_zero]
        exact (a z).2
      exact (FreeHomotopyClass.mk_eq_mk_iff a b).mpr ⟨{
        toFun := fun p => ⟨H p, hctr p.1 p.2⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun z => Subtype.ext (H.apply_zero z)
        map_one_left := fun z => Subtype.ext (H.apply_one z) }⟩

private theorem disk_family_exists (x : X)
    (b : HomotopyGroup (Fin 2) (ContinuousFreeLoop X) (constantLoops x)) :
    ∃ ξ : FreeContractibleSphereClass X,
      FreeHomotopyClass.map contractibleLoopInclusion ξ =
        forgetBasedSphere (constantLoops x) b := by
  induction b using Quotient.inductionOn with
  | h c =>
    let : PathConnectedSpace (Sphere 2) := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    have hbase : sphereFactor c (sphereCubeParameter 0) = constantLoops x :=
      (DFunLike.congr_fun (sphereFactor_eq c) 0).trans (c.property 0 ⟨0, Or.inl rfl⟩)
    have hctr (z : Sphere 2) : IsContractibleLoop (sphereFactor c z) := by
      apply contractible_of_joined ((PathConnectedSpace.joined (sphereCubeParameter 0) z).map
        (sphereFactor c).continuous)
      rw [hbase]
      exact isContractibleLoop_constant x
    let Γ : ContractibleSphereFamily X :=
      ⟨fun z => ⟨sphereFactor c z, hctr z⟩, (sphereFactor c).continuous.subtype_mk _⟩
    exact ⟨FreeHomotopyClass.mk Γ, rfl⟩

/-- The free sphere family of contractible loops associated to the given element of π₃. -/
def diskSweepoutClass (x : X) (a : HomotopyGroup (Fin 3) X x) : FreeContractibleSphereClass X :=
  (disk_family_exists x (freeLoopAdjunction x a)).choose

theorem diskSweepoutClass_inclusion (x : X) (a : HomotopyGroup (Fin 3) X x) :
    FreeHomotopyClass.map contractibleLoopInclusion (diskSweepoutClass x a) =
      forgetBasedSphere (constantLoops x) (freeLoopAdjunction x a) :=
  (disk_family_exists x (freeLoopAdjunction x a)).choose_spec

/-- Postcomposition carries the family of α to the family of the induced class f∗α. -/
theorem diskSweepoutClass_natural (f : C(X, Y)) (x : X) (a : HomotopyGroup (Fin 3) X x) :
    FreeHomotopyClass.map (contractibleLoopPostcompose f) (diskSweepoutClass x a) =
      diskSweepoutClass (f x) (basedHomotopyMap f x a) := by
  apply inclusion_injective
  rw [← FreeHomotopyClass.map_comp, diskSweepoutClass_inclusion]
  change FreeHomotopyClass.map ((loopPostcompose f).comp contractibleLoopInclusion)
    (diskSweepoutClass x a) = _
  rw [FreeHomotopyClass.map_comp, diskSweepoutClass_inclusion,
    forgetBasedSphere_natural, freeLoopAdjunction_natural]
  rfl

/-- An unbased contraction of a based sphere forces the based class to be trivial.
The homotopy traces a path of basepoints; transport along it also carries a
constant sphere to a constant sphere. -/
theorem based_trivial_of_free_constant {Z : Type u} [TopologicalSpace Z]
    (x y : Z) (b : HomotopyGroup (Fin 2) Z x)
    (h : forgetBasedSphere x b = FreeHomotopyClass.mk (ContinuousMap.const (Sphere 2) y)) :
    b = 1 := by
  induction b using Quotient.inductionOn with
  | h c =>
    obtain ⟨H⟩ := ((FreeHomotopyClass.mk_eq_mk_iff _ _).mp h).symm
    have hz : (0 : Fin 2 → unitInterval) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
    have hc (v : Fin 2 → unitInterval) : sphereFactor c (sphereCubeParameter v) = c.val v :=
      DFunLike.congr_fun (sphereFactor_eq c) v
    let p : Path y x := (H.evalAt (sphereCubeParameter 0)).cast rfl
      ((hc 0).trans (c.property 0 hz)).symm
    let F : C(unitInterval × (Fin 2 → unitInterval), Z) :=
      ⟨fun q => H (q.1, sphereCubeParameter q.2),
        H.continuous.comp (continuous_fst.prodMk
          (sphereCubeParameter.continuous.comp continuous_snd))⟩
    have hmove := DifferentialGeometry.Topology.genLoopTransport_extension_unique 1 p
      (GenLoop.const (x := y)) c F (fun v => H.apply_zero _) (fun v => (H.apply_one _).trans (hc v))
      (fun t v hv => by
        change H (t, sphereCubeParameter v) = H (t, sphereCubeParameter 0)
        have hpt : sphereCubeParameter v = sphereCubeParameter 0 := by
          apply Subtype.ext
          change sphereCubeVector v = sphereCubeVector 0
          simp [sphereCubeVector, hv, hz]
        rw [hpt])
    let G : C(unitInterval × (Fin 2 → unitInterval), Z) := p.toContinuousMap.comp ContinuousMap.fst
    have hconst := DifferentialGeometry.Topology.genLoopTransport_extension_unique 1 p
      (GenLoop.const (x := y)) (GenLoop.const (x := x)) G (fun _ => p.source)
      (fun _ => p.target) (fun _ _ _ => rfl)
    exact Quotient.sound (hmove.trans hconst.symm)

/-- If π₂ vanishes and α is nonzero, the associated class cannot be represented by a
family of constant loops, even with free basepoints. This is the essentiality used in
the smooth width estimate. -/
theorem diskSweepoutClass_essential (x : X) (a : HomotopyGroup (Fin 3) X x)
    (hπ₂ : ∀ y : X, Subsingleton (HomotopyGroup (Fin 2) X y)) (ha : a ≠ 1) :
    Extinction.Families.IsEssentialFamilyClass (diskSweepoutClass x a) := by
  apply Extinction.Families.isEssentialFamilyClass_of_pi2_zero hπ₂
  intro y hy
  have h := congrArg (FreeHomotopyClass.map contractibleLoopInclusion) hy
  rw [diskSweepoutClass_inclusion] at h
  have hfree := based_trivial_of_free_constant (constantLoops x) (constantLoops y)
    (freeLoopAdjunction x a) h
  let : Subsingleton (HomotopyGroup (Fin 2) X x) := hπ₂ x
  apply ha
  apply (freeLoopAdjunctionEquiv x).injective
  exact hfree.trans (map_one (freeLoopAdjunctionEquiv x)).symm

/-- Homotopic comparison maps give the same child class, including when their
values at the marked point differ. -/
theorem diskSweepoutClass_eq_of_homotopic (f k : C(X, Y)) (hk : k.Homotopic f)
    (x : X) (a : HomotopyGroup (Fin 3) X x) :
    diskSweepoutClass (k x) (basedHomotopyMap k x a) =
      diskSweepoutClass (f x) (basedHomotopyMap f x a) := by
  rw [← diskSweepoutClass_natural, ← diskSweepoutClass_natural]
  obtain ⟨H⟩ := hk
  have heq (ξ : FreeContractibleSphereClass X) :
      FreeHomotopyClass.map (contractibleLoopPostcompose k) ξ =
        FreeHomotopyClass.map (contractibleLoopPostcompose f) ξ := by
    induction ξ using Quotient.inductionOn with
    | h Γ =>
      apply (FreeHomotopyClass.mk_eq_mk_iff _ _).mpr
      refine ⟨{ toFun := fun p => contractibleLoopPostcompose (H.curry p.1) (Γ p.2)
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_ }⟩
      · apply Continuous.subtype_mk
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_eval.comp (((contractibleLoopInclusion.comp Γ).continuous.comp
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
      · intro z
        apply Subtype.ext
        exact ContinuousMap.ext fun θ => H.apply_zero _
      · intro z
        apply Subtype.ext
        exact ContinuousMap.ext fun θ => H.apply_one _
  exact heq _

variable [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ThreeSpace Y] [IsManifold ThreeModel ∞ Y] [T2Space Y]
  [CompactSpace Y] [ConnectedSpace Y]

/-- An L-Lipschitz map multiplies the width of the transported class by at most L². -/
theorem transported_width_le (g : SmoothRiemannianMetric ThreeModel X)
    (h : SmoothRiemannianMetric ThreeModel Y) (f : C(X, Y)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (x : X) (a : HomotopyGroup (Fin 3) X x) :
    classWidth h (diskSweepoutClass (f x) (basedHomotopyMap f x a)) ≤
      (L : ℝ) ^ 2 * classWidth g (diskSweepoutClass x a) := by
  rw [← diskSweepoutClass_natural]
  exact rfs_width_lipschitz g h f L hf (diskSweepoutClass x a)

/-- As the distortion of the comparison map tends to one from the incoming side,
the width of that very class cannot jump up at the surgery time. -/
theorem transported_width_le_liminf (g : ℝ → SmoothRiemannianMetric ThreeModel X)
    (h : SmoothRiemannianMetric ThreeModel Y) (f : C(X, Y))
    (x : X) (a : HomotopyGroup (Fin 3) X x) {τ : ℝ} (ell : ℝ → ℝ)
    (hell : Tendsto ell (𝓝[<] τ) (𝓝 1))
    (hlip : ∀ᶠ s in 𝓝[<] τ, 0 ≤ ell s ∧ ∀ p q,
      riemannianEDistOf h (f p) (f q) ≤ ENNReal.ofReal (ell s) * riemannianEDistOf (g s) p q) :
    ENNReal.ofReal (classWidth h (diskSweepoutClass (f x) (basedHomotopyMap f x a))) ≤
      liminf (fun s => ENNReal.ofReal (classWidth (g s) (diskSweepoutClass x a))) (𝓝[<] τ) :=
  classWidth_le_liminf_of_lipschitzComparison g h _ _ (fun _ => f) ell hell
    (Eventually.of_forall fun _ => diskSweepoutClass_natural f x a) hlip

/-- Morgan–Tian’s quantified surgery estimate. For each distortion tolerance and
every sufficiently late incoming time, the comparison map may vary, while its
homotopy class agrees with the specified topological surgery map. -/
-- BEGIN READER transported_width_le_liminf_of_near_maps
theorem transported_width_le_liminf_of_near_maps (g : ℝ → SmoothRiemannianMetric ThreeModel X)
    (h : SmoothRiemannianMetric ThreeModel Y) (f : C(X, Y))
    (x : X) (a : HomotopyGroup (Fin 3) X x) {τ : ℝ}
    (hmaps : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] τ, ∃ k : C(X, Y), k.Homotopic f ∧
      ∀ p q, riemannianEDistOf h (k p) (k q) ≤
        ENNReal.ofReal (1 + ε) * riemannianEDistOf (g s) p q) :
    ENNReal.ofReal (classWidth h (diskSweepoutClass (f x) (basedHomotopyMap f x a))) ≤
      liminf (fun s => ENNReal.ofReal (classWidth (g s) (diskSweepoutClass x a))) (𝓝[<] τ) := by
  let v := fun s => ENNReal.ofReal (classWidth (g s) (diskSweepoutClass x a))
  let b := ENNReal.ofReal (classWidth h (diskSweepoutClass (f x) (basedHomotopyMap f x a)))
  have hε (ε : ℝ) (hε : 0 < ε) :
      b ≤ ENNReal.ofReal ((1 + ε) ^ 2) * liminf v (𝓝[<] τ) := by
    have he : ∀ᶠ s in 𝓝[<] τ, b ≤ ENNReal.ofReal ((1 + ε) ^ 2) * v s := by
      filter_upwards [hmaps ε hε] with s hs
      obtain ⟨k, hk, hdist⟩ := hs
      let L : ℝ≥0 := ⟨1 + ε, by linarith⟩
      have hL (p q) : riemannianEDistOf h (k p) (k q) ≤
          (L : ℝ≥0∞) * riemannianEDistOf (g s) p q := by
        rw [ENNReal.coe_nnreal_eq]
        exact hdist p q
      have hw := transported_width_le (g s) h k L hL x a
      rw [diskSweepoutClass_eq_of_homotopic f k hk x a] at hw
      change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hw
    have hh := Filter.le_liminf_of_le (f := 𝓝[<] τ) (by isBoundedDefault) he
    rwa [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hh
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).pow 2)
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim := ENNReal.Tendsto.mul_const (b := liminf v (𝓝[<] τ)) ht (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hpos using hε ε hpos
-- END READER transported_width_le_liminf_of_near_maps

end RicciFlow.Book.SurgeryWidthTransport

end SurgeryWidthTransportSource

/-! # Essentiality of the sphere family of based loops

Evaluation at the marked point sends this particular sphere family to a constant.
Consequently a free deformation to a family of constant loops would contract the
parameter sphere in the base and then contract the original sphere in the loop space.
-/

noncomputable section SurgerySweepoutEssentialSource

open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Surgery.Topology Extinction.Width

namespace RicciFlow.Book.SurgeryWidthTransport

universe u
variable {X : Type u} [TopologicalSpace X]

private theorem eval_free_adjunction (x : X) (a : HomotopyGroup (Fin 3) X x) :
    FreeHomotopyClass.map loopEvaluation
        (forgetBasedSphere (constantLoops x) (freeLoopAdjunction x a)) =
      FreeHomotopyClass.mk (ContinuousMap.const (Sphere 2) x) := by
  suffices ∀ b : HomotopyGroup (Fin 2) (BasedContinuousLoop x) (basedConstantLoop x),
      FreeHomotopyClass.map loopEvaluation
        (forgetBasedSphere (constantLoops x) (basedHomotopyMap (basedLoopInclusion x)
          (basedConstantLoop x) b)) = FreeHomotopyClass.mk (ContinuousMap.const (Sphere 2) x) from
    this (basedLoopAdjunction x a)
  intro b
  induction b using Quotient.inductionOn with
  | h c =>
    let d := genLoopPostcompose (basedLoopInclusion x) c
    apply congrArg FreeHomotopyClass.mk
    change loopEvaluation.comp (sphereFactor d) = ContinuousMap.const (Sphere 2) x
    apply (exists_unique_sphereFactor (GenLoop.const : GenLoop (Fin 2) X x)).unique
    · rw [ContinuousMap.comp_assoc, sphereFactor_eq]
      exact ContinuousMap.ext fun v => (c v).property
    · rfl

/-- For any space, the sphere family adjoint to a nonzero element of π₃ cannot
be freely deformed to a family of constant loops, even if the constants vary
over the parameter sphere. -/
theorem diskSweepoutClass_essential_of_ne_one (x : X) (a : HomotopyGroup (Fin 3) X x)
    (ha : a ≠ 1) : Extinction.Families.IsEssentialFamilyClass (diskSweepoutClass x a) := by
  intro F hF
  have heq := congrArg (FreeHomotopyClass.map contractibleLoopInclusion) hF
  rw [diskSweepoutClass_inclusion] at heq
  have hev := congrArg (FreeHomotopyClass.map loopEvaluation) heq
  rw [eval_free_adjunction] at hev
  have hbase : FreeHomotopyClass.mk F =
      FreeHomotopyClass.mk (ContinuousMap.const (Sphere 2) x) := hev
  have hconst := congrArg (FreeHomotopyClass.map constantLoops) hbase
  have hnull := based_trivial_of_free_constant (constantLoops x) (constantLoops x)
    (freeLoopAdjunction x a) (heq.symm.trans hconst)
  have hinj : Function.Injective (freeLoopAdjunction x) :=
    (DifferentialGeometry.Topology.basedCircleInclusionHom_injective (N := Fin 2) x).comp
      (basedLoopAdjunction_bijective x).injective
  exact ha (hinj (hnull.trans (freeLoopAdjunctionHom x).map_one.symm))

end RicciFlow.Book.SurgeryWidthTransport

end SurgerySweepoutEssentialSource

section SurgeryParentGroupsSource

/-!
# Finite fundamental groups along an observed surgery history

The orientation of the boundary attachment converts each smooth cut into a cut-cap
transition. This gives a trace on the original stages, so the finite-group argument
for a trace applies directly to the chosen component of the observed history.
-/

open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace RicciFlow.Book.SurgeryParentGroups

/-- Every specified component in an observed history of oriented cut-cap events has finite
fundamental group if the connected initial stage has finite fundamental group. -/
theorem finite_component_group (H : ObservedHistory) (i : Fin H.eventCount)
    [ConnectedSpace (H.stage 0).Carrier] (x₀ : (H.stage 0).Carrier)
    [Finite (FundamentalGroup (H.stage 0).Carrier x₀)]
    (hb : ∀ j, (H.event j).transition.boundaryFrameReversing)
    (j : Fin (H.eventCount + 1)) (c : ConnectedComponents (H.stage j).Carrier)
    (x : ((H.stage j).component c).Carrier) :
    Finite (FundamentalGroup ((H.stage j).component c).Carrier x) := by
  let T : FiniteCutCapTrace :=
    { eventCount := H.eventCount
      eventCount_pos := Nat.zero_lt_of_lt i.isLt
      stage := fun k => (H.stage k).toClosedOrientedManifold
      transition := fun k => SphericalCutCapTransition.ofSmoothCutCapTransition
        (H.event k).transition ((H.event k).transition.toSmoothCutCapCompletion (hb k)) }
  let : ConnectedSpace (T.stage 0).Carrier := inferInstanceAs (ConnectedSpace (H.stage 0).Carrier)
  let : Finite (FundamentalGroup (T.stage 0).Carrier x₀) :=
    inferInstanceAs (Finite (FundamentalGroup (H.stage 0).Carrier x₀))
  exact (RicciFlow.Book.FiniteExtinction.retained_component_has_essential_class T x₀ j c x).1

end RicciFlow.Book.SurgeryParentGroups

end SurgeryParentGroupsSource

/-! # One controlled surgery on a component of finite fundamental group -/

noncomputable section SurgeryTransportSource

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Surgery.Topology Extinction.Width
open RicciFlow.Book.SurgeryComparison RicciFlow.Book.SurgeryClassTransport
open RicciFlow.Book.SurgeryWidthTransport
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.SurgeryTransport

universe u

local instance componentConnected (P : OrientedThreeStage.{u}) (d : ConnectedComponents P.Carrier) :
    ConnectedSpace (P.component d).Carrier := P.component_connected d

/-- The disk width of the free sphere family associated to a specified based three-class. -/
def diskWidth {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M) (x : M) (a : HomotopyGroup (Fin 3) M x) : ℝ :=
  classWidth g (diskSweepoutClass x a)

/-- At a controlled surgery, the same degree-one comparison map transports every
incoming class. For each nonzero class, its image remains nonzero, its free loop
family is essential, and its outgoing disk width is bounded by the incoming liminf. -/
-- BEGIN READER retained_class_and_width
theorem retained_class_and_width {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (finiteGroup : ∀ (p : ConnectedComponents (H.stage i.castSucc).Carrier)
      (z : ((H.stage i.castSucc).component p).Carrier),
      Finite (FundamentalGroup ((H.stage i.castSucc).component p).Carrier z))
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
    ∃ K : G.ComparisonSupport c,
      let f := K.canonicalWholeParentMap
      orientedDegree (G.Parent c).orientation (G.Child c).orientation f = 1 ∧
      ∀ (x : (G.Parent c).Carrier) (a : HomotopyGroup (Fin 3) (G.Parent c).Carrier x),
        a ≠ 1 →
        let b := basedHomotopyMap f x a
        b ≠ 1 ∧ Extinction.Families.IsEssentialFamilyClass (diskSweepoutClass (f x) b) ∧
        ENNReal.ofReal (diskWidth ((H.stage i.succ).componentMetric
            (H.event i).outputMetric c) (f x) b) ≤
          liminf (fun s => ENNReal.ofReal (diskWidth ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x a))
            (𝓝[<] (H.time i.succ)) := by
  let supports (d : ConnectedComponents (H.stage i.succ).Carrier) :=
    Classical.choice (comparison_support_of_finite G d (finiteGroup (G.transition.childParent d)))
  obtain ⟨maps, hmaps, s₀, hs₀, L, hL, hlim, hLip⟩ := G.child_comparison_metric supports
  let K := supports c
  let f := K.canonicalWholeParentMap
  have degree : orientedDegree (G.Parent c).orientation (G.Child c).orientation f = 1 := by
    apply (orientedDegree_eq_iff _ _ _ 1).mpr
    simpa only [one_smul] using K.rfs_whole_parent_map_fundamentalClass
  refine ⟨K, degree, ?_⟩
  intro x a ha
  let : Finite (FundamentalGroup (G.Parent c).Carrier x) :=
    finiteGroup (G.transition.childParent c) x
  let : ConnectedSpace (G.Parent c).toClosedOrientedManifold.Carrier :=
    (H.stage i.castSucc).component_connected (G.transition.childParent c)
  let : ConnectedSpace (G.Child c).toClosedOrientedManifold.Carrier :=
    (H.stage i.succ).component_connected c
  let : Finite (FundamentalGroup (G.Parent c).toClosedOrientedManifold.Carrier x) :=
    finiteGroup (G.transition.childParent c) x
  have survives := map_ne_one_of_degree_ne_zero (G.Parent c).toClosedOrientedManifold
    (G.Child c).toClosedOrientedManifold f (degree.trans_ne one_ne_zero) x a ha
  refine ⟨survives, diskSweepoutClass_essential_of_ne_one (f x) _ survives, ?_⟩
  apply transported_width_le_liminf _ _ f x a L hlim
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  refine ⟨zero_le_one.trans (hL s hs), fun p q => ?_⟩
  simpa only [hmaps c, K, f] using hLip c s hs p q
-- END READER retained_class_and_width

end RicciFlow.Book.SurgeryTransport

end SurgeryTransportSource

/-! # Carrying a specified class down the ancestry of a surviving component -/

noncomputable section SurgeryBranchTransportSource

open Set Filter Manifold
open DifferentialGeometry.PDE.RicciFlow
open Surgery.Topology
open RicciFlow.Book.SurgeryWidthTransport RicciFlow.Book.SurgeryTransport
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.SurgeryBranchTransport

universe u

/-- A point and a three-dimensional homotopy class based at that very point. -/
abbrev ComponentClass (P : OrientedThreeStage.{u}) (c : ConnectedComponents P.Carrier) :=
  (x : (P.component c).Carrier) × HomotopyGroup (Fin 3) (P.component c).Carrier x

private def relabel {P : OrientedThreeStage.{u}} {c d : ConnectedComponents P.Carrier}
    (e : c = d) (v : ComponentClass P c) : ComponentClass P d := e ▸ v

private theorem relabel_nontrivial {P : OrientedThreeStage.{u}}
    {c d : ConnectedComponents P.Carrier}
    (e : c = d) (v : ComponentClass P c) (hv : v.2 ≠ 1) : (relabel e v).2 ≠ 1 := by
  cases e
  exact hv

private theorem width_relabel {P : OrientedThreeStage.{u}} (g : P.Metric)
    {c d : ConnectedComponents P.Carrier} (e : c = d) (v : ComponentClass P c) :
    diskWidth (P.componentMetric g d) (relabel e v).1 (relabel e v).2 =
      diskWidth (P.componentMetric g c) v.1 v.2 := by
  cases e
  rfl

variable {H : ObservedHistory.{u}}
  {terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier}

/-- Use the ancestry equation to identify the parent. Push both the point and its
based class through the comparison support's canonical map to the chosen child. -/
def pushToChild (A : FiniteAncestorChain H terminal) (i : Fin H.eventCount)
    {p : CutoffParameters} (G : GeometricCutoffRecord H i p)
    (K : G.ComparisonSupport (A.component i.succ))
    (v : ComponentClass (H.stage i.castSucc) (A.component i.castSucc)) :
    ComponentClass (H.stage i.succ) (A.component i.succ) :=
  let w := relabel (A.parent_eq i) v
  ⟨K.canonicalWholeParentMap w.1, basedHomotopyMap K.canonicalWholeParentMap w.1 w.2⟩

local instance componentConnectedOnBranch (P : OrientedThreeStage.{u})
    (d : ConnectedComponents P.Carrier) : ConnectedSpace (P.component d).Carrier :=
  P.component_connected d

/-- Choose the maps of one actual ancestry before choosing its three-class.
For every nonzero initial class, the stage-zero value is the specified class and
each successor is its predecessor's image under the recorded map. The widths on
both sides of each jump use precisely these classes and the history's metrics. -/
-- BEGIN READER transport_on_ancestry
theorem transport_on_ancestry (H : ObservedHistory.{u})
    [ConnectedSpace (H.stage 0).Carrier] (q : (H.stage 0).Carrier)
    [Finite (FundamentalGroup (H.stage 0).Carrier q)]
    (oriented : ∀ i, (H.event i).transition.boundaryFrameReversing)
    {parameters : Fin H.eventCount → CutoffParameters}
    (records : ∀ i, GeometricCutoffRecord H i (parameters i))
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    let A := finiteAncestorChain H terminal
    ∃ K : ∀ i, (records i).ComparisonSupport (A.component i.succ),
      (∀ i, orientedDegree ((records i).Parent (A.component i.succ)).orientation
        ((records i).Child (A.component i.succ)).orientation (K i).canonicalWholeParentMap = 1) ∧
      ∀ (x : ((H.stage 0).component (A.component 0)).Carrier)
        (a : HomotopyGroup (Fin 3) _ x), a ≠ 1 →
      ∃ v : (j : Fin (H.eventCount + 1)) → ComponentClass (H.stage j) (A.component j),
        v 0 = ⟨x, a⟩ ∧
        (∀ j, (v j).2 ≠ 1 ∧
          Extinction.Families.IsEssentialFamilyClass (diskSweepoutClass (v j).1 (v j).2)) ∧
        ∀ i, v i.succ = pushToChild A i (records i) (K i) (v i.castSucc) ∧
          ENNReal.ofReal (diskWidth ((H.stage i.succ).componentMetric
            (H.event i).outputMetric (A.component i.succ)) (v i.succ).1 (v i.succ).2) ≤
          liminf (fun s => ENNReal.ofReal (diskWidth ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.base.metric s) (A.component i.castSucc))
            (v i.castSucc).1 (v i.castSucc).2)) (𝓝[<] (H.time i.succ)) := by
  classical
  let A := finiteAncestorChain H terminal
  have available (i : Fin H.eventCount) := retained_class_and_width (records i)
    (SurgeryParentGroups.finite_component_group H i q oriented i.castSucc) (A.component i.succ)
  choose K hK using available
  refine ⟨K, fun i => (hK i).1, ?_⟩
  intro x a ha
  let v (j : Fin (H.eventCount + 1)) : ComponentClass (H.stage j) (A.component j) :=
    Fin.induction (motive := fun k => ComponentClass (H.stage k) (A.component k))
      ⟨x, a⟩ (fun i => pushToChild A i (records i) (K i)) j
  have hsucc (i : Fin H.eventCount) : v i.succ =
      pushToChild A i (records i) (K i) (v i.castSucc) := by
    simp [v, Fin.induction_succ]
  have hn (j) : (v j).2 ≠ 1 := by
    induction j using Fin.induction with
    | zero => exact ha
    | succ i ih =>
      rw [hsucc]
      exact ((hK i).2 _ _ (relabel_nontrivial (A.parent_eq i) (v i.castSucc) ih)).1
  refine ⟨v, rfl, fun j => ⟨hn j, diskSweepoutClass_essential_of_ne_one _ _ (hn j)⟩, ?_⟩
  intro i
  refine ⟨hsucc i, ?_⟩
  let w := relabel (A.parent_eq i) (v i.castSucc)
  have h := ((hK i).2 w.1 w.2
    (relabel_nontrivial (A.parent_eq i) (v i.castSucc) (hn i.castSucc))).2.2
  rw [hsucc]
  simpa only [pushToChild, w, width_relabel] using h
-- END READER transport_on_ancestry

end RicciFlow.Book.SurgeryBranchTransport

end SurgeryBranchTransportSource

/-
DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

The files under DifferentialGeometry/External/Schoenflies derive from
https://github.com/alonamaloh/schoenflies-lean
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under the Apache License 2.0.
See that directory's LICENSE, the project notes and provenance records.

The selected source under DifferentialGeometry/External/TauCeti derives from
https://github.com/TauCetiProject/TauCeti
revision 3358033ba2fd35f321356dceaf2372a0fd6c0bfd.
Copyright (c) 2026 Joseph Tooby-Smith and The Tau Ceti contributors.
Authors include Joseph Tooby-Smith, Codex and The Tau Ceti contributors,
as recorded in the preserved original source headers.
Released under the Apache License 2.0.
See that directory's LICENSE, SOURCE_MAP.json and the project notes.
Native Sard, Morse, embedding and extension modules consume this external API.

The source under DifferentialGeometry/External/CanonicalTopology is restored
from the canonical-topology/Poincare project by Ayush Khaitan and its
contributors. See its pinned source archives, SOURCE_MAP.json, LICENSE
and the project notes for exact revisions and declaration-level adaptations.
The derivative homotopy includes adapted source from plby/HopfProblem,
Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809, lines 62156–62228,
under Apache-2.0; the nested attribution and license are preserved.

The source under DifferentialGeometry/External/ClassificationOfSurfaces
derives from https://github.com/mccorvie/classification-of-surfaces.
It includes work by the ClassificationOfSurfaces contributors, Steven Sivek
and Kai Lam, as recorded in the original source and nested provenance.
Released under the Apache License 2.0. See its LICENSE and the project notes.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
