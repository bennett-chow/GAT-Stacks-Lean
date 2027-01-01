/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Bundle.TangentSpace
import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
import DifferentialGeometry.Geometry.Exponential.IsometryEquivariance
import RicciFlow.Geometry.Metric.IsometryJet

/-! # Joint smoothness of isometries fixing a point -/

noncomputable section

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.SmoothIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Parameter

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

-- BEGIN READER partial_tangent
theorem partial_tangent {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {F : A × M → M} (smooth : ContMDiffOn (𝓘(ℝ, A).prod I) I ∞ F (univ ×ˢ U)) :
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) I.tangent ∞
      (fun z : A × E => tangentMap I I (fun y => F (z.1, y)) ⟨x, z.2⟩) := by
  let D := 𝓘(ℝ, A).prod I
  let V : Set (A × M) := univ ×ˢ U
  have hv : IsOpen V := isOpen_univ.prod hU
  let j : A × E → TangentBundle D (A × M) := fun z => ⟨(z.1, x), (0, z.2)⟩
  have hj : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) D.tangent ∞ j :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, A) : A → Type _)).comp
        contMDiff_fst).prodMk ((contMDiff_tangentFiber (I := I) x).comp contMDiff_snd))
  have ht := smooth.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hv.uniqueMDiffOn
  intro z
  have hjz : (j z).proj ∈ V := ⟨mem_univ _, hx⟩
  have hcomp := (ht.contMDiffAt ((hv.preimage (FiberBundle.continuous_proj (A × E)
    (TangentSpace D : A × M → Type _))).mem_nhds hjz)).comp z (hj z)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards with w
  let i : M → A × M := fun y => (w.1, y)
  have hi : MDifferentiableAt I D i x :=
    (mdifferentiableAt_const (c := w.1)).prodMk mdifferentiableAt_id
  have hF := (smooth.contMDiffAt (hv.mem_nhds (show i x ∈ V from
    ⟨mem_univ _, hx⟩))).mdifferentiableAt (by simp)
  have hi' : tangentMap I D i ⟨x, w.2⟩ = j w := by
    have hm := mfderiv_prodMk (I := I) (I' := 𝓘(ℝ, A)) (I'' := I)
      (x := x) (f := fun _ => w.1) (g := id) mdifferentiableAt_const mdifferentiableAt_id
    rw [mfderiv_const, mfderiv_id] at hm
    change (⟨(w.1, x), mfderiv I D i x w.2⟩ : TangentBundle D (A × M)) = _
    dsimp only [D, i]
    erw [hm]
    rfl
  change tangentMap I I (F ∘ i) ⟨x, w.2⟩ = tangentMapWithin D I F V (j w)
  rw [tangentMap_comp_at _ hF hi, hi']
  simp only [tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hv
    (show (j w).proj ∈ V from ⟨mem_univ _, hx⟩)]
  rfl
-- END READER partial_tangent

end Parameter

private theorem fiber_smooth {U : Set M} (hU : IsOpen U) {x : M} (v : M → E)
    (hs : ContMDiffOn I I.tangent ∞ (fun y => (⟨x, v y⟩ : TangentBundle I M)) U) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ v U := by
  intro y hy
  have h := (contMDiffAt_totalSpace.mp (hs.contMDiffAt (hU.mem_nhds hy))).2
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards with z
  exact (tangentCoordChange_self (I := I) (v := v z) (mem_extChartAt_source x)).symm

section Continuation

variable {K : Type*} (a : K → E →L[ℝ] E) (f : K → M → M)

private def SmoothJet (x : M) : Prop :=
  ∃ J : (E →L[ℝ] E) × E → TangentBundle I M,
    ContMDiff (𝓘(ℝ, E →L[ℝ] E).prod 𝓘(ℝ, E)) I.tangent ∞ J ∧
      ∀ k v, J (a k, v) = tangentMap I I (f k) ⟨x, v⟩

/-- Each point has an open neighborhood on which one smooth map of the
ambient linear map and the point realizes the entire family. -/
def Extends (I : ModelWithCorners ℝ E H) (a : K → E →L[ℝ] E) (f : K → M → M) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ F : (E →L[ℝ] E) × M → M,
      ContMDiffOn (𝓘(ℝ, E →L[ℝ] E).prod I) I ∞ F (univ ×ˢ U) ∧
        ∀ k y, y ∈ U → F (a k, y) = f k y

variable {a f}

private theorem recover {U : Set M} (hU : IsOpen U)
    {F : (E →L[ℝ] E) × M → M}
    (hs : ContMDiffOn (𝓘(ℝ, E →L[ℝ] E).prod I) I ∞ F (univ ×ˢ U))
    (he : ∀ k y, y ∈ U → F (a k, y) = f k y) (x : M) (hx : x ∈ U) :
    SmoothJet (I := I) a f x := by
  refine ⟨_, partial_tangent hU hx hs, ?_⟩
  intro k v
  have ht := tangentMapWithin_congr (I := I) (I' := I) (s := U)
    (f := fun y => F (a k, y)) (f₁ := f k) (he k) ⟨x, v⟩ hx
  simp only [tangentMapWithin, mfderivWithin_of_isOpen hU hx] at ht
  exact ht

private def LocalLogs (e : TangentBundle I M → M) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∀ x ∈ U, ∃ v : M → E, ContMDiffOn I 𝓘(ℝ, E) ∞ v U ∧
      ∀ y ∈ U, e ⟨x, v y⟩ = y

private theorem continue_family [PreconnectedSpace M]
    {e : TangentBundle I M → M} (smooth : ContMDiff I.tangent I ∞ e)
    (natural : ∀ k z, e (tangentMap I I (f k) z) = f k (e z))
    (logs : LocalLogs e) {o : M} (base : SmoothJet (I := I) a f o) :
    Extends I a f := by
  let C : Set M := {x | SmoothJet (I := I) a f x}
  have step (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ((U ∩ C).Nonempty → ∃ F : (E →L[ℝ] E) × M → M,
        ContMDiffOn (𝓘(ℝ, E →L[ℝ] E).prod I) I ∞ F (univ ×ˢ U) ∧
          ∀ k y, y ∈ U → F (a k, y) = f k y) := by
    obtain ⟨U, hU, hp, log⟩ := logs p
    refine ⟨U, hU, hp, ?_⟩
    rintro ⟨x, hx, J, hJ, dJ⟩
    obtain ⟨v, hv, ev⟩ := log x hx
    refine ⟨fun z => e (J (z.1, v z.2)), ?_, ?_⟩
    · exact (smooth.comp hJ).comp_contMDiffOn
        (contMDiff_fst.contMDiffOn.prodMk (hv.comp contMDiff_snd.contMDiffOn
          (fun _ hz => hz.2)))
    · intro k y hy
      change e (J (a k, v y)) = f k y
      rw [dJ, natural, ev y hy]
  have closed : IsClosed C := by
    apply isClosed_of_closure_subset
    intro p hp
    obtain ⟨U, hU, h, extend⟩ := step p
    obtain ⟨F, hs, he⟩ := extend (mem_closure_iff.mp hp U hU h)
    exact recover hU hs he p h
  have opened : IsOpen C := by
    apply isOpen_iff_forall_mem_open.mpr
    intro p hp
    obtain ⟨U, hU, h, extend⟩ := step p
    obtain ⟨F, hs, he⟩ := extend ⟨p, h, hp⟩
    exact ⟨U, fun x hx => recover hU hs he x hx, hU, h⟩
  have all : C = univ := IsClopen.eq_univ ⟨closed, opened⟩ ⟨o, base⟩
  intro p
  obtain ⟨U, hU, hp, extend⟩ := step p
  exact ⟨U, hU, hp, extend ⟨p, hp, by rw [all]; exact mem_univ p⟩⟩

end Continuation

omit [IsManifold I ∞ M] in
private theorem repoint {x y : M} (h : x = y) (v : E) :
    (⟨x, v⟩ : TangentBundle I M) = ⟨y, v⟩ := by
  subst y
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {o : M}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exponential [NeZero (Module.finrank ℝ E)] (complete : RiemannianMetricComplete g) :
    ∃ e : TangentBundle I M → M, ContMDiff I.tangent I ∞ e ∧ LocalLogs e ∧
      ∀ f : M ≃ₘ⟮I, I⟯ M, Diffeomorph.pullbackMetric g f = g →
        ∀ z, e (tangentMap I I f z) = f (e z) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := complete.complete
  have hn : IsMetricNorm (I := I) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  refine ⟨_, intrinsicExp_smooth g hn, ?_, ?_⟩
  · intro p
    obtain ⟨W, hW, hp, hL, eq⟩ := exists_diagonalInverse_smooth_domain g hn p
    obtain ⟨S, hs, T, ht, sub⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hp)
    obtain ⟨U, hsub, hU, hu⟩ := mem_nhds_iff.mp (inter_mem hs ht)
    refine ⟨U, hU, hu, ?_⟩
    intro x hx
    have pair (y : M) (hy : y ∈ U) : (x, y) ∈ W :=
      sub ⟨(hsub hx).1, (hsub hy).2⟩
    let L := diagExpInv g hn p
    let v : M → E := fun y => (L (x, y)).snd
    refine ⟨v, fiber_smooth (x := x) hU v ?_, fun y hy => (eq _ (pair y hy)).2.2⟩
    have hsmooth : ContMDiffOn I I.tangent ∞ (fun y => L (x, y)) U :=
      hL.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn pair
    apply hsmooth.congr
    intro y hy
    have h : (L (x, y)).proj = x := (eq _ (pair y hy)).2.1
    change (⟨x, (L (x, y)).snd⟩ : TangentBundle I M) = L (x, y)
    exact repoint h.symm _
  · intro f hf z
    have inner (p : M) (v w : TangentSpace I p) :
        g.inner (f p) (mfderiv I I f p v) (mfderiv I I f p w) = g.inner p v w := by
      have h : Diffeomorph.pullbackMetricCross g f = g := by
        rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hf]
      exact (Diffeomorph.pullbackMetricCross_inner g f p v w).symm.trans
        (congrArg (fun m : SmoothRiemannianMetric I M => m.inner p v w) h)
    exact (expMapIntrinsic_isometry g hn f inner z.proj z.snd).symm

variable [PreconnectedSpace M]

-- BEGIN READER local_extension
theorem local_extension [NeZero (Module.finrank ℝ E)] (complete : RiemannianMetricComplete g)
    {K : Type*} (f : K → M ≃ₘ⟮I, I⟯ M)
    (metric : ∀ k, Diffeomorph.pullbackMetric g (f k) = g)
    (fix : ∀ k, f k o = o) :
    Extends I (fun k => (mfderiv I I (f k) o : E →L[ℝ] E)) (fun k => f k) := by
  obtain ⟨e, sm, logs, nat⟩ := exponential complete
  refine continue_family sm (fun k => nat (f k) (metric k)) logs (o := o) ?_
  refine ⟨fun z => ⟨o, z.1 z.2⟩, (contMDiff_tangentFiber (I := I) o).comp
    (contMDiff_fst.clm_apply contMDiff_snd), ?_⟩
  intro k v
  change (⟨o, mfderiv I I (f k) o v⟩ : TangentBundle I M) = ⟨f k o, mfderiv I I (f k) o v⟩
  exact repoint (fix k).symm _
-- END READER local_extension

open IsometryJet

variable {S : Subgroup (TangentSpace I o ≃ₗ[ℝ] TangentSpace I o)}
  {ρ : S →* Equiv.Perm M}

/-- The tangent automorphism written in the model of the chart at the fixed point. -/
def operator (Q : S) : E →L[ℝ] E := Q.val.toLinearMap.toContinuousLinearMap

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] in
private theorem forget_transport (f : M ≃ₘ⟮I, I⟯ M) (h : f o = o) (v : E) :
    (mfderiv I I f o v : E) = (FixedPointFlow.differential f h v : E) := by
  unfold FixedPointFlow.differential
  generalize mfderiv I I f o = A
  generalize f o = p at *
  subst p
  rfl

-- BEGIN READER lifted_extension
theorem lifted_extension [NeZero (Module.finrank ℝ E)] (complete : RiemannianMetricComplete g)
    (lift : Lifts g o ρ) :
    Extends I (operator (S := S))
      (fun Q x => ρ Q x) := by
  choose f perm metric fix diff using lift
  have actual : (fun Q : S => (mfderiv I I (f Q) o : E →L[ℝ] E)) = operator (S := S) := by
    funext Q
    apply ContinuousLinearMap.ext
    intro v
    exact (forget_transport (f Q) (fix Q) v).trans (DFunLike.congr_fun (diff Q) v)
  have maps : (fun Q : S => (f Q : M → M)) = (fun Q x => ρ Q x) :=
    funext fun Q => funext fun x => DFunLike.congr_fun (perm Q) x
  have result := local_extension complete f metric fix
  rw [actual, maps] at result
  exact result
-- END READER lifted_extension

section Testing

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ A B}
  {P : Type*} [TopologicalSpace P] [ChartedSpace B P]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] in
-- BEGIN READER joint
theorem joint {K : Type*} {a : K → E →L[ℝ] E} {f : K → M → M} (ext : Extends I a f)
    (q : P → K) (smooth : ContMDiff J 𝓘(ℝ, E →L[ℝ] E) ∞ (fun t => a (q t))) :
    ContMDiff (J.prod I) I ∞ (fun z : P × M => f (q z.1) z.2) := by
  rintro ⟨t, x⟩
  obtain ⟨U, hU, hx, F, hF, eq⟩ := ext x
  have input : ContMDiff (J.prod I) (𝓘(ℝ, E →L[ℝ] E).prod I) ∞
      (fun z : P × M => (a (q z.1), z.2)) :=
    (smooth.comp contMDiff_fst).prodMk contMDiff_snd
  have out := hF.contMDiffAt ((isOpen_univ.prod hU).mem_nhds
    (show (a (q t), x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))
  apply (out.comp (t, x) (input (t, x))).congr_of_eventuallyEq
  filter_upwards [(isOpen_univ.prod hU).mem_nhds
    (show (t, x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩)] with z hz
  exact (eq (q z.1) z.2 hz.2).symm
-- END READER joint

-- BEGIN READER lifted_action
theorem lifted_action [NeZero (Module.finrank ℝ E)] (complete : RiemannianMetricComplete g)
    (lift : Lifts g o ρ) (q : P → S)
    (smooth : ContMDiff J 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun t => operator (q t))) :
    ContMDiff (J.prod I) I ∞ (fun z : P × M => ρ (q z.1) z.2) := by
  exact joint (lifted_extension complete lift) q smooth
-- END READER lifted_action

end Testing

-- BEGIN READER restricted_action
theorem restricted_action [NeZero (Module.finrank ℝ E)] (complete : RiemannianMetricComplete g)
    (lift : Lifts g o ρ) :
    ∃ G : (E →L[ℝ] E) × M → M,
      ContMDiffOn (𝓘(ℝ, E →L[ℝ] E).prod I) I ∞ G (range (operator (S := S)) ×ˢ univ) ∧
        ∀ Q : S, ∀ x, G (operator Q, x) = ρ Q x := by
  let a := operator (S := S)
  have inj : Function.Injective a := by
    intro Q R eq
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    exact DFunLike.congr_fun eq v
  let G : (E →L[ℝ] E) × M → M := fun z =>
    Function.extend a (fun Q x => ρ Q x) (fun _ => id) z.1 z.2
  have val (Q : S) (x : M) : G (a Q, x) = ρ Q x :=
    congrFun (inj.extend_apply (fun Q y => ρ Q y) (fun _ => id) Q) x
  refine ⟨G, ?_, val⟩
  intro z hz
  obtain ⟨U, hU, hx, F, hF, eq⟩ := lifted_extension complete lift z.2
  have near : univ ×ˢ U ∈ 𝓝 z := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  apply (hF.contMDiffAt near).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near] with w hw hu
  rcases w with ⟨A, y⟩
  obtain ⟨Q, rfl⟩ := (show A ∈ range a from hw.1)
  exact (val Q y).trans (eq Q y hu.2).symm
-- END READER restricted_action

end RicciFlow.Geometry.SmoothIsometry
