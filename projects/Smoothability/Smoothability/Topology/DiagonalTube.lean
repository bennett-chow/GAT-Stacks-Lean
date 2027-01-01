/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalExponential
public import Smoothability.Topology.CompactBundleTube
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! # Actual exponential tubes of the compact diagonal

On a compact smooth Riemannian manifold, (x,v) ↦ (x,exp_x v) is injective on a uniform
positive-radius disk bundle and is a smooth local diffeomorphism throughout that bundle.
Its image is an open neighborhood of the original diagonal. The disk bundle lies in the
original domain of the exponential, without any appeal to geodesic completeness.

The partial-diffeomorphism packaging assumes a nonempty base to define an ambient inverse;
the radius, domain and injectivity theorem does not require that assumption.
-/

public section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

local instance : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- A uniform positive-radius tangent disk bundle lies in the actual exponential domain, and
the exponential retaining the base is locally diffeomorphic and globally injective on it. -/
theorem exists_pos_diagonalExponential_tube :
    ∃ r > 0,
      (∀ p : TangentBundle I M, ‖p.2‖ < r → p.2 ∈ TauCeti.Manifold.expDomain I M p.proj) ∧
      IsLocalDiffeomorphOn I.tangent (I.prod I) ∞
        (fun p : TangentBundle I M => (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2))
        {p | ‖p.2‖ < r} ∧
      InjOn (fun p : TangentBundle I M =>
        (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2)) {p | ‖p.2‖ < r} := by
  let f : TangentBundle I M → M × M :=
    fun p => (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2)
  let U := {p : TangentBundle I M | p.2 ∈ TauCeti.Manifold.expDomain I M p.proj} ∩
    {p | IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ f p}
  have hU : IsOpen U := TauCeti.Manifold.isOpen_setOfPred_mem_expDomain.inter
    (isOpen_iff_mem_nhds.mpr fun _ hp => hp.eventually)
  have hzero : ∀ x, zeroSection E (TangentSpace I) x ∈ U := fun x =>
    ⟨TauCeti.Manifold.zero_mem_expDomain x,
      isLocalDiffeomorphAt_riemannianExp_prodMk_proj x⟩
  obtain ⟨a, ha, hsub⟩ := exists_pos_norm_lt_subset_zeroSection E (TangentSpace I) hU hzero
  have hlocal : ∀ x, ∃ V : Set (TangentBundle I M), IsOpen V ∧
      zeroSection E (TangentSpace I) x ∈ V ∧ InjOn f V := by
    intro x
    let h := isLocalDiffeomorphAt_riemannianExp_prodMk_proj (I := I) x
    refine ⟨h.localInverse.target, h.localInverse.open_target, h.localInverse_mem_target,
      fun p hp q hq hpq => ?_⟩
    exact (h.localInverse_left_inv hp).symm.trans
      ((congrArg h.localInverse hpq).trans (h.localInverse_left_inv hq))
  obtain ⟨b, hb, hinj⟩ := exists_pos_injOn_norm_lt_of_zeroSection E (TangentSpace I)
    f Prod.fst (fun _ => rfl) hlocal
  refine ⟨min a b, lt_min ha hb, ?_, ?_, ?_⟩
  · intro p hp
    exact (hsub (hp.trans_le (min_le_left _ _))).1
  · intro p
    exact (hsub (show ‖p.val.2‖ < a from p.property.trans_le (min_le_left _ _))).2
  · exact hinj.mono fun p hp => (show ‖p.2‖ < min a b from hp).trans_le (min_le_right _ _)

variable [Nonempty M]

/-- Actual smooth tubular coordinates around the compact diagonal, with the exact disk-bundle
source, original exponential formula and every diagonal point in the open target. -/
theorem exists_partialDiffeomorph_diagonalExponential :
    ∃ r > 0, ∃ Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞,
      Φ.source = {p | ‖p.2‖ < r} ∧
      (∀ p, Φ p = (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2)) ∧
      (∀ x, (x, x) ∈ Φ.target) ∧
      ∀ p ∈ Φ.source, p.2 ∈ TauCeti.Manifold.expDomain I M p.proj := by
  let : Nonempty (TangentBundle I M) :=
    Nonempty.map (zeroSection E (TangentSpace I)) inferInstance
  obtain ⟨r, hr, hdom, hlocal, hinj⟩ := exists_pos_diagonalExponential_tube (I := I) (M := M)
  have hS : IsOpen {p : TangentBundle I M | ‖p.2‖ < r} :=
    isOpen_lt (TauCeti.continuous_norm_bundle E (TangentSpace I)) continuous_const
  let Φ := hlocal.partialDiffeomorphOfInjOn hS hinj
  refine ⟨r, hr, Φ, hlocal.partialDiffeomorphOfInjOn_source hS hinj, ?_, ?_, ?_⟩
  · intro p
    exact congrFun (hlocal.coe_partialDiffeomorphOfInjOn hS hinj) p
  · intro x
    change (x, x) ∈ (hlocal.partialDiffeomorphOfInjOn hS hinj).target
    rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]
    refine ⟨zeroSection E (TangentSpace I) x, ?_, ?_⟩
    · change ‖(0 : TangentSpace I x)‖ < r
      simpa only [norm_zero] using hr
    · exact Prod.ext rfl (TauCeti.Manifold.riemannianExp_zero x)
  · intro p hp
    rw [show Φ.source = {p | ‖p.2‖ < r} from
      hlocal.partialDiffeomorphOfInjOn_source hS hinj] at hp
    exact hdom p hp

end Smoothability
