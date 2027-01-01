/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # A torus map into a cusp and the need for embeddedness

The subgroup range criterion lifts a map to a product cusp cover. A
height homotopy there descends, also after retracting the ambient manifold
to its truncation. In contrast, the map doubling one coordinate of the
actual two-torus is a covering which injects on fundamental groups. No
continuous added height makes that particular map injective.
-/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped unitInterval
namespace RicciFlow.Geometrization.PeripheralTorus

/-- Keep the horizontal coordinate and set the log-height to a constant. -/
def horizontal {A T : Type*} [TopologicalSpace A] [TopologicalSpace T]
    (F : C(A, T × ℝ)) (s : ℝ) : C(A, T × ℝ) :=
  ⟨fun a => ((F a).1,s), (continuous_fst.comp F.continuous).prodMk continuous_const⟩

/-- Move every point of the given lifted map along its vertical line. -/
def toHeight {A T : Type*} [TopologicalSpace A] [TopologicalSpace T]
    (F : C(A, T × ℝ)) (s : ℝ) : F.Homotopy (horizontal F s) where
  toFun q := ((F q.2).1, (1-(q.1:ℝ))*(F q.2).2+(q.1:ℝ)*s)
  continuous_toFun := by fun_prop
  map_zero_left a := by simp
  map_one_left a := by simp [horizontal]

/-- A based subgroup inclusion through a genuine covering supplies a lift,
and its vertical homotopy descends after any continuous map r. In the book,
the cover is the full parabolic cover and r retracts onto the compact core. -/
-- BEGIN READER homotopy_into_horotorus
theorem homotopy_into_horotorus {A T M N : Type*} [TopologicalSpace A]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A] [TopologicalSpace T]
    [TopologicalSpace M] [TopologicalSpace N] (p : C(T × ℝ, M)) (hp : IsCoveringMap p)
    (f : C(A, M)) (r : C(M, N)) (a : A) (e : T × ℝ) (he : p e = f a)
    (hle : (FundamentalGroup.map f a).range ≤ (FundamentalGroup.mapOfEq p he).range) (s : ℝ) :
    ∃ F : C(A, T × ℝ), F a = e ∧ p ∘ F = f ∧
      (r.comp f).Homotopic ((r.comp p).comp (horizontal F s)) := by
  obtain ⟨F,⟨hbase,hlift⟩,_⟩ := hp.existsUnique_continuousMap_lifts_of_range_le he hle
  refine ⟨F,hbase,hlift,?_⟩
  have eq : (r.comp p).comp F = r.comp f := by
    ext x
    exact congrArg r (congrFun hlift x)
  rw [← eq]
  exact ⟨(ContinuousMap.Homotopy.refl (r.comp p)).comp (toHeight F s)⟩
-- END READER homotopy_into_horotorus

abbrev Angle := AddCircle (1:ℝ)
abbrev Torus := Angle × Angle

/-- The additive homomorphism (u,v) ↦ (u,2v) on the unit two-torus. -/
def double : Torus →+ Torus :=
  (AddMonoidHom.id Angle).prodMap (nsmulAddMonoidHom (α := Angle) 2)

/-- Half a turn in the circle of circumference one. -/
def half : Angle := ((1/2:ℝ) : Angle)

private theorem half_ne : half ≠ 0 := by
  intro h
  have hzero := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ))
    (by norm_num : (1/2:ℝ) ∈ Ico 0 1)).mp h
  norm_num at hzero

private theorem kernel_circle (x : Angle) : 2 • x = 0 ↔ x = 0 ∨ x = half := by
  rw [AddCircle.nsmul_eq_zero_iff (by norm_num : 0 < 2)]
  constructor
  · rintro ⟨m,hm,h⟩
    interval_cases m
    · left
      simpa using h.symm
    · right
      simpa [half] using h.symm
  · rintro (rfl | rfl)
    · exact ⟨0,by norm_num,by norm_num⟩
    · exact ⟨1,by norm_num,by norm_num [half]⟩

/-- Each fiber of the actual torus map consists of the marked preimage and its
distinct half-translate. -/
-- BEGIN READER double_fibers
theorem double_fibers (p q : Torus) :
    (double q = double p ↔ q = p ∨ q = (p.1,p.2+half)) ∧ p ≠ (p.1,p.2+half) := by
  constructor
  · change (q.1, 2 • q.2) = (p.1, 2 • p.2) ↔ _
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      have hker : 2 • (q.2-p.2) = 0 := by rw [nsmul_sub,h2,sub_self]
      rcases (kernel_circle _).mp hker with h0 | hh
      · exact Or.inl (Prod.ext h1 (sub_eq_zero.mp h0))
      · exact Or.inr (Prod.ext h1 (by rw [eq_add_of_sub_eq hh,add_comm]))
    · rintro (rfl | rfl)
      · rfl
      · simp only [nsmul_add, (kernel_circle half).mpr (Or.inr rfl),add_zero]
  · intro h
    have hs := congrArg Prod.snd h
    apply half_ne
    exact (add_left_cancel (a := p.2) (by simpa using hs.symm : p.2 + half = p.2 + 0))
-- END READER double_fibers

/-- This concrete torus map is a covering, and so the induced fundamental-group
map is injective even though the two points in each fiber are distinct. -/
-- BEGIN READER double_cover_and_piOne
theorem double_cover_and_piOne :
    IsCoveringMap double ∧ ∀ x : Torus,
      Function.Injective (FundamentalGroup.map
        ⟨double, continuous_fst.prodMk (continuous_const.smul continuous_snd)⟩ x) := by
  have hc := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1:ℝ) 2).isOpenQuotientMap
  have hq : IsOpenQuotientMap (double : Torus → Torus) :=
    (IsOpenQuotientMap.id (X := Angle)).prodMap hc
  have hk : (double.ker : Set Torus) ⊆ {0, (0,half)} := by
    intro x hx
    have h : double x = double 0 := by simpa using hx
    rcases (double_fibers 0 x).1.mp h with rfl | rfl <;> simp
  have finiteKer := ((Set.finite_singleton ((0:Angle),half)).insert (0:Torus)).subset hk
  have hcov : IsCoveringMap double :=
    (hq.isQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
      finiteKer.isDiscrete).isCoveringMap
  refine ⟨hcov,fun x => ?_⟩
  exact hcov.injective_path_homotopic_map x x
-- END READER double_cover_and_piOne

/-- For every continuous height and every first-coordinate circle, opposite
points in the second circle have the same height somewhere. -/
-- BEGIN READER equal_heights_on_double
theorem equal_heights_on_double (H : C(Torus, ℝ)) (u : Angle) :
    ∃ v : Angle, H (u,v) = H (u,v+half) := by
  let k (t : ℝ) := H (u,(t : Angle))
  have hk : Continuous k := H.continuous.comp
    (continuous_const.prodMk (AddCircle.continuous_mk' (1:ℝ)))
  let diff (t : ℝ) := k t - k (t+1/2)
  have hd : Continuous diff := hk.sub (hk.comp (continuous_id.add continuous_const))
  have hperiod : k 1 = k 0 := by
    change H (u,((1:ℝ):Angle)) = H (u,((0:ℝ):Angle))
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have ends : diff (1/2) = -diff 0 := by
    dsimp [diff]
    rw [show (1/2:ℝ)+1/2=1 by norm_num, hperiod,zero_add]
    ring
  have hrange : (0:ℝ) ∈ diff '' Icc (0:ℝ) (1/2) := by
    by_cases hl : diff 0 ≤ 0
    · exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
        hd.continuousOn ⟨hl, by linarith⟩
    · exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2)
        hd.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨t,_,ht⟩ := hrange
  have hh := sub_eq_zero.mp ht
  exact ⟨t, by simpa [k,half,AddCircle.coe_add] using hh⟩
-- END READER equal_heights_on_double

/-- No choice of continuous log-height makes the doubled torus map an
embedding in the product cusp cover. -/
-- BEGIN READER height_does_not_separate_double
theorem height_does_not_separate_double (H : C(Torus, ℝ)) :
    ¬ Function.Injective (fun x : Torus => (double x,H x)) := by
  obtain ⟨v,hv⟩ := equal_heights_on_double H 0
  obtain ⟨hf,hne⟩ := double_fibers ((0:Angle),v) (0,v+half)
  intro hi
  apply hne
  apply hi
  exact Prod.ext (hf.mpr (Or.inr rfl)).symm hv
-- END READER height_does_not_separate_double

end RicciFlow.Geometrization.PeripheralTorus

#print axioms RicciFlow.Geometrization.PeripheralTorus.homotopy_into_horotorus
#print axioms RicciFlow.Geometrization.PeripheralTorus.double_fibers
#print axioms RicciFlow.Geometrization.PeripheralTorus.double_cover_and_piOne
#print axioms RicciFlow.Geometrization.PeripheralTorus.equal_heights_on_double
#print axioms RicciFlow.Geometrization.PeripheralTorus.height_does_not_separate_double
