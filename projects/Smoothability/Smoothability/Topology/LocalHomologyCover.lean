/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologyConstancy
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting

/-! # The covering of actual topological local homology generators -/

public section

noncomputable section

open CategoryTheory Set Filter Bundle
open DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u

/-- A generator specifies an actual isomorphism from the integers by scalar multiplication. -/
abbrev Generators (A : Type*) [AddCommGroup A] :=
  {a : A // Function.Bijective (fun z : ℤ => z • a)}

/-- Integral linear equivalences transport generators. -/
@[expose]
def generatorsCongr {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (e : A ≃ₗ[ℤ] B) : Generators A ≃ Generators B where
  toFun a := ⟨e a, by simpa only [Function.comp_def, map_zsmul] using e.bijective.comp a.property⟩
  invFun b := ⟨e.symm b, by
    simpa only [Function.comp_def, map_zsmul] using e.symm.bijective.comp b.property⟩
  left_inv a := by apply Subtype.ext; exact e.symm_apply_apply a
  right_inv b := by apply Subtype.ext; exact e.apply_symm_apply b

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

open Classical in
/-- Outside the requested chart, use the chart centered at the point itself.
Only the requested-chart branch is used by the local trivialization. -/
@[expose]
def totalChartNormalization (n : ℕ) (p x : X) :
    integralLocalHomology n x ≃ₗ[ℤ] integralLocalHomology n (0 : E) :=
  if hx : x ∈ (chartAt E p).source then chartNormalization n p x hx
  else chartNormalization n x x (mem_chart_source E x)

/-- Change normalized generator coordinates between two charts. -/
@[expose]
def generatorChartChange (n : ℕ) (p q x : X) :
    Generators (integralLocalHomology n (0 : E)) ≃
      Generators (integralLocalHomology n (0 : E)) :=
  generatorsCongr ((totalChartNormalization (E := E) n p x).symm.trans
    (totalChartNormalization (E := E) n q x))

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- On an overlap the coordinate change is the actual local homology chart isomorphism. -/
theorem generatorChartChange_apply (n : ℕ) (p q x : X)
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source)
    (c : Generators (integralLocalHomology n (0 : E))) :
    (generatorChartChange n p q x c : integralLocalHomology n (0 : E)) =
      chartNormalization n q x hq ((chartNormalization n p x hp).symm c) := by
  simp only [generatorChartChange, generatorsCongr, totalChartNormalization,
    dite_eq_left hp, dite_eq_left hq, LinearEquiv.trans_apply, Equiv.coe_fn_mk]

/-- Each generator coordinate change is locally constant on its chart overlap. -/
theorem generatorChartChange_locally_constant (n : ℕ) (p q x : X)
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source)
    (c : Generators (integralLocalHomology n (0 : E))) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt E p).source ∩ (chartAt E q).source ∧
      ∀ y ∈ U, generatorChartChange n p q y c = generatorChartChange n p q x c := by
  obtain ⟨U, hUo, hxU, hU, hc⟩ := chart_transition_locally_constant n p q x hp hq c
  refine ⟨U, hUo, hxU, hU, ?_⟩
  intro y hy
  apply Subtype.ext
  rw [generatorChartChange_apply n p q y (hU hy).1 (hU hy).2,
    generatorChartChange_apply n p q x hp hq]
  exact hc y hy

/-- The discrete topology on the model fiber makes the coordinate changes continuous. -/
theorem generatorChartChange_continuousOn (n : ℕ) (p q : X)
    [TopologicalSpace (Generators (integralLocalHomology n (0 : E)))]
    [DiscreteTopology (Generators (integralLocalHomology n (0 : E)))] :
    ContinuousOn (fun z : X × Generators (integralLocalHomology n (0 : E)) =>
      generatorChartChange n p q z.1 z.2)
      (((chartAt E p).source ∩ (chartAt E q).source) ×ˢ univ) := by
  intro z hz
  obtain ⟨U, hUo, hzU, _, hc⟩ :=
    generatorChartChange_locally_constant n p q z.1 hz.1.1 hz.1.2 z.2
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := generatorChartChange n p q z.1 z.2)).congr_of_eventuallyEq
  have hfst : ∀ᶠ y : X × Generators (integralLocalHomology n (0 : E)) in 𝓝 z, y.1 ∈ U :=
    continuous_fst.continuousAt.eventually (hUo.mem_nhds hzU)
  have hsnd : ∀ᶠ y : X × Generators (integralLocalHomology n (0 : E)) in 𝓝 z, y.2 = z.2 :=
    continuous_snd.continuousAt.eventually
      ((isOpen_discrete ({z.2} : Set (Generators (integralLocalHomology n (0 : E))))).mem_nhds rfl)
  filter_upwards [hfst, hsnd] with y hyU hyc
  rw [hyc]
  exact hc y.1 hyU

/-- The topological orientation cover is built from actual local homology isomorphisms. -/
@[expose]
def localHomologyGeneratorCore (n : ℕ)
    [TopologicalSpace (Generators (integralLocalHomology n (0 : E)))]
    [DiscreteTopology (Generators (integralLocalHomology n (0 : E)))] :
    FiberBundleCore X X (Generators (integralLocalHomology n (0 : E))) where
  baseSet p := (chartAt E p).source
  isOpen_baseSet p := (chartAt E p).open_source
  indexAt x := x
  mem_baseSet_at x := mem_chart_source E x
  coordChange p q x := generatorChartChange n p q x
  coordChange_self p x _ c := by
    apply Subtype.ext
    simp only [generatorChartChange, generatorsCongr, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, Equiv.coe_fn_mk]
  continuousOn_coordChange p q := generatorChartChange_continuousOn n p q
  coordChange_comp p q r x _ c := by
    apply Subtype.ext
    simp only [generatorChartChange, generatorsCongr, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, Equiv.coe_fn_mk]

end Smoothability.TopOrientation
