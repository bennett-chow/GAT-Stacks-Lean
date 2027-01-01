/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologyCover
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Topological orientation from simple connectivity by lifting the generator cover -/

public section

noncomputable section

open CategoryTheory Set Filter Bundle
open DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [SimplyConnectedSpace X]

/-- A generator at the origin extends to a family of actual local generators whose
coordinates are locally constant in topological charts. Simple connectivity is used
only to lift the identity to the generator covering. -/
theorem exists_generator_family_of_simplyConnected (n : ℕ)
    (c : Generators (integralLocalHomology n (0 : E))) :
    ∃ μ : ∀ x : X, Generators (integralLocalHomology n x),
      ∀ p : X, ∃ (U : Set X) (hU : U ⊆ (chartAt E p).source), IsOpen U ∧ p ∈ U ∧
        ∀ x (hx : x ∈ U), chartNormalization n p x (hU hx) (μ x) =
          chartNormalization n p p (mem_chart_source E p) (μ p) := by
  classical
  let F := Generators (integralLocalHomology n (0 : E))
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := discreteTopology_bot F
  let Z := localHomologyGeneratorCore (E := E) (X := X) n
  let p₀ : X := Classical.arbitrary X
  let e₀ : Z.TotalSpace := ⟨p₀, c⟩
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) :=
    FiberBundle.isCoveringMap
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  obtain ⟨s, ⟨_, hs⟩, _⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) p₀ e₀ rfl
  have hproj (x : X) : (s x).1 = x := congrFun hs x
  let coord (x : X) : F := (s x).2
  let μ (x : X) : Generators (integralLocalHomology n x) :=
    generatorsCongr (chartNormalization n x x (mem_chart_source E x)).symm (coord x)
  refine ⟨μ, ?_⟩
  intro p
  let t := Z.localTriv p
  have hsp : s p ∈ t.source := by
    rw [t.mem_source]
    change (s p).1 ∈ (chartAt E p).source
    rw [hproj p]
    exact mem_chart_source E p
  have hcont : ContinuousAt (fun x => (t (s x)).2) p :=
    continuous_snd.continuousAt.comp
      (t.continuousAt hsp |>.comp s.continuous.continuousAt)
  have hconst : ∀ᶠ x in 𝓝 p, (t (s x)).2 = (t (s p)).2 :=
    hcont.eventually ((isOpen_discrete ({(t (s p)).2} : Set F)).mem_nhds rfl)
  have hmem : ∀ᶠ x in 𝓝 p, x ∈ (chartAt E p).source :=
    (chartAt E p).open_source.mem_nhds (mem_chart_source E p)
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp (hmem.and hconst)
  refine ⟨U, fun x hx => (hU x hx).1, hUo, hpU, ?_⟩
  have hcoord (x : X) (hx : x ∈ (chartAt E p).source) :
      chartNormalization n p x hx (μ x) = ((t (s x)).2 : integralLocalHomology n (0 : E)) := by
    have ht : (t (s x)).2 = generatorChartChange n x p x (coord x) := by
      change (Z.localTriv p (s x)).2 = _
      rw [Z.localTriv_apply]
      change generatorChartChange n (s x).1 p (s x).1 (coord x) = _
      rw [hproj x]
    rw [ht, generatorChartChange_apply n x p x (mem_chart_source E x) hx]
    rfl
  intro x hx
  rw [hcoord x (hU x hx).1, hcoord p (mem_chart_source E p), (hU x hx).2]

end Smoothability.TopOrientation
