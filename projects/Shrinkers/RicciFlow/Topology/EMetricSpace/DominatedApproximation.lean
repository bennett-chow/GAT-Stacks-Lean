/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Choose
/-! # Extending distance-dominated indexed data to approximated points -/
open Set Filter
open scoped ENNReal Topology
namespace LipschitzWith
/-- Indexed data whose target distances are dominated by source distances extend
nonexpansively to every isometrically represented point approximated by the source
data. The actual extension has the same cross-distance bound, and every such
approximating sequence converges to it. Infinite distances and empty domains are allowed. -/
theorem exists_extension_of_approximations
    {A X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [CompleteSpace Y] [PseudoEMetricSpace Z]
    (i : X → Z) (hi : Isometry i) (f : A → Z) (g : A → Y)
    (hfg : ∀ a b, edist (g a) (g b) ≤ edist (f a) (f b))
    (happrox : ∀ x, ∃ p : ℕ → A, Tendsto (fun n => f (p n)) atTop (𝓝 (i x))) :
    ∃ G : X → Y, LipschitzWith 1 G ∧
      (∀ a x, edist (g a) (G x) ≤ edist (f a) (i x)) ∧
      ∀ x (p : ℕ → A), Tendsto (fun n => f (p n)) atTop (𝓝 (i x)) →
        Tendsto (fun n => g (p n)) atTop (𝓝 (G x)) := by
  choose p hp using happrox
  have hc (x : X) : CauchySeq (fun n => g (p x n)) := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp (hp x).cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hfg _ _).trans_lt (hN m hm n hn)⟩
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hcross (a : A) (x : X) : edist (g a) (G x) ≤ edist (f a) (i x) :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.edist (hG x))
      (tendsto_const_nhds.edist (hp x)) (Eventually.of_forall (fun n => hfg a (p x n)))
  refine ⟨G, ?_, hcross, ?_⟩
  · intro x y
    have h := le_of_tendsto_of_tendsto ((hG x).edist (hG y))
      ((hp x).edist (hp y)) (Eventually.of_forall (fun n => hfg (p x n) (p y n)))
    simpa only [ENNReal.coe_one, one_mul, hi.edist_eq] using h
  · intro x q hq
    rw [tendsto_iff_edist_tendsto_0]
    have hlim := hq.edist (tendsto_const_nhds (x := i x))
    simp only [edist_self] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => hcross (q n) x)
end LipschitzWith
