/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStagePredicate

/-!
# Examples: stages built from a local flow limit

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24, TeX
l.6240–6242, as Claim 9.24.1 consumes it (lane B1P on scout S-924B's plan; review R-B1R's
advisories A1, A2, A5).

1. The delivered B1.4 `exists_parabolicStage_density_limit`, statement taken from the library,
   from `ParabolicStage.exists_isOfLocalFlowLimit` and
   `ParabolicStage.exists_density_limit_of_isOfLocalFlowLimit`.
2. A stage from `ParabolicStage.exists_isOfLocalFlowLimit`, reindexed along the subsequence of
   its density limit: again built from a local flow limit, with the density limit along every
   subsequence, the full sequence included (the form B3(a) consumes).
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-- The delivered B1.4 (Theorem 9.24, TeX l.6242; S-924B's step B1.4) from the predicate form:
a stage built from a local flow limit, and its density limit. -/
example : type_of% @exists_parabolicStage_density_limit.{u, v} := by
  intro I P A C J H hS hI hIn hcompat xInf xs hconv D Tm Tp Cc c a b r hD hc hP hTm ha0 hb0 hTp ha
    hb hr hrD
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit hS hI hIn hcompat xInf xs hconv
    hD hc hP hTm ha0 hb0 hTp ha hb hr hrD
  exact ⟨St, St.exists_density_limit_of_isOfLocalFlowLimit hSt⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- A stage with its density limit along the full sequence and every subsequence (Theorem 9.24,
TeX l.6242, for the diagonal arguments of Claim 9.24.1; S-924B's step B1.4): the stage of
`ParabolicStage.exists_isOfLocalFlowLimit`, reindexed along the subsequence of
`ParabolicStage.exists_density_limit_along_subseq`, is again built from a local flow limit. -/
example {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    {D Tm Tp Cc c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hTm : -Tm < a) (ha0 : a < 0) (hb0 : 0 < b) (hTp : b < Tp)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    (hr : 0 < r) (hrD : r < D) :
    ∃ St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r, St.IsOfLocalFlowLimit ∧
      ∃ v : ℝ × St.domain → ℝ, (∀ z ∈ Ioo a b ×ˢ (univ : Set St.domain), 0 ≤ v z) ∧
      ∀ κ : ℕ → ℕ, StrictMono κ → CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
        (fun k z => pullFun (St.chart (κ k)) (St.toCarrier (κ k))
          (nonterminalDensity (hI (some (St.sub (κ k)))) (P (some (St.sub (κ k)))).conjugate)
          (((xs (St.sub (κ k))).time : ℝ) + z.1, z.2)) v := by
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit hS hI hIn hcompat xInf xs hconv
    hD hc hP hTm ha0 hb0 hTp ha hb hr hrD
  obtain ⟨φ, hφ, v, -, hv, -, hlim⟩ := St.exists_density_limit_along_subseq hSt
  exact ⟨St.reindex φ hφ, hSt.reindex hφ, v, hv, hlim⟩

end Bamler.MetricFlow.SmoothConvergence
