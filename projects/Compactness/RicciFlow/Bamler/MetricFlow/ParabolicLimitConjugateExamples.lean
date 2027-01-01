/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateKernel

/-!
# Examples: Claim 9.24.1(c) for conjugate heat kernels

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252, proof l.6257–6261). Lane B4c (kernel path) on scout S-924C's plan.

1. B4c.3 (`ParabolicStage.exists_kernel_extension`) with the two statement shapes
   `ParabolicStage.IsConjugateSolutionOn` and `ParabolicStage.IdentifiesWith` unfolded, proved by
   `exact` from the library statement: the shapes are abbreviations, not hidden hypotheses.
2. Non-vacuity of B4c.3's hypotheses: under the hypotheses of `exists_parabolicStage` (with the
   guard `t(x∞) + b < s ∈ I^∞`), there are a stage built from a local flow limit
   (`ParabolicStage.exists_isOfLocalFlowLimit`), base times converging (from the within-convergence
   of the base points), `b' = b` and a point `x̃` of `X^∞` at the guard time `s`; B4c.3 then gives
   its extension. Exercised: all hypotheses of B4c.3 jointly, generically in `Setting`. Not
   exercised: a concrete `Setting` (the library has none with a parabolic stage), and the premise
   of `IdentifiesWith` (within-convergent stage points, which B8 takes from Claim 9.24.1(b), lane
   B4ab).
-/

open Set Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- B4c.3 with `IsConjugateSolutionOn` and `IdentifiesWith` unfolded (Theorem 9.24,
Claim 9.24.1(c), TeX l.6252; S-924C step B4c.3 on S-924B's B4 plan, with the lead's
`IdentifiesWith` over `R*` of the stage's sequence), by `exact` from the library statement. V-9
(Claim 4(e)): `K(x̃, ·)` is used only before `t(x̃)`. -/
example {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
    {D Tm Tp a b r : ℝ} {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    (xInf : (P none).flow.SpaceTime)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    {b' : ℝ} (hb' : b' ≤ b) (xt : (P none).flow.SpaceTime)
    (hxt : (xInf.time : ℝ) + b' < xt.time) :
    ∃ w : ℝ × St.domain → ℝ,
      (ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ w (Ioo a b' ×ˢ univ) ∧
        (∀ z ∈ Ioo a b' ×ˢ (univ : Set St.domain), 0 ≤ w z) ∧
        ∀ σ ∈ Ioo a b', ∀ x : St.domain, HasDerivAt (fun σ' => w (σ', x))
          (-(DifferentialGeometry.Geometry.Operator.laplacian
              (DifferentialGeometry.Geometry.Connection.LeviCivita (St.limit σ)) (St.limit σ)
              (fun z => w (σ, z)) x -
            DifferentialGeometry.Geometry.Curvature.metricScalarAt (St.limit σ) x * w (σ, x))) σ) ∧
      ∀ σ ∈ Ioo a b', ∀ y : St.domain,
        ∀ z ∈ smoothSet (P := fun o => P (o.map St.sub)) (C.reindex (Option.map St.sub)) J
          (fun o => hI (o.map St.sub)) (fun o => hIn (o.map St.sub))
          (fun o => hcompat (o.map St.sub)),
        ∀ ys : ∀ k, (P (some (St.sub k))).flow.SpaceTime,
        (∀ k (h : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times),
          ys k = (St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, h⟩)) →
        (C.reindex (Option.map St.sub)).PointConvergesWithin
          (fun o => (extend (P := fun o => P (o.map St.sub)) z ys o).time)
          (fun o => (extend (P := fun o => P (o.map St.sub)) z ys o).point) J →
        w (σ, y) = (P none).flow.regularPartHeatKernel xt z :=
  St.exists_kernel_extension hS hSt xInf hbase hb' xt hxt

/-- **Non-vacuity of B4c.3** (Theorem 9.24, Claim 9.24.1(c), TeX l.6252; S-924C step B4c.3 on
S-924B's B4 plan): under the hypotheses of `exists_parabolicStage` with the guard
`t(x∞) + b < s ∈ I^∞`, a stage built from a local flow limit, converging base times, `b' = b` and
a point `x̃` at time `s` satisfy all hypotheses of `ParabolicStage.exists_kernel_extension`, which
gives the extension of `K(x̃, ·)`. V-9 (Claim 2): the guard keeps the stage below `t_max`. -/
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
      Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) ∧
      ∃ xt : (P none).flow.SpaceTime, (xInf.time : ℝ) + b < xt.time ∧
        ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b w ∧
          St.IdentifiesWith C J b w ((P none).flow.regularPartHeatKernel xt) := by
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit hS hI hIn hcompat xInf xs hconv
    hD hc hP hTm ha0 hb0 hTp ha hb hr hrD
  have hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((pointConvergesWithin_iff C _ _ J).1 hconv).1
  obtain ⟨s, hsI, hbs⟩ := hb
  have hsP : s ∈ (P none).times := hS.fullyDefined none hsI
  obtain ⟨p⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure
    ((P none).conjugate.probability ⟨s, hsP⟩).toMeasure
  exact ⟨St, hSt, hbase, ⟨⟨s, hsP⟩, p⟩, hbs,
    St.exists_kernel_extension hS hSt xInf hbase le_rfl ⟨⟨s, hsP⟩, p⟩ hbs⟩

end Bamler.MetricFlow.SmoothConvergence
