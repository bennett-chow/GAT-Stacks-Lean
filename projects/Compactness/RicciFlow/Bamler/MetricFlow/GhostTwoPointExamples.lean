/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GhostTwoPoint

/-!
# `ghostTwoPoint`: contract check and non-vacuity

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12
(TeX l.4969–4990), Claim 9.12.1 and the base-time step of its proof (TeX l.5076–5080). Plan:
scout S-GS (`SGSProbe.lean`, sha256 `21c98549…`). The witness is the dimension-0 form of the
ghost-sheet flow of scout S-TI3, verified by V-TI3.

- **Non-vacuity.** The witness is explicit. The example below exercises: the ghost-line chart is a
  genuine `RegularChart` (dimension `0`, nonempty carrier, times `(-∞, 0)`) through the ghost
  point, which lies in `regularPart`; `K(x; ·)` vanishes there for every later `x`; the flow
  satisfies neither `InitialDataAttainment` nor `IsHConcentrated H` for any `H`; and for every
  base time and base point the step-faithful heat flow is bounded by `1` and continuous at the
  base point, with a pullback discontinuous at the base time.
- **The probe's form of `regularChart_dim_eq_zero_ghostTwoPoint` is false**: a chart with empty
  time set satisfies Definition 9.11 (2)–(5) vacuously in any dimension (here `1`, on `ℝ¹`).
- **Contract check.** The headlines are restated from the probe text by `make-contract.sh` (P-GS
  evidence; line ranges only): the probe's proofs are replaced by the library's, and the two
  corrected statements get the time guard `(_ : φ.times)`, the only difference. The probe's
  unguarded `transitionsTimeIndependent_of_forall_dim_eq_zero` is derived from the guarded one. A
  silent `run_cmd` compares the types with `==`, with `Expr.equal` (binder names and annotations,
  hygienic suffixes of anonymous binders erased), and the universe parameters, and throws on any
  difference. Negative control: a renamed outer binder (`==` holds, `Expr.equal` fails).

Labels: **P**.
-/

open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal NNReal
open RicciFlow.Geometry

noncomputable section

namespace Bamler.MetricFlow

/-- **Non-vacuity of the refutation** (Thm 9.12, Claim 9.12.1, TeX l.4969–4990, l.5076–5080;
plan S-GS). -/
example : ghostTwoPointChart.dim = 0 ∧ Nonempty ghostTwoPointChart.Carrier ∧
    ghostTwoPointChart.times = Iio 0 ∧
    (∀ z, ghostTwoPointChart.toSpaceTime (z, ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩) =
      ghostTwoPointGhost ⟨-1, by norm_num⟩) ∧
    ghostTwoPointGhost ⟨-1, by norm_num⟩ ∈ ghostTwoPoint.regularPart ∧
    (∀ x : ghostTwoPoint.SpaceTime, (-1 : ℝ) < x.time →
      ghostTwoPoint.regularPartHeatKernel x (ghostTwoPointGhost ⟨-1, by norm_num⟩) = 0) ∧
    ¬ ghostTwoPoint.InitialDataAttainment ∧ (∀ H, ¬ ghostTwoPoint.IsHConcentrated H) ∧
    ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ ghostTwoPointChart.times) (z : ghostTwoPointChart.Carrier),
      ∃ u : (ghostTwoPoint.restrict (ghostTwoPointChart.times_inter_Ici_subset t₀)).HeatFlow,
        (∀ t y, |u.value t y| ≤ 1) ∧
        ContinuousAt (u.value ⟨t₀, ht₀, self_mem_Ici⟩) (ghostTwoPointChart.slice ⟨t₀, ht₀⟩ z) ∧
        ¬ ContinuousWithinAt (fun q : ℝ × ghostTwoPointChart.Carrier =>
            ghostTwoPointChart.pullback (ghostTwoPointChart.times_inter_Ici_subset t₀) u q.1 q.2)
          ((ghostTwoPointChart.times ∩ Ici t₀) ×ˢ univ) (t₀, z) :=
  ⟨rfl, ⟨show ghostTwoPointChart.Carrier from (0 : EuclideanSpace ℝ (Fin 0))⟩, rfl,
    fun _ => rfl, ghostTwoPointGhost_mem_regularPart _,
    fun x hx => regularPartHeatKernel_ghostTwoPoint_eq_zero x _ hx,
    not_initialDataAttainment_ghostTwoPoint, not_isHConcentrated_ghostTwoPoint, fun ht₀ z => by
      obtain ⟨u, -, h⟩ := ghostTwoPoint_not_continuousWithinAt_pullback_sliceData ht₀ z
      exact ⟨u, h⟩⟩

/-- **The probe's form of `regularChart_dim_eq_zero_ghostTwoPoint` is false** (Def 9.11; Thm 9.12,
Claim 9.12.1, TeX l.4969–4990; plan S-GS): a regular chart with empty time set, of dimension `1` on
`ℝ¹`. -/
example : ¬ ∀ (φ : ghostTwoPoint.RegularChart) (_ : φ.Carrier), φ.dim = 0 := fun h =>
  one_ne_zero (h
    { dim := 1
      Carrier := EuclideanSpace ℝ (Fin 1)
      times := ∅
      ordConnected_times := ordConnected_empty
      times_subset := empty_subset _
      metric := fun _ => DifferentialGeometry.euclideanMetric
      isRicciFlowOn := ⟨fun _ hc => False.elim hc, fun _ ht => False.elim ht⟩
      slice := fun t => False.elim t.2
      isOpenEmbedding := .of_isEmpty _
      localIsometry := fun t => False.elim t.2
      heat := fun _ hJ _ _ _ _ _ _ _ hc => False.elim (hJ hc)
      conjugate := fun _ hJ _ _ _ => ⟨fun _ _ => 0, fun _ ht => False.elim (hJ ht),
        fun _ ht => False.elim (hJ ht), fun _ hc => False.elim (hJ hc)⟩ }
    (0 : EuclideanSpace ℝ (Fin 1)))

-- BEGIN make-contract.sh (generated; do not edit)
universe u

variable {I : Set ℝ}

namespace GSContract

/-- Frozen: S-GS probe l.259–259 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem not_initialDataAttainment_ghostTwoPoint : ¬ ghostTwoPoint.InitialDataAttainment :=
  MetricFlow.not_initialDataAttainment_ghostTwoPoint

/-- Frozen: S-GS probe l.265–266 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem exists_not_initialDataAttainment :
    ∃ F : MetricFlow.{0} (Iio (0 : ℝ)), ¬ F.InitialDataAttainment :=
  MetricFlow.exists_not_initialDataAttainment

/-- Frozen: S-GS probe l.270–272 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem regularPartHeatKernel_ghostTwoPoint_eq_zero (x : ghostTwoPoint.SpaceTime)
    (s : Iio (0 : ℝ)) (hsx : (s : ℝ) < x.time) :
    ghostTwoPoint.regularPartHeatKernel x (ghostTwoPointGhost s) = 0 :=
  MetricFlow.regularPartHeatKernel_ghostTwoPoint_eq_zero x s hsx

/-- Frozen: S-GS probe l.281–284 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem exists_not_initialDataAttainment_and_regularPartHeatKernel_eq_zero :
    ∃ F : MetricFlow.{0} (Iio (0 : ℝ)), ¬ F.InitialDataAttainment ∧
      ∃ y ∈ F.regularPart, ∀ x : F.SpaceTime, (y.time : ℝ) < x.time →
        F.regularPartHeatKernel x y = 0 :=
  MetricFlow.exists_not_initialDataAttainment_and_regularPartHeatKernel_eq_zero

/-- Frozen: S-GS probe l.289–289 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem not_isHConcentrated_ghostTwoPoint (H : ℝ≥0) : ¬ ghostTwoPoint.IsHConcentrated H :=
  MetricFlow.not_isHConcentrated_ghostTwoPoint H

/-- Frozen: S-GS probe l.295–304 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem ghostTwoPoint_not_continuousWithinAt_pullback_sliceData {t₀ : ℝ}
    (ht₀ : t₀ ∈ ghostTwoPointChart.times) (z : ghostTwoPointChart.Carrier) :
    ∃ u : (ghostTwoPoint.restrict (ghostTwoPointChart.times_inter_Ici_subset t₀)).HeatFlow,
      u.value ⟨t₀, ht₀, self_mem_Ici⟩ = ghostTwoPointChart.sliceData ht₀ (fun _ => 1) ∧
      (∀ t y, |u.value t y| ≤ 1) ∧
      ContinuousAt (u.value ⟨t₀, ht₀, self_mem_Ici⟩) (ghostTwoPointChart.slice ⟨t₀, ht₀⟩ z) ∧
      ¬ ContinuousWithinAt
        (fun q : ℝ × ghostTwoPointChart.Carrier =>
          ghostTwoPointChart.pullback (ghostTwoPointChart.times_inter_Ici_subset t₀) u q.1 q.2)
        ((ghostTwoPointChart.times ∩ Ici t₀) ×ˢ univ) (t₀, z) :=
  MetricFlow.ghostTwoPoint_not_continuousWithinAt_pullback_sliceData ht₀ z

/-- Frozen: S-GS probe l.308–309 with the time guard (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
private
theorem transitionsTimeIndependent_of_forall_dim_eq_zero {F : MetricFlow.{u} I}
    (h : ∀ (φ : F.RegularChart) (_ : φ.Carrier) (_ : φ.times), φ.dim = 0) :
    F.TransitionsTimeIndependent :=
  MetricFlow.transitionsTimeIndependent_of_forall_dim_eq_zero h

/-- Frozen: S-GS probe l.312–313 with the time guard (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
private
theorem regularChart_dim_eq_zero_ghostTwoPoint (φ : ghostTwoPoint.RegularChart)
    (_ : φ.Carrier) (_ : φ.times) : φ.dim = 0 :=
  MetricFlow.regularChart_dim_eq_zero_ghostTwoPoint φ ‹_› ‹_›

/-- Frozen: S-GS probe l.315–315 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
theorem transitionsTimeIndependent_ghostTwoPoint : ghostTwoPoint.TransitionsTimeIndependent :=
  MetricFlow.transitionsTimeIndependent_ghostTwoPoint

/-- Frozen: S-GS probe l.319–320 (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private
def ghostTwoPointRegularPartSpacetime :
    RicciFlowSpacetime (Iio (0 : ℝ)) ghostTwoPoint.regularPart :=
  MetricFlow.ghostTwoPointRegularPartSpacetime

/-- Frozen: S-GS probe l.289–289, control: binder `H` renamed (Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
private
theorem gsCtlRenamedBinder (H₁ : ℝ≥0) : ¬ ghostTwoPoint.IsHConcentrated H₁ :=
  MetricFlow.not_isHConcentrated_ghostTwoPoint H₁

end GSContract

namespace GSProbeForm

/-- Frozen: S-GS probe l.308–309, unchanged: derived from the guarded form (Thm 9.12, Claim 9.12.1,
TeX l.4969–4990; plan S-GS). -/
private
theorem transitionsTimeIndependent_of_forall_dim_eq_zero {F : MetricFlow.{u} I}
    (h : ∀ (φ : F.RegularChart) (_ : φ.Carrier), φ.dim = 0) : F.TransitionsTimeIndependent :=
  MetricFlow.transitionsTimeIndependent_of_forall_dim_eq_zero fun φ a _ => h φ a

end GSProbeForm
-- END make-contract.sh

end Bamler.MetricFlow

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let get (n : Name) : CommandElabM ConstantInfo := do
    let some c := env.find? n | throwError "contract check: {n} is missing"
    return c
  let norm (e : Expr) : CommandElabM Expr := liftCoreM <| Core.transform e (post := fun
    | .forallE n t b i => return .done (.forallE n.eraseMacroScopes t b i)
    | .lam n t b i => return .done (.lam n.eraseMacroScopes t b i)
    | e => return .done e)
  let ns := `Bamler.MetricFlow
  let frozen (n : Name) := mkPrivateName env (ns ++ `GSContract ++ n)
  for n in [`not_initialDataAttainment_ghostTwoPoint, `exists_not_initialDataAttainment,
      `regularPartHeatKernel_ghostTwoPoint_eq_zero,
      `exists_not_initialDataAttainment_and_regularPartHeatKernel_eq_zero,
      `not_isHConcentrated_ghostTwoPoint, `ghostTwoPoint_not_continuousWithinAt_pullback_sliceData,
      `transitionsTimeIndependent_of_forall_dim_eq_zero, `regularChart_dim_eq_zero_ghostTwoPoint,
      `transitionsTimeIndependent_ghostTwoPoint, `ghostTwoPointRegularPartSpacetime] do
    let lib ← get (ns ++ n)
    let fr ← get (frozen n)
    unless lib.type == fr.type do
      throwError "contract check: the type of {n} differs from the frozen probe text"
    unless (← norm lib.type).equal (← norm fr.type) do
      throwError "contract check: a binder name or annotation of {n} differs (Expr.equal)"
    unless lib.levelParams == fr.levelParams do
      throwError "contract check: the universe parameters of {n} differ"
  let lib ← get (ns ++ `not_isHConcentrated_ghostTwoPoint)
  let ctl ← get (frozen `gsCtlRenamedBinder)
  unless lib.type == ctl.type && !(← norm lib.type).equal (← norm ctl.type) do
    throwError "contract check: negative control failed"

end
