/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExportExamples

/-!
# Examples for Theorem 9.24 (`thm924`)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4,
Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6202–6215.

- **Contract check.** S-924B's frozen `thm924` (probe `S924BProbe.lean` l.138–181, with its `open`
  lines, `borelOf` and variable block; one line re-broken at 100 characters) is restated and
  proved by the library's `thm924`. A silent `run_cmd` compares the two types with `==`, with
  `Expr.equal` (every binder name and annotation, review R-AIR24 A1) and the universe parameters,
  and throws on any difference. Self-contained negative control (review R-AIR29 A1): the frozen
  type with its first outer binder renamed is still `==` to it, but not `Expr.equal`.
- **Non-vacuity.** On the constant one-point sequence every hypothesis of `thm924` holds jointly,
  and `thm924` gives its main conclusion there (after review R-AIR29's `rair29_point`). The guard
  branch, (a) and (b), is not exercised: nothing dies on this sequence, so `T* = T⁺` (R-AIR29 A9)
  and its premise `T* < T⁺` fails; the library has no flow in which `x_∞` dies before `T⁺`.

Labels: examples only.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Theorem924Contract

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The frozen `thm924`** (S-924B probe l.138–181, verbatim but for one line break), proved by
the library's `thm924`; the `run_cmd` below compares the two types. -/
private
theorem thm924 {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    xInf ∈ smoothSet C J hI hIn hcompat ∧
      ∃ h : xInf ∈ (P none).flow.regularPart, ∃ Tstar ∈ Ioc 0 Tp,
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm
          Tstar ⊆ smoothSet C J hI hIn hcompat ∧
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ D Tm Tstar ∧
        (regularSpacetime hI hIn hcompat none).RmBoundedOn
          ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm Tstar) Cc ∧
        (Tstar < Tp → (∃ s ∈ I none, (xInf.time : ℝ) + Tstar < s) →
          -- (a) no point of `P°(x_∞; D, -T⁻, T*)` survives until `t(x_∞) + T*`
          (∀ z ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm Tstar,
            (xInf.time : ℝ) + Tstar ∉ (regularSpacetime hI hIn hcompat none).survivalTimes z) ∧
          -- (b) the three sups over `B(x_∞, D')(t)` tend to `0` as `t ↗ t(x_∞) + T*`
          ∀ D' < D,
            (∀ xt : (P none).flow.SpaceTime, (xInf.time : ℝ) + Tstar < (xt.time : ℝ) →
              (regularSpacetime hI hIn hcompat none).SupTendstoZero
                ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
                ((xInf.time : ℝ) + Tstar)
                (fun z => (P none).flow.regularPartHeatKernel xt z.1)) ∧
            (∀ vInf : (P none).flow.SpaceTime → ℝ,
              IsChartDensityBefore (P none).flow ((xInf.time : ℝ) + Tstar)
                ((P none).conjugate.restrict (P none).flow inter_subset_left) vInf →
              (regularSpacetime hI hIn hcompat none).SupTendstoZero
                ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
                ((xInf.time : ℝ) + Tstar) (fun z => vInf z.1)) ∧
            (∀ tstar : ℝ, (xInf.time : ℝ) + Tstar < tstar →
              ∀ (μ : ((P none).flow.restrict (inter_subset_left :
                  (P none).times ∩ Iio tstar ⊆ (P none).times)).ConjugateHeatFlow)
                (vt : (P none).flow.SpaceTime → ℝ),
                IsChartDensityBefore (P none).flow tstar μ vt →
                (regularSpacetime hI hIn hcompat none).SupTendstoZero
                  ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
                  ((xInf.time : ℝ) + Tstar) (fun z => vt z.1))) :=
  _root_.Bamler.MetricFlow.SmoothConvergence.thm924 hS hI hIn hcompat xInf xs hconv htop D Tm Tp
    Cc c hD hTm hTp hc hP

end Bamler.MetricFlow.SmoothConvergence.Theorem924Contract

open Lean in
run_cmd do
  let env ← getEnv
  let get (n : Name) : Elab.Command.CommandElabM ConstantInfo := do
    let some c := env.find? n | throwError "contract check: {n} is missing"
    return c
  let ns := `Bamler.MetricFlow.SmoothConvergence
  let lib ← get (ns ++ `thm924)
  let fr ← get (mkPrivateName env (ns ++ `Theorem924Contract ++ `thm924))
  unless lib.type == fr.type do
    throwError "contract check: the type of thm924 differs from the frozen text"
  unless lib.type.equal fr.type do
    throwError "contract check: a binder name or annotation of thm924 differs (Expr.equal)"
  unless lib.levelParams == fr.levelParams do
    throwError "contract check: the universe parameters of thm924 differ"
  -- negative control (R-AIR29 A1): the first outer binder renamed
  let .forallE n d b bi := fr.type | throwError "contract check: the frozen type is not a ∀"
  let ren := Expr.forallE (n.appendAfter "'") d b bi
  unless ren == fr.type && !ren.equal fr.type do
    throwError "contract check: negative control failed (a renamed binder is not caught)"

/-! ## Non-vacuity: the hypotheses of `thm924` on the constant one-point sequence -/

namespace Bamler.MetricFlow.SmoothConvergence.Theorem924Examples

open RicciFlow.Geometry Lemma923Map Lemma923Map.Examples SmoothConvergence.Examples
  SmoothConvergence.ZeroDimExamples ChartExportExamples

attribute [local instance] borelOf

/-- `ℝ⁰`. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-- The regular part of the limit of the one-point sequence, as a Ricci flow spacetime. -/
local notation "𝓢∞" => regularSpacetime (P := fun _ : Option ℕ => pointPair)
  (fun _ => ordConnected_univ) (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible'
  none

/-- `R*` of the one-point sequence. -/
local notation "𝓡*" => smoothSet (P := fun _ : Option ℕ => pointPair) pointCorrespondence univ
  (fun _ => ordConnected_univ) (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible'

/-- The regular clauses at `basePoint` in `R^{some n}` (review R-AIR29's `rair29_cl`). -/
private theorem point_clauses (n : ℕ) : basePoint ∈ pointPair.flow.regularPart ∧
    RegularUnscathed (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
      (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
      basePoint (1 / 2) ∧
    RegularCurvatureBound (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
      (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
      basePoint (1 / 2) ∧
    ENNReal.ofReal ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal ≤
      regularBallVolume (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
        basePoint (1 / 2) :=
  regularClauses_of_bounds (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
    (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (o := some n)
    onePointChart (0 : ℝ⁰) (mem_univ 0) one_pos pointFlow_bounds
    fun _ _ => ⟨mem_univ _, univ_mem⟩

/-- **Non-vacuity of `thm924`** (Theorem 9.24, TeX l.6202–6205). The hypotheses of `thm924` hold
jointly on the constant one-point sequence (`H = 0`, `I^∞ = ℝ`, `x_i = x_∞ = basePoint`,
`D = 1/2`, `T^± = (1/2)²`, `C = (1/2)⁻²`, `c = |ℝ⁰|`; review R-AIR29's `rair29_point`), and
`thm924` gives there `x_∞ ∈ R*` and a `T* ∈ (0, T⁺]` with `P°(x_∞; D, -T⁻, T*) ⊆ R*` unscathed and
`|Rm| ≤ C` on it. The guard branch is vacuous here (`T* = T⁺`, R-AIR29 A9). -/
theorem thm924_point :
    ∃ h : basePoint ∈ pointPair.flow.regularPart, basePoint ∈ 𝓡* ∧
      ∃ T ∈ Ioc 0 ((1 / 2 : ℝ) ^ 2),
        Subtype.val '' (𝓢∞).openParabolicNbhd ⟨basePoint, h⟩ (1 / 2) ((1 / 2) ^ 2) T ⊆ 𝓡* ∧
        (𝓢∞).IsOpenUnscathed ⟨basePoint, h⟩ (1 / 2) ((1 / 2) ^ 2) T ∧
        (𝓢∞).RmBoundedOn ((𝓢∞).openParabolicNbhd ⟨basePoint, h⟩ (1 / 2) ((1 / 2) ^ 2) T)
          ((1 / 2) ^ 2)⁻¹ := by
  obtain ⟨hsm, h, T, hT, hsub, hU, hRm, -⟩ := thm924 (H := 0) pointPair_setting
    (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
    pointPair_setting.regularPartsCompatible' basePoint (fun _ => basePoint) basePoint_converges
    ⟨_, mem_univ _, lt_add_one _⟩ (1 / 2) ((1 / 2) ^ 2) ((1 / 2) ^ 2) (((1 / 2) ^ 2)⁻¹)
    ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal
    (by norm_num) (by norm_num) (by norm_num)
    (ENNReal.ofReal_pos.1 RegularClausesExamples.volume_zero_ofReal_pos)
    (Eventually.of_forall fun n => by
      obtain ⟨hreg, ⟨_, hU1⟩, ⟨_, hC2⟩, hvol⟩ := point_clauses n
      exact ⟨hreg, hU1.isOpenUnscathed, fun φ hφ p hp => hC2 φ hφ p
        (RicciFlowSpacetime.openParabolicNbhd_subset_parabolicNbhd _ _ _ _ _ hp), hvol⟩)
  exact ⟨h, hsm, T, hT, hsub, hU, hRm⟩

end Bamler.MetricFlow.SmoothConvergence.Theorem924Examples
