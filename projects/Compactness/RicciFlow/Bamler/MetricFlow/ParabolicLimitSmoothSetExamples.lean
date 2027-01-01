/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitSmoothSet
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingCore
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingExamples
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateKernel
import RicciFlow.Bamler.MetricFlow.Lemma923RStarExamples

/-!
# Examples for lane B7 and the glue of `ParabolicLimitVanishingCore`

Theorem 9.24 (TeX `synthflow31-arxiv-2.tex` l.6229–6287), lane B7 and the B4c-G-free part of the
core of B8 (scout S-924D §1, §3).

- B7 unfolded (`R*` membership as a nonempty type of witnesses of Definition 9.20, `P°` as the
  parabolic neighbourhood cut to the open window), proved by `exact`.
- **B7's hypotheses jointly, degenerate instance (`D ≤ 0`).** In every setting the cap and (U)
  hold at once when `D ≤ 0` and no time of `I^∞` is greatest: the slice ball, hence `P°`, is
  empty, so (U) is vacuous, and the cap is vacuous. Instance: the constant one-point sequence
  (`pointPair_setting`, `I^∞ = ℝ`) at its regular point, `D = 0`. Not exercised: (U) on a
  nonempty `P°` (it is B6's output; the library has no witnesses of Definition 9.20 at every point
  of a nonempty `P°`), and the cap at a greatest time.
- **The body of (U) is satisfiable at one point.** A witness with the `α`-bounds in the original
  sequence gives (U)'s clause at its point, with `ψ = id` (`uniformClause_of_witness`); at the
  point of the one-point sequence, with `pointWitness`, it holds.
- File 2: `supTendstoZero_sliceBall_of_nonpos` at `D' = 0`; `SupTendstoZero.mono_fun` on any ball
  with constant functions; `IdentifiesWith.eqOn_stageIdentification` given a stage built from a
  local flow limit, with `IdentifiesWith` from B4c.3 (`exists_kernel_extension`) and the bundle
  `emptyStageIdentification` (`D' ≤ 0`; the library has no concrete `ParabolicStage`);
  `exists_between_param` at numbers.

Labels: P for the examples and `uniformClause_of_witness`; `witnessComp` is D (data for the
examples). No K.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.SmoothSetExamples

open RicciFlow.Geometry Lemma923Map.Examples RegularClausesExamples ChartExportExamples
open VanishingExamples RStarExamples

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **B7 unfolded** (Theorem 9.24, TeX l.6270–6271): under the cap and (U), every point of the
parabolic neighbourhood `P(x; D, -T⁻, T)` with time in the open window `(t(x) - T⁻, t(x) + T)`
has a witness of Definition 9.20 along the original sequence. Proved by `exact` from B7. -/
example {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (d : ∀ n : ℕ, (P (some n)).flow.SpaceTime)
    (x : (P none).flow.regularPart) {D Tm T : ℝ}
    (hcap : ∀ tm, IsGreatest (P none).times tm →
      ((x : (P none).flow.SpaceTime).time : ℝ) + T ≤ tm)
    (hU : ∀ z ∈ Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd x D Tm T,
      ∃ α : ℝ, 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ wit : Witness (P := fun o => P (o.map (σ ∘ ψ))) (C.reindex (Option.map (σ ∘ ψ))) J
          (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
          (fun o => hcompat (o.map (σ ∘ ψ))) z,
          α ≤ wit.scale ∧ wit.scale ≤ α⁻¹ ∧
          ENNReal.ofReal α ≤ liminf (fun n => regularBallVolume (P := fun o => P (o.map (σ ∘ ψ)))
            (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
            (fun o => hcompat (o.map (σ ∘ ψ))) (some n) (wit.point n) wit.scale) atTop ∧
          ∀ᶠ n in atTop, α ≤ nonterminalDensity (hI ((some n).map (σ ∘ ψ)))
            (P ((some n).map (σ ∘ ψ))).conjugate (wit.point n)) :
    ∀ z : (P none).flow.regularPart,
      z ∈ (regularSpacetime hI hIn hcompat none).parabolicNbhd x D Tm T →
      (regularSpacetime hI hIn hcompat none).time z ∈
        Ioo ((regularSpacetime hI hIn hcompat none).time x - Tm)
          ((regularSpacetime hI hIn hcompat none).time x + T) →
      Nonempty (Witness C J hI hIn hcompat z.1) := by
  exact fun z h₁ h₂ =>
    openParabolicNbhd_subset_smoothSet hS hI hIn hcompat d x hcap hU ⟨z, ⟨h₁, h₂⟩, rfl⟩

/-- **B7's hypotheses jointly, degenerate case `D ≤ 0`** (Theorem 9.24, TeX l.6270–6271): `P°` is
empty, so (U) holds vacuously and B7 applies under the cap alone. Degenerate: (U) is not
exercised on a nonempty `P°`. -/
example {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (d : ∀ n : ℕ, (P (some n)).flow.SpaceTime) (x : (P none).flow.regularPart) {D Tm T : ℝ}
    (hD : D ≤ 0)
    (hcap : ∀ tm, IsGreatest (P none).times tm →
      ((x : (P none).flow.SpaceTime).time : ℝ) + T ≤ tm) :
    Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd x D Tm T ⊆
      smoothSet C J hI hIn hcompat := by
  refine openParabolicNbhd_subset_smoothSet hS hI hIn hcompat d x hcap ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, -⟩ := (regularSpacetime hI hIn hcompat none).mem_parabolicNbhd.1 hz.1
  exact (notMem_sliceBall_of_nonpos _ hD hy).elim

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

variable (C J) in
/-- A witness of Definition 9.20 along a subsequence `κ`, with the same scale and the points
`x_{κ k}` (the construction inside `isSmoothAt_comp_strictMono`, kept as data). Data for the
examples (D). -/
def witnessComp {z : (P none).flow.SpaceTime} (w : Witness C J hI hIn hcompat z) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) :
    Witness (P := fun o => P (o.map κ)) (C.reindex (Option.map κ)) J (fun o => hI (o.map κ))
      (fun o => hIn (o.map κ)) (fun o => hcompat (o.map κ)) z where
  scale := w.scale
  scale_pos := w.scale_pos
  point k := w.point (κ k)
  converges := (pointConvergesWithin_congr (extend_comp κ z w.point) J).mp
    (w.converges.comp_strictMono hκ)
  regular := hκ.tendsto_atTop.eventually w.regular
  unscathed := hκ.tendsto_atTop.eventually w.unscathed
  curvature := hκ.tendsto_atTop.eventually w.curvature
  volume := lt_of_lt_of_le w.volume hκ.tendsto_atTop.liminf_le_liminf_comp
  terminal ht := (w.terminal ht).comp_strictMono w.scale_pos w.regular hκ

/-- **The body of (U) from a witness with `α`-bounds in the original sequence** (Theorem 9.24,
the uniformity clause of Lemma 9.23 at l.6266, in the form of S-924D's (U)): take `ψ = id` and
the witness along `σ`. Infrastructure for the examples (P). -/
theorem uniformClause_of_witness {z : (P none).flow.SpaceTime} (w : Witness C J hI hIn hcompat z)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ w.scale) (h2 : w.scale ≤ α⁻¹)
    (h3 : ENNReal.ofReal α ≤
      liminf (fun n => regularBallVolume hI hIn hcompat (some n) (w.point n) w.scale) atTop)
    (h4 : ∀ᶠ n in atTop, α ≤ nonterminalDensity (hI (some n)) (P (some n)).conjugate (w.point n)) :
    ∃ α : ℝ, 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ wit : Witness (P := fun o => P (o.map (σ ∘ ψ))) (C.reindex (Option.map (σ ∘ ψ))) J
        (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
        (fun o => hcompat (o.map (σ ∘ ψ))) z,
        α ≤ wit.scale ∧ wit.scale ≤ α⁻¹ ∧
        ENNReal.ofReal α ≤ liminf (fun n => regularBallVolume (P := fun o => P (o.map (σ ∘ ψ)))
          (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
          (fun o => hcompat (o.map (σ ∘ ψ))) (some n) (wit.point n) wit.scale) atTop ∧
        ∀ᶠ n in atTop, α ≤ nonterminalDensity (hI ((some n).map (σ ∘ ψ)))
          (P ((some n).map (σ ∘ ψ))).conjugate (wit.point n) :=
  ⟨α, hα, fun σ hσ => ⟨id, strictMono_id, witnessComp C J w (hσ.comp strictMono_id), h1, h2,
    h3.trans (hσ.comp strictMono_id).tendsto_atTop.liminf_le_liminf_comp,
    (hσ.comp strictMono_id).tendsto_atTop.eventually h4⟩⟩

end Generic

/-- **B7's hypotheses jointly on the constant one-point sequence, degenerate (`D = 0`)**: at the
regular point `x₀` with `D = 0`, `T⁻ = T = 1`, the cap holds (no time of `ℝ` is greatest) and (U)
holds (`P°` is empty), and B7 applies. -/
example : Subtype.val '' (regularSpacetime (P := fun _ : Option ℕ => pointPair)
    (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
    pointPair_setting.regularPartsCompatible' none).openParabolicNbhd x₀ 0 1 1 ⊆
      smoothSet pointCorrespondence univ (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
        pointPair_setting.regularPartsCompatible' := by
  refine openParabolicNbhd_subset_smoothSet pointPair_setting _ _ _ (fun _ => basePoint) x₀
    (fun tm htm => absurd (lt_add_one tm) (htm.2 (mem_univ _)).not_gt) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, -⟩ := RicciFlowSpacetime.mem_parabolicNbhd _ |>.1 hz.1
  exact (notMem_sliceBall_of_nonpos _ le_rfl hy).elim

/-- **The body of (U) holds at the point of the one-point sequence** (S-924D's (U) at
`z = basePoint`, with `pointWitness` of scale `1/2` and `pointPair_margin_hyps`). -/
example : ∃ α : ℝ, 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ wit : Witness (P := fun o => (fun _ : Option ℕ => pointPair) (o.map (σ ∘ ψ)))
      (pointCorrespondence.reindex (Option.map (σ ∘ ψ))) univ (fun _ => ordConnected_univ)
      (fun _ => nontrivial_univ)
      (fun o => pointPair_setting.regularPartsCompatible' (o.map (σ ∘ ψ))) basePoint,
      α ≤ wit.scale ∧ wit.scale ≤ α⁻¹ ∧
      ENNReal.ofReal α ≤ liminf (fun n => regularBallVolume
        (P := fun o => (fun _ : Option ℕ => pointPair) (o.map (σ ∘ ψ)))
        (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
        (fun o => pointPair_setting.regularPartsCompatible' (o.map (σ ∘ ψ))) (some n)
        (wit.point n) wit.scale) atTop ∧
      ∀ᶠ n in atTop, α ≤ nonterminalDensity (F := pointPair.flow) ordConnected_univ
        pointPair.conjugate (wit.point n) := by
  obtain ⟨α, hα, h1, h2, -, h4, h5, -, -⟩ := pointPair_margin_hyps
  exact uniformClause_of_witness pointWitness hα h1 h2 h4 h5

/-! ### File 2 -/

/-- **`supTendstoZero_sliceBall_of_nonpos` at `D' = 0`** on the one-point sequence, for the
canonical density, at the limit time `t(x₀) + 1`. -/
example := RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos
  (𝓢 := regularSpacetime (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
    (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' none) x₀ le_rfl
  (((x₀ : pointPair.flow.SpaceTime).time : ℝ) + 1)
  (fun z => nonterminalDensity (F := pointPair.flow) ordConnected_univ pointPair.conjugate z.1)

/-- **`SupTendstoZero.mono_fun` on any ball** of any Ricci flow spacetime: `g = -1` has
`SupTendstoZero`, and `f = -2 ≤ g`. -/
example {I' : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I' 𝓜)
    (B : Set 𝓜) (T : ℝ) : 𝓢.SupTendstoZero B T (fun _ => -2) :=
  RicciFlowSpacetime.SupTendstoZero.mono_fun (g := fun _ => -1) (fun _ => by norm_num)
    fun _ hε => ⟨1, one_pos, fun _ _ _ _ _ _ => neg_one_lt_zero.trans hε⟩

section Stage

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **`IdentifiesWith.eqOn_stageIdentification`, given a stage** (Theorem 9.24(b), the K clause,
TeX l.6257–6261 and l.6275–6278): on a stage built from a local flow limit, B4c.3 gives `w` with
`IdentifiesWith` for the heat kernel `K(x̃, ·)`, `t(x̃) > t(x_∞) + b'`; with the bundle
`emptyStageIdentification` (`D' ≤ 0`), `a ≤ a'`, `T* < b' ≤ b`, every hypothesis holds. -/
example {H : ℝ≥0} (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    (hSt : St.IsOfLocalFlowLimit) (xInf : (P none).flow.SpaceTime)
    (h : xInf ∈ (P none).flow.regularPart)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ))) {D' a' Tstar b' : ℝ}
    (hD' : D' ≤ 0) (ha : a ≤ a') (hTb' : Tstar < b') (hb' : b' ≤ b)
    (xt : (P none).flow.SpaceTime) (hxt : (xInf.time : ℝ) + b' < xt.time) :
    ∃ w : ℝ × St.domain → ℝ, ∀ σ ∈ Ioo a' Tstar,
      ∀ y ∈ (emptyStageIdentification C J St xInf h a' Tstar hD').Y,
        w (σ, y) = (P none).flow.regularPartHeatKernel xt
          ((emptyStageIdentification C J St xInf h a' Tstar hD').χ (σ, y)) := by
  obtain ⟨w, -, hw⟩ := ParabolicStage.exists_kernel_extension hS St hSt xInf hbase hb' xt hxt
  exact ⟨w, hw.eqOn_stageIdentification _ ha hTb' hb'⟩

end Stage

/-- **`exists_between_param`** at `T* = 0`, `b = 1`, `t₀ = 0`, `u = 1/2`. -/
example : ∃ b' : ℝ, (0 : ℝ) < b' ∧ b' ≤ 1 ∧ (0 : ℝ) + b' < 1 / 2 :=
  exists_between_param one_pos (by norm_num)

end Bamler.MetricFlow.SmoothConvergence.SmoothSetExamples

end
