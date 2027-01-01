/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LiftedDensity
import RicciFlow.Analysis.Elliptic.SectionDeterminant
import RicciFlow.Analysis.Elliptic.ChartDensityMix

/-! # Geometric volume formulas imply the regular matrix equation -/

open Filter Real Set
open scoped ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y W Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Y] [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
  [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {d n : ℕ}
  {C : RegularMassChart X Y n} {τ σ : Measure X} {V : Measure W} {ν : ℕ → Measure W}
  {κ : X → W} {q : W → Y} {p : W → Z} {b : Z → ℝ} {ρ : Fin d → Z → ℝ}
  {a : Fin d → ℝ} {δ : ℕ → ℝ} {old : ℕ → W → ℝ} {U : ℕ → Y → ℝ}
  {P : ℕ → Set (W → ℝ)} {m : ℕ → (W → ℝ) → Measure W} {v : Y → ℝ} {h : ℝ}

/-- These are geometric formulas for the smooth volume V and the metric
volume of a continuous potential whose restriction is the recorded smooth
function. They contain no exponential source term. -/
def HasLiftedVolumes (C : RegularMassChart X Y n) (τ : Measure X) (κ : X → W) (V : Measure W)
    (δ : ℕ → ℝ) (old : ℕ → W → ℝ) (U : ℕ → Y → ℝ) (m : ℕ → (W → ℝ) → Measure W)
    (H : X → Matrix (Fin n) (Fin n) ℂ) (r : X → ℝ) : Prop :=
  MeasurableEmbedding C.inclusion ∧ MeasurableEmbedding κ ∧ Continuous κ ∧
    Continuous r ∧ (∀ x, 0 < r x) ∧
    V = (τ.withDensity (fun x => ENNReal.ofReal (r x))).map κ ∧
    ∀ j, let G := fun x => C.jetMatrix x (U j) (C.background x + δ j • H x)
      Continuous (old j ∘ κ) ∧ (∀ x, (G x).PosDef) ∧
      Continuous (fun x => (G x).topCoefficient) ∧
      (∀ w, Continuous w → U j ∘ C.inclusion = w ∘ κ →
        m j w = (τ.withDensity (fun x => ENNReal.ofReal (G x).topCoefficient)).map κ)

/-- Recover the coordinate equation from the measure equation. The map p
is the identity on the spatial model and projection on a product. -/
theorem HasLiftedVolumes.equation [σ.IsOpenPosMeasure]
    {H : X → Matrix (Fin n) (Fin n) ℂ} {r : X → ℝ}
    (vol : C.HasLiftedVolumes τ κ V δ old U m H r)
    (eq : HasSmoothedEquations C.inclusion κ q δ v U old h P m ν)
    (data : HasDivisorWeights b ρ a) (small : ∀ j, δ j ∈ Ioc 0 1)
    (mp : Measurable p) (cp : Continuous p) (mq : Measurable q)
    (over : ∀ x, q (κ x) = C.inclusion x)
    (mass : σ.map C.inclusion =
      (V.withDensity (fun z => ENNReal.ofReal (sectionVolume b ρ a 0 (p z)))).map q)
    (approx : ∀ j, ν j =
      V.withDensity (fun z => ENNReal.ofReal (sectionVolume b ρ a (δ j) (p z)))) :
    C.HasSectionEquation τ σ (p ∘ κ) b ρ a δ U (fun j => old j ∘ κ) h H r := by
  obtain ⟨inc, emb, ck, cr, pr, smooth, geom⟩ := vol
  have base := recover_regular_volume emb.measurable mq inc over cr.measurable pr smooth
    ((data.measurable_volume 0).comp mp) mass
  have full : τ.IsOpenPosMeasure := by
    constructor
    intro O ho ne he
    have empty : σ O = 0 := by rw [base]; exact withDensity_absolutelyContinuous _ _ he
    exact (ho.measure_pos σ ne).ne' empty
  refine ⟨cr, pr, base, ?_⟩
  intro j x
  obtain ⟨mo, _, Q, w, _, fixed, sol, rest⟩ := eq j
  obtain ⟨co, pos, cd, det⟩ := geom j
  have tr := transfer_regular_volume emb.measurable cr.measurable pr smooth
    ((data.measurable_volume (δ j)).comp mp)
  have density := sol.regular_density fixed emb ck mo co cd (fun y => (pos y).topCoefficient_pos)
    (cr.mul ((data.continuous_volume (small j).1).comp (cp.comp ck)))
    (fun y => mul_pos (pr _) (data.smooth_positive (small j).1 _))
    ((approx j).trans tr) (det w (fixed.continuous w sol.1) rest)
  have value : w (κ x) = U j (C.inclusion x) := congrFun rest.symm x
  exact ⟨pos x, by simpa only [value, Pi.mul_apply, Function.comp_apply] using density x⟩

end MeasureTheory.RegularMassChart
