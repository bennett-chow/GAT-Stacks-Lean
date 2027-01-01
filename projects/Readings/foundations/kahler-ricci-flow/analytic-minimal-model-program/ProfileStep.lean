/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SymmetricStep
import RicciFlow.Analysis.Elliptic.ApproximationStep

/-! # Common data for one step of an elliptic mesh

The measure, time increment, chart and operator are common to the
whole strip at this step. They can change at the next step.
-/

open Set Filter Real
open scoped ContDiff

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] {n : ℕ}
  {v u : X → ℝ → ℝ} {R : ℝ}

/-- A single elliptic step and regular short problems for the
inputs. Only one operator and one time step are allowed here. -/
def HasProfileStep (Y : Type*) (n : ℕ) (R : ℝ) (v u : X → ℝ → ℝ) : Prop :=
  ∃ (C : RegularMassChart X Y n) (P S : Set (X → ℝ)) (m : (X → ℝ) → Measure X)
    (τ μ : Measure X) (h : ℝ),
    SigmaFinite τ ∧ μ.IsOpenPosMeasure ∧ 0 < h ∧ IsLocalFixedMass P m ∧
    IsBoundedClass P ∧ C.HasVolumeClass τ P S m ∧
    ∀ r ∈ Icc (-R) R, Measurable (fun x => v x r) ∧
      SolvesExponentialStep P m μ h (fun x => v x r) (fun x => u x r) ∧
      HasShortSolutions P m μ h (fun x => v x r) (fun _ _ z => z ∈ S)

/-- Obtain the short problems from the same interior estimates as
in the spatial construction, retaining the regular volume law. -/
theorem HasProfileStep.of_interior [BorelSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A I : Type*} {D : A → LeviMean Y} {D₀ : I → LeviMean Y}
    {τ μ : Measure X} [SigmaFinite τ] [μ.IsOpenPosMeasure]
    {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {h : ℝ} {C : RegularMassChart X Y n}
    (model : C.HasStokesModel F D τ P m) (hh : 0 < h)
    (cover : HasDiskCover F D₀ C.inclusion (fun x => C.inclusion ∘ C.chart x) (range C.inclusion))
    (data : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ f, Continuous f →
      (∀ y ∈ range C.inclusion, HasStrictMeans (fun i => (D₀ i).interpolate t) y f) →
      (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
      C.HasInteriorApproximation D τ μ ((1 - t) * h) f)
    (weak : ∀ r ∈ Icc (-R) R, C.HasWeakInput D₀ (fun x => v x r))
    (solve : ∀ r ∈ Icc (-R) R, SolvesExponentialStep P m μ h (fun x => v x r)
      (fun x => u x r)) : HasProfileStep Y n R v u := by
  have ci := model.inducing.continuous
  have solver : C.SolvesStrictInputs D₀ P m μ h (fun _ _ z => z ∈ C.regularOutputs D) := by
    intro t ht half f cf strict smooth
    have hp : 0 < (1 - t) * h := mul_pos (by linarith) hh
    obtain ⟨z, lim⟩ := (data t ht half f cf strict smooth).limit ⟨model.inducing, model.dense⟩ cf hp
    exact ⟨z, lim.solve model (cf.comp ci).measurable, lim.regular.1⟩
  have moment := model.disks.moments
  refine ⟨C, P, C.regularOutputs D, m, τ, μ, h, inferInstance, inferInstance, hh,
    moment.fixed, boundedClass_of_meanClass model.admissible, moment.volumes, ?_⟩
  intro r hr
  refine ⟨?_, solve r hr, solver.short ci model.centers cover.moments (weak r hr)⟩
  obtain ⟨f, cf, eq, _⟩ := weak r hr
  rw [eq]
  exact (cf.comp ci).measurable

/-- Propagate both bounds with precisely the original constants. -/
theorem HasProfileStep.pass [OpensMeasurableSpace X] {d L B : ℝ}
    (step : HasProfileStep Y n R v u) (hd : 0 < d) (small : d ≤ R)
    (lip : ∀ x, ∀ r ∈ Icc (-R) R, |v x r - v x 0| ≤ L * |r|)
    (up : ∀ x, v x d + v x (-d) - 2 * v x 0 ≤ B) :
    (∀ x, ∀ r ∈ Icc (-R) R, |u x r - u x 0| ≤ L * |r|) ∧
      ∀ x, u x d + u x (-d) - 2 * u x 0 ≤ B := by
  obtain ⟨C, P, S, m, τ, μ, h, sf, op, hh, hm, bd, volume, sol⟩ := step
  obtain ⟨mc, sc, _⟩ := sol 0 ⟨by linarith, by linarith⟩
  constructor
  · intro x r hr
    obtain ⟨mr, sr, _⟩ := sol r hr
    exact sr.abs_sub_le sc hm hh mr mc (Eventually.of_forall fun z => lip z r hr) x
  obtain ⟨ma, sa, ua⟩ := sol d ⟨by linarith, small⟩
  obtain ⟨mb, sb, vb⟩ := sol (-d) ⟨neg_le_neg small, by linarith⟩
  exact sa.symmetric_of_short sb sc hm hh bd volume ma mb ua vb up

end MeasureTheory
