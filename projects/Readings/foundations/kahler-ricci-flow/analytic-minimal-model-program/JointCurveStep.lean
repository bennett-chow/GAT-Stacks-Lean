/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CurveSlices
import RicciFlow.Analysis.Elliptic.CurveCap
import RicciFlow.Analysis.Elliptic.MeasuredProduct
import RicciFlow.Analysis.Elliptic.JointClockStep

/-! # From holomorphic disks to joint preservation in the implicit step -/

open scoped ContDiff
open Set Filter Function AddCircle

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X] [T2Space X] [SigmaCompactSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h L : ℝ} {J : E →L[ℝ] E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- The continuous input can be tested on arbitrary lifted holomorphic
disks. In particular, a disk from an overlapping patch need not be
affine in the chart where positivity was checked. The converse only
needs small disks measuring the distinguished real Hessian trace. -/
theorem HasPositiveJointCurrent.of_curve_charts
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} {frame : RegularMassChart X Y d}
    (model : frame.HasMomentModel F D τ P m)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    {A₀ : Type*} {D₀ : A₀ → Real.LeviMean Y} (semi : ∀ i, 0 ≤ (D₀ i).background)
    (spatial : Real.HasMomentCover F D₀ frame.inclusion
      (fun x => frame.inclusion ∘ frame.chart x) (range frame.inclusion))
    (sq : ∀ v, J (J v) = -v)
    (spatialDisks : Real.HasSliceCurves D₀ J b₀ U (fun i => frame.inclusion ∘ ι i)
      (range frame.inclusion) R)
    (extensions : ∀ r, ∃ g : Y → ℝ, Continuous g ∧ ∀ x, g (frame.inclusion x) = v x r)
    (outside : ∀ r, ∃ s, |s| ≤ R ∧ ∀ x, v x s = v x r)
    (solver : frame.SolvesStrictInputs D₀ P m σ h (fun _ _ _ => True))
    (ν : Measure (AddCircle (2 * R) × AddCircle (2 * R))) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (product :
      let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
      ∀ C : ℝ, 0 < C →
      ∀ᶠ M in atTop, ∃ Q n, frame.HasProductVolumes τ ν M Q n ∧
        ∃ (A' A'' : Type*) (T : A' → Real.LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R)))
          (S : A'' → Real.LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R)))
          (τ' : Measure (X × AddCircle (2 * R) × AddCircle (2 * R)))
          (pc : RegularMassChart (X × AddCircle (2 * R) × AddCircle (2 * R))
            (Y × AddCircle (2 * R) × AddCircle (2 * R)) (d + 1)),
          pc.HasMomentModel (F × ℂ) T τ' Q n ∧
          Real.HasMomentCover (F × ℂ) S pc.inclusion
            (fun x => pc.inclusion ∘ pc.chart x) (range pc.inclusion) ∧
          (∀ p, pc.inclusion p = (frame.inclusion p.1, p.2)) ∧
          (∀ t : ℝ, 0 < t → t < R → Real.HasCapCurves S J b₀ U
            (fun i => frame.inclusion ∘ ι i) (range pc.inclusion) C t) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ f, Continuous f →
            (∀ y ∈ range pc.inclusion, Real.HasStrictMeans (fun i => (S i).interpolate t) y f) →
            (∀ x, ContDiffAt ℝ ∞ ((f ∘ pc.inclusion) ∘ pc.chart x) 0) →
            ∃ u, SolvesExponentialStep Q n (σ.prod ν) ((1 - t) * h) (f ∘ pc.inclusion) u ∧
              ∀ i, HasMeasuredProductChart H (fun j => (S j).interpolate t) pc.inclusion f
                (U i) R J (b i) (ι i) (squareQuotient (2 * R))
                n (σ.prod ν) M C ((1 - t) * h) u) :
    ∃ u : X → ℝ → ℝ,
      (∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r)) ∧
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  choose g cg rep using extensions
  let f : Y → ℝ → ℝ := fun y r => g r y
  have ext (x : X) (r : ℝ) : f (frame.inclusion x) r = v x r := rep r x
  have bound := Real.slope_of_dense (f := f) (L := L) model.dense cg
    (fun x r s => by rw [ext, ext]; exact lip x r s)
  have maps (i : I) := model.inducing.continuous.comp (charts i)
  have lifted (i : I) : HasPositiveJointCurrent μ (U i) R J (b₀ i)
      (fun x => f (frame.inclusion (ι i x))) := by
    have eq : (fun x => f (frame.inclusion (ι i x))) = (fun x => v (ι i x)) :=
      funext fun x => funext fun r => ext _ r
    rw [eq]
    exact old i
  refine HasPositiveJointCurrent.of_strict_solvers model H hr hh ho charts pos bg old hl
    lip semi spatial ?_ solver ν ?_
  · intro r
    obtain ⟨s, hs, eq⟩ := outside r
    exact ⟨g s, cg s, funext fun x => ((rep s x).trans (eq x)).symm,
      spatialDisks.weak hr sq ho maps (f := f) cg bound lifted hs⟩
  intro _ C K hc collar current V _ same
  obtain ⟨t, ht, gap, seam⟩ := collar
  filter_upwards [product C hc] with M hM
  obtain ⟨Q, n, volume, A', A'', T, S, τ', pc, pm, cover, inc, disks, solve⟩ := hM
  obtain ⟨G, cont, val, weak⟩ := (disks t ht gap).extend sq ho maps model.dense
    (f := f) cg ext hr hl hc lip gap seam same current
  refine ⟨Q, n, volume, A', A'', T, S, τ', pc, pm, cover, ⟨G, cont, ?_, weak⟩, ?_⟩
  · funext p
    rw [comp_apply, inc]
    exact (val _ _).symm
  intro l hl hl' g cg strict smooth
  obtain ⟨u, eq, geo⟩ := solve l hl hl' g cg strict smooth
  exact ⟨u, eq, fun i => (geo i).exact_chart cg strict⟩

end MeasureTheory
