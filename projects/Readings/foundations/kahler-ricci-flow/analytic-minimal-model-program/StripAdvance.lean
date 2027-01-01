/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripFamily

/-! # Closing the elliptic step under iteration

Starting from a strip family, obtain another strip family in the new
background together with the shared equations needed for the mesh.
-/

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

/-- Apply the joint elliptic construction once. The spatial solver
also supplies regular short problems. The common operator ensures
that equal inputs outside the strip still have equal outputs. -/
theorem IsStripFamily.advance
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} [SigmaFinite τ] {frame : RegularMassChart X Y d}
    (model : frame.HasStokesModel F D τ P m)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (family : IsStripFamily μ U R L J b₀ ι frame.inclusion v) (hl : 0 ≤ L)
    {A₀ : Type*} {D₀ : A₀ → Real.LeviMean Y} (semi : ∀ i, 0 ≤ (D₀ i).background)
    (spatial : Real.HasDiskCover F D₀ frame.inclusion
      (fun x => frame.inclusion ∘ frame.chart x) (range frame.inclusion))
    (sq : ∀ v, J (J v) = -v)
    (spatialDisks : Real.HasSliceCurves D₀ J b₀ U (fun i => frame.inclusion ∘ ι i)
      (range frame.inclusion) R)
    (spatialData : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ f, Continuous f →
      (∀ y ∈ range frame.inclusion, Real.HasStrictMeans (fun i => (D₀ i).interpolate t) y f) →
      (∀ x, ContDiffAt ℝ ∞ ((f ∘ frame.inclusion) ∘ frame.chart x) 0) →
      frame.HasInteriorApproximation D τ σ ((1 - t) * h) f)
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
          pc.HasStokesModel (F × ℂ) T τ' Q n ∧
          Real.HasDiskCover (F × ℂ) S pc.inclusion
            (fun x => pc.inclusion ∘ pc.chart x) (range pc.inclusion) ∧
          (∀ p, pc.inclusion p = (frame.inclusion p.1, p.2)) ∧
          (∀ t : ℝ, 0 < t → t < R → Real.HasCapCurves S J b₀ U
            (fun i => frame.inclusion ∘ ι i) (range pc.inclusion) C t) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ f, Continuous f →
            (∀ y ∈ range pc.inclusion, Real.HasStrictMeans (fun i => (S i).interpolate t) y f) →
            (∀ x, ContDiffAt ℝ ∞ ((f ∘ pc.inclusion) ∘ pc.chart x) 0) →
            pc.HasInteriorApproximation T τ' (σ.prod ν) ((1 - t) * h) f ∧
              (∀ u, SolvesExponentialStep Q n (σ.prod ν) ((1 - t) * h) (f ∘ pc.inclusion) u →
              ∀ i, HasAxisProductChart (F × ℂ) H (fun j => (S j).interpolate t) pc.inclusion f
                (U i) R J (b i) (ι i) (squareQuotient (2 * R))
                n (σ.prod ν) M C ((1 - t) * h) u)) :
    ∃ u : X → ℝ → ℝ, HasProfileStep Y d R v u ∧
      IsStripFamily μ U R L J b ι frame.inclusion u ∧
      ∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r) := by
  obtain ⟨old, lip, extensions, outside⟩ := family
  obtain ⟨u, sol, current, slope⟩ :=
    HasPositiveJointCurrent.of_interior_approximations model H hr hh ho charts pos bg old hl
      lip semi spatial sq spatialDisks extensions outside spatialData ν product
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
  refine ⟨u, HasProfileStep.of_interior model hh spatial spatialData ?_ (fun r _ => sol r),
    ⟨current, slope, ?_, ?_⟩, sol⟩
  · intro r hr'
    exact ⟨g r, cg r, funext fun x => (rep r x).symm,
      spatialDisks.weak hr sq ho maps (f := f) cg bound lifted (abs_le.mpr hr')⟩
  · intro r
    obtain ⟨w, cw, eq, _⟩ := (model.admissible _).mp (sol r).1
    exact ⟨w, cw, fun x => congrFun eq.symm x⟩
  intro r
  obtain ⟨s, hs, eq⟩ := outside r
  have same : (fun x => v x s) = (fun x => v x r) := funext eq
  have left := sol s
  rw [same] at left
  have meas : Measurable (fun x => v x r) := by
    have h : (fun x => v x r) = g r ∘ frame.inclusion := funext fun x => (rep r x).symm
    rw [h]
    exact ((cg r).comp model.inducing.continuous).measurable
  exact ⟨s, hs, fun x =>
    congrFun (left.unique (sol r) model.disks.moments.fixed hh meas) x⟩

end MeasureTheory
