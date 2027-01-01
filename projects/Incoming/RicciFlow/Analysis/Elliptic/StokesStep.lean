/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskModel
import RicciFlow.Analysis.Elliptic.MixedPowers
import RicciFlow.Analysis.Elliptic.JointAxisStep

/-! # A chart model with mixed products and tested Stokes identities -/

open Set Real Topology Filter
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ}

/-- A smooth volume law, disk geometry and a mixed measure
on which integration by parts is available one slot at a time. -/
structure HasStokesModel (C : RegularMassChart X Y n)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (τ : Measure X) (P : Set (X → ℝ))
    (m : (X → ℝ) → Measure X) : Prop where
  inducing : IsInducing C.inclusion
  dense : DenseRange C.inclusion
  admissible : IsMeanClass D C.inclusion P
  centers : ∀ x, Tendsto (C.inclusion ∘ C.chart x) (𝓝 0) (𝓝 (C.inclusion x))
  reference : ∃ a : Y → ℝ, Continuous a ∧ ∀ y ∈ range C.inclusion, HasStrictMeans D y a
  volume : ∀ f : Y → ℝ, Continuous f → (∀ y ∈ range C.inclusion, HasStrictMeans D y f) →
    (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
    f ∘ C.inclusion ∈ P ∧ (∀ x v, 0 ≤ (C.spatialMatrix (f ∘ C.inclusion) x).chartValue v) ∧
      Measurable (fun x => (C.spatialMatrix (f ∘ C.inclusion) x).topCoefficient) ∧
      m (f ∘ C.inclusion) = τ.withDensity fun x =>
        ENNReal.ofReal (C.spatialMatrix (f ∘ C.inclusion) x).topCoefficient
  patches : HasDiskCover E D C.inclusion (fun x => C.inclusion ∘ C.chart x) (range C.inclusion)
  stokes : ∃ M, HasMixedStokes P m n M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : RegularMassChart X Y n}
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ : Measure X} {D : I → LeviMean Y}

/-- The diagonal top power inherits the four measure laws
and the unmixed lower bound. -/
theorem HasStokesModel.disks [BorelSpace X] [T2Space Y] [BorelSpace Y]
    (model : C.HasStokesModel E D τ P m) : C.HasDiskModel E D τ P m := by
  obtain ⟨M, st⟩ := model.stokes
  refine ⟨model.inducing, model.dense, model.admissible, model.centers, model.reference,
    model.volume, model.patches, ?_, ?_, ?_, ?_, st.mixing model.admissible⟩
  · intro u hu
    rw [st.diagonal u hu]
    let _ := st.finite _ (fun _ => hu)
    exact measure_ne_top _ _
  · intro u hu v hv
    exact st.diagonal_equal hv hu isOpen_univ (.inl rfl)
  · intro u hu v hv U ho eq
    exact st.diagonal_equal hv hu ho (.inr ⟨0, fun x hx => sub_eq_zero.mpr (eq hx)⟩)
  intro u hu r
  exact st.shift hu r (model.admissible.translate hu r)

end MeasureTheory.RegularMassChart

/-! # The joint step from tested mixed products -/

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

/-- Both spatial and product mass laws follow from mixed measures
with a tested Stokes identity. The remaining geometric and analytic
hypotheses are retained. -/
theorem HasPositiveJointCurrent.of_mixed_stokes
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} {frame : RegularMassChart X Y d}
    (model : frame.HasStokesModel F D τ P m)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hr : 0 < R) (hh : 0 < h) (ho : ∀ i, IsOpen (U i)) (charts : ∀ i, Continuous (ι i))
    (pos : ∀ i x, x ∈ U i → ∀ e, 0 ≤ b₀ i x e) (bg : ∀ i e, Continuous (fun x => b i x e))
    (old : ∀ i, HasPositiveJointCurrent μ (U i) R J (b₀ i) (fun x => v (ι i x)))
    (hl : 0 ≤ L) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    {A₀ : Type*} {D₀ : A₀ → Real.LeviMean Y} (semi : ∀ i, 0 ≤ (D₀ i).background)
    (spatial : Real.HasDiskCover F D₀ frame.inclusion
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
          pc.HasStokesModel (F × ℂ) T τ' Q n ∧
          Real.HasDiskCover (F × ℂ) S pc.inclusion
            (fun x => pc.inclusion ∘ pc.chart x) (range pc.inclusion) ∧
          (∀ p, pc.inclusion p = (frame.inclusion p.1, p.2)) ∧
          (∀ t : ℝ, 0 < t → t < R → Real.HasCapCurves S J b₀ U
            (fun i => frame.inclusion ∘ ι i) (range pc.inclusion) C t) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ f, Continuous f →
            (∀ y ∈ range pc.inclusion, Real.HasStrictMeans (fun i => (S i).interpolate t) y f) →
            (∀ x, ContDiffAt ℝ ∞ ((f ∘ pc.inclusion) ∘ pc.chart x) 0) →
            ∃ u, SolvesExponentialStep Q n (σ.prod ν) ((1 - t) * h) (f ∘ pc.inclusion) u ∧
              ∀ i, HasAxisProductChart (F × ℂ) H (fun j => (S j).interpolate t) pc.inclusion f
                (U i) R J (b i) (ι i) (squareQuotient (2 * R))
                n (σ.prod ν) M C ((1 - t) * h) u) :
    ∃ u : X → ℝ → ℝ,
      (∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r)) ∧
      (∀ i, HasPositiveJointCurrent μ (U i) R J (b i) (fun x => u (ι i x))) ∧
      ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  refine HasPositiveJointCurrent.of_normal_axes model.disks H hr hh ho charts pos bg old hl
    lip semi spatial sq spatialDisks extensions outside solver ν ?_
  intro _ C hc
  filter_upwards [product C hc] with M hM
  obtain ⟨Q, n, volume, A', A'', T, S, τ', pc, pm, cover, inc, disks, solve⟩ := hM
  exact ⟨Q, n, volume, A', A'', T, S, τ', pc, pm.disks, cover, inc, disks, solve⟩

end MeasureTheory
