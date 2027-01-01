/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionProjection
import RicciFlow.Analysis.Elliptic.StripAdvance
import RicciFlow.Analysis.Elliptic.KltFlatStep

/-! # The strip step using projected section volumes

The densities live on a separate resolution. Its map can identify points.
The inclusion of the regular locus and the two pushforward identities
relate the given strip problem to that resolution.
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

/-- Pass the mixed section estimate through both local approximation
arguments. Peng Lu's resolved density proof supplies the monomial
integrals for squared norms on a compact normal crossing model. -/
theorem IsStripFamily.advance_of_section_volumes
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} [SigmaFinite τ] {frame : RegularMassChart X Y d}
    {θ : Measure Y} [SFinite σ] (meas : Measurable frame.inclusion)
    {W Λ : Type*} [MeasurableSpace W] [Fintype Λ] {V : Measure W} {q : W → Y}
    {ρ : Λ → W → ℝ} {a β : Λ → ℝ} {f j : W → ℝ} {c C : ℝ}
    (mq : Measurable q) (mf : Measurable f) (mj : Measurable j) (mass : Integrable j V)
    (hC : 0 ≤ C) (hc : 0 < c) (ha : ∀ i, -1 < a i)
    (hrho : ∀ᵐ x ∂V, ∀ i, 0 < ρ i x)
    (int : ∀ e : Λ → ℝ, (∀ i, -1 < e i) → Integrable (fun x => ∏ i, ρ i x ^ e i) V)
    (hf : ∀ᵐ x ∂V, 0 ≤ f x ∧ f x ≤ C * ∏ i, ρ i x ^ a i)
    (hj : ∀ᵐ x ∂V, c * ∏ i, ρ i x ^ β i ≤ j x)
    (adapted : σ.map frame.inclusion = (V.withDensity (fun x => ENNReal.ofReal (f x))).map q)
    (ambient : θ = (V.withDensity (fun x => ENNReal.ofReal (j x))).map q)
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
      frame.HasSpatialData D τ σ θ ((1 - t) * h) f)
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
            pc.HasFlatData T τ' σ θ ν ((1 - t) * h) f ∧
              (∀ u, SolvesExponentialStep Q n (σ.prod ν) ((1 - t) * h) (f ∘ pc.inclusion) u →
              ∀ i, HasAxisProductChart (F × ℂ) H (fun j => (S j).interpolate t) pc.inclusion f
                (U i) R J (b i) (ι i) (squareQuotient (2 * R))
                n (σ.prod ν) M C ((1 - t) * h) u)) :
    ∃ u : X → ℝ → ℝ, HasProfileStep Y d R v u ∧
      IsStripFamily μ U R L J b ι frame.inclusion u ∧
      ∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r) := by
  have densities : HasHigherDensity (σ.map frame.inclusion) θ ∧
      HasHigherDensity ((σ.map frame.inclusion).prod ν) (θ.prod ν) := by
    rw [adapted, ambient]
    exact project_section_volumes ν mq mf mj mass hC hc ha hrho int hf hj
  refine IsStripFamily.advance model H hr hh ho charts pos bg family hl semi spatial sq
    spatialDisks ?_ ν ?_
  · intro t ht up f cf strict smooth
    obtain ⟨_, data, smoothV⟩ := spatialData t ht up f cf strict smooth
    have step := mul_pos (show 0 < 1 - t by linarith) hh
    exact data.approximation step densities.1 (smoothV.bound step)
  · intro fact C hC
    filter_upwards [product C hC] with M hM
    obtain ⟨Q, n, vol, A', A'', T, S, τ', pc, stokes, cover, incl, caps, steps⟩ := hM
    refine ⟨Q, n, vol, A', A'', T, S, τ', pc, stokes, cover, incl, caps, ?_⟩
    intro t ht up f cf strict smooth
    obtain ⟨data, axis⟩ := steps t ht up f cf strict smooth
    obtain ⟨_, localData, flat⟩ := data
    have step := mul_pos (show 0 < 1 - t by linarith) hh
    have pm : HasHigherDensity ((σ.prod ν).map pc.inclusion) (θ.prod ν) := by
      rw [show pc.inclusion = Prod.map frame.inclusion id from funext incl,
        ← Measure.map_prod_map σ ν meas measurable_id, Measure.map_id]
      exact densities.2
    exact ⟨localData.approximation step pm (flat.bound step), axis⟩

end MeasureTheory
