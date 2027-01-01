/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AtlasProjection
import RicciFlow.Analysis.Elliptic.KltStrip
import RicciFlow.Analysis.Elliptic.RegularProductMetric
import RicciFlow.Analysis.Elliptic.StripMetric

/-! # A strip step from a common resolution and product geometry

The ambient exponent is fixed before any shortening of the step. The
lower metric theorem is used at the individual product solution. Its
constant need not survive the limit in the shortening parameter.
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

/-- Project both volumes and use the implicit equation to verify the
two ambient integrals and the unit Ricci bound. The lower metric
implication is external. The normal axis, the pole inequalities and
the comparison in every strip direction are conclusions of the proof. -/
theorem IsStripFamily.advance_of_jacobian_charts
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} [SigmaFinite τ] {frame : RegularMassChart X Y d}
    {θ : Measure Y} {W : Type*} [MeasurableSpace W] {V : Measure W} {q : W → Y}
    {N : ℕ} {φ : Fin N → (Fin d → ℂ) → W} {α β : Fin N → Fin d → ℝ} {f j : W → ℝ}
    (atlas : HasKltCharts V f j φ α β) (mq : Measurable q) (hb : ∀ k i, -1 < β k i)
    (adapted : σ.map frame.inclusion = (V.withDensity (fun x => ENNReal.ofReal (f x))).map q)
    (ambient : θ = (V.withDensity (fun x => ENNReal.ofReal (j x))).map q)
    (model : frame.HasStokesModel F D τ P m)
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
              ∃ (E₁ : X × AddCircle (2 * R) × AddCircle (2 * R) →
                  EuclideanSpace ℂ (Fin (d + 1)) ≃L[ℂ] (Fin d → ℂ) × ℂ), ∃ Ric T₀,
                IsRegularProductMetric (F × ℂ) (fun j => (S j).interpolate t) pc.inclusion f u
                  (σ.prod ν) (n u) ((1 - t) * h) M C (d + 1) E₁ Ric T₀ ∧
                (∀ i, HasStripPrimitive E₁ (U i) R J (b i) (ι i) (squareQuotient (2 * R)) M u) ∧
                ∀ G p, HasLogVolumePower ((n u).map pc.inclusion) (θ.prod ν) G p →
                  (∀ y e, ‖e‖ = 1 → -1 / (2 * ((1 - t) * h)) ≤ Ric y e) →
                  ∃ l : ℝ, 0 < l ∧ ∀ y e, l * productReference E₁ T₀ M y e ≤ ‖e‖ ^ 2)) :
    ∃ u : X → ℝ → ℝ, HasProfileStep Y d R v u ∧
      IsStripFamily μ U R L J b ι frame.inclusion u ∧
      ∀ r, SolvesExponentialStep P m σ h (fun x => v x r) (fun x => u x r) := by
  have pair := atlas.project_both mq hb
  dsimp only at pair
  rw [← adapted, ← ambient] at pair
  obtain ⟨fs, ft, forward, reverse⟩ := pair
  have meas := model.inducing.continuous.measurable
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_of_map meas.aemeasurable
  obtain ⟨logVol, p, volume⟩ := forward.exists_log_volume reverse
  refine IsStripFamily.advance model (EuclideanSpace ℂ (Fin (d + 1))) hr hh ho charts pos bg
    family hl semi spatial sq spatialDisks ?_ ν ?_
  · intro t ht up g cg strict smooth
    obtain ⟨_, data, smoothV⟩ := spatialData t ht up g cg strict smooth
    have step := mul_pos (show 0 < 1 - t by linarith) hh
    exact data.approximation step volume.higher (smoothV.bound step)
  intro fact C hC
  filter_upwards [product C hC, eventually_ge_atTop C] with M hM cm
  obtain ⟨Q, n, vol, A', A'', T, S, τ', pc, stokes, cover, incl, caps, steps⟩ := hM
  refine ⟨Q, n, vol, A', A'', T, S, τ', pc, stokes, cover, incl, caps, ?_⟩
  intro t ht up g cg strict smooth
  obtain ⟨⟨_, localData, flat⟩, geom⟩ := steps t ht up g cg strict smooth
  have step := mul_pos (show 0 < 1 - t by linarith) hh
  have pm : HasLogVolumePower ((σ.prod ν).map pc.inclusion) (θ.prod ν)
      (fun y => logVol y.1) p := by
    rw [show pc.inclusion = Prod.map frame.inclusion id from funext incl,
      ← Measure.map_prod_map σ ν meas measurable_id, Measure.map_id]
    exact volume.prod ν
  refine ⟨localData.approximation step pm.higher (flat.bound step), ?_⟩
  intro u sol
  obtain ⟨E₁, Ric, T₀, metric, strips, lower⟩ := geom u sol
  obtain ⟨l, hl', node⟩ := metric.axis_of_lower_estimate sol stokes.disks.moments.fixed
    stokes.admissible stokes.inducing cg strict step cm (hC.trans_le cm) pm lower
  exact fun i => (strips i).axis_product hl' node

end MeasureTheory
