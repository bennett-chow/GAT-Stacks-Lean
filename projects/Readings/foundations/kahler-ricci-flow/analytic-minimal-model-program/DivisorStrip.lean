/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.GeometricStrip
import RicciFlow.Analysis.Elliptic.FlatSectionReference

/-! # A sharp strip step with a common divisor resolution

Both equations use the same spatial smoothing. The normalized spatial
prescribed-volume equation, the genuine smooth implicit equations, the
external analytic implications and geometric charts are hypotheses.
The comparison bounds, interior trace inputs, product density tests
and unit Ricci inequalities are supplied by the proof.
-/

open scoped ContDiff Topology
open Set Filter Function AddCircle

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [TopologicalSpace.PseudoMetrizableSpace X] [T2Space X] [SigmaCompactSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {σ : Measure X} [σ.IsOpenPosMeasure]
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R h L : ℝ} {J : E →L[ℝ] E}
  {b₀ b : I → E → E → ℝ} {ι : I → E → X} {v : X → ℝ → ℝ}

/-- Retain the original Lipschitz constant and solve every slice.
The common resolution supplies both projections and the estimates
for every positive shortening of the step. -/
theorem IsStripFamily.advance_of_divisor_resolution
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Type*} {D : A → Real.LeviMean Y} {d : ℕ}
    {τ : Measure X} [SigmaFinite τ] {frame : RegularMassChart X Y d}
    {θ : Measure Y} {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {V : Measure Z} [IsFiniteMeasure V]
    [V.IsOpenPosMeasure] {q : Z → Y} {κ : X → Z}
    {N r : ℕ} {φ : Fin N → (Fin d → ℂ) → Z} {α : Fin N → Fin d → ℝ}
    {β : Fin N → Fin d → ℕ} {b' j : Z → ℝ} {ρ : Fin r → Z → ℝ} {a : Fin r → ℝ}
    {δ : ℕ → ℝ} {P' : ℕ → Set (Z → ℝ)} {m' : ℕ → (Z → ℝ) → Measure Z}
    (res : HasDivisorResolution V b' ρ a j φ α β) (nz : V ≠ 0)
    (lift : IsRegularLift κ ρ) (mq : Measurable q) (over : ∀ x, q (κ x) = frame.inclusion x)
    (small : ∀ i, δ i ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0))
    (prescribed : HasPrescribedMetrics V (fun i => sectionVolume b' ρ a (δ i)) j δ d P' m')
    (adapted : σ.map frame.inclusion =
      (V.withDensity (fun x => ENNReal.ofReal (sectionVolume b' ρ a 0 x))).map q)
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
      frame.HasSpatialEquations D τ θ κ q b' ρ a δ P' m' V ((1 - t) * h) f)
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
            pc.HasFlatEquations T τ' θ ν κ q b' ρ a δ P' m' V ((1 - t) * h) f ∧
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
  have ref := res.reference nz small lim prescribed
  refine IsStripFamily.advance_of_jacobian_charts res.charts mq
    (fun _ _ => lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg _))
    adapted ambient model hr hh ho charts pos bg family hl semi spatial sq spatialDisks ?_ ν ?_
  · intro t ht up g cg strict smooth
    exact (spatialData t ht up g cg strict smooth).spatial mq adapted lift over res.weights ref
      small lim cg (mul_pos (by linarith) hh)
  intro fact C hC
  filter_upwards [product C hC] with M hM
  obtain ⟨Q, n, vol, A', A'', T, S, τ', pc, stokes, cover, incl, caps, steps⟩ := hM
  refine ⟨Q, n, vol, A', A'', T, S, τ', pc, stokes, cover, incl, caps, ?_⟩
  intro t ht up g cg strict smooth
  obtain ⟨eq, geom⟩ := steps t ht up g cg strict smooth
  have lifting (x) : pc.inclusion x = (q (κ x.1), x.2) := by rw [incl, over]
  have pm := projection_product adapted mq model.inducing.continuous.measurable
    res.charts.adapted res.charts.integrable incl ν
  exact ⟨eq.product mq pm lift lifting res.weights ref small lim cg
    (mul_pos (by linarith) hh), geom⟩

end MeasureTheory
