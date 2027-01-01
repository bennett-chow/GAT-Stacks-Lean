/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellRadialSplitting
import RicciFlow.Bamler.Structure.ConeLimitRowShellRadialMass

/-! # Radial mass at a row shell point, dimension `n`, closed over two local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`, the Claim (source lines 5776–5826). The mirror of
`ConeLimitRowShellRadialMass` over `SplitStaticLimitGen`, with `ℓ₀ = √a / 2` and backward
scale `τ ≤ ℓ² / (8n)`. The one-row averaging bound `SplitStaticRows.averagedRadialMass_lower`
is dimension generic and reused.
-/


set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

/-- **Local parabolic lower bound for the row almost radial function.** At a shell
point `z`, for every `ε > 0` there are a neighbourhood `U` of `z` and a backward window
`θ > 0` such that on late rows the row almost radial function is at least
`q∞(z) - ε` on `chart i '' U` at all times of `[t i - θ, t i]`. -/
def RowShellParabolicRadialLowerStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (_hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (_hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∀ z ∈ L.shell a b R, ∀ ε > 0, ∃ U ∈ 𝓝 z, ∃ θ > 0, ∀ᶠ i in atTop,
    ∀ s ∈ Icc (t (L.subsequence i) - θ) (t (L.subsequence i)), ∀ x ∈ U,
      L.radialPotential z - ε ≤ almostRadialPotential
        (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (X (L.subsequence i)).time 1 (X (L.subsequence i)).data.basepoint
        (y (L.subsequence i)) s (L.chart i x)

/-- **Local concentration of the row kernels at a shell point.** For a shell point `z`,
every neighbourhood `U` of `z` and every `ε > 0` there is a backward window `θ > 0`
such that on late rows the conjugate kernel based at `(chart i z, t i)` gives mass at
least `1 - ε` to `chart i '' U` at every time of `[t i - θ, t i)`. -/
def RowShellKernelConcentrationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (_hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (_hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∀ z ∈ L.shell a b R, ∀ U ∈ 𝓝 z, ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in atTop,
    ∀ s ∈ Ico (t (L.subsequence i) - θ) (t (L.subsequence i)),
      ENNReal.ofReal (1 - ε) ≤ conjugateKernelMeasure
        (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (L.chart i z) s (L.chart i '' U)

/-! ## The closure -/

/-- **`RowShellRadialMassStatementGen` closed over its two local children**, with
`ℓ₀ = √a / 2`. -/
theorem rowShellRadialMass_of_childrenGen {n k : ℕ}
    (hlow : RowShellParabolicRadialLowerStatementGen.{u} E n k)
    (hconc : RowShellKernelConcentrationStatementGen.{u} E n k) :
    RowShellRadialMassStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows htime hself t hage L a b R ha
  refine ⟨Real.sqrt a / 2, by positivity, fun ℓ hℓ z hz => ?_⟩
  obtain ⟨U, hU, θ₁, hθ₁, hev₁⟩ :=
    hlow hdim hk A X δ y hrows htime hself t hage L a b R ha z hz (a / 4) (by positivity)
  obtain ⟨θ₂, hθ₂, hev₂⟩ :=
    hconc hdim hk A X δ y hrows htime hself t hage L a b R ha z hz U hU (1 / 2) (by norm_num)
  have hℓsq : 0 < ℓ ^ 2 := pow_pos hℓ.1 2
  have hnR : (0 : ℝ) < 8 * n := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  set τ := min (ℓ ^ 2 / (8 * n)) (min (θ₁ / 2) (min (θ₂ / 2) (1 / 2))) with hτdef
  have hτ : 0 < τ := lt_min (div_pos hℓsq hnR) (lt_min (half_pos hθ₁)
    (lt_min (half_pos hθ₂) (by norm_num)))
  have hτ1 : τ ≤ θ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ θ₂ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ, ⟨hτ, min_le_left _ _⟩, ?_⟩
  filter_upwards [hev₁, hev₂] with i h1 h2
  have hqz : a ≤ L.radialPotential z := hz.1.1
  have key := hrows.averagedRadialMass_lower hage (L.subsequence i) (L.chart i z)
    (L.chart i '' U) (c := 3 * a / 4) (m := 1 / 2) hτ hτ3 (by positivity)
    (by
      rintro s hs _ ⟨x, hx, rfl⟩
      have h := h1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
      linarith)
    (by
      intro s hs
      have h := h2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      norm_num at h ⊢
      exact h)
  have hℓa : ℓ ^ 2 ≤ a / 4 := by
    have h := pow_le_pow_left₀ hℓ.1.le hℓ.2 2
    rw [div_pow, Real.sq_sqrt ha.le] at h
    norm_num at h
    linarith
  linarith

end RicciFlow.Bamler.Structure
