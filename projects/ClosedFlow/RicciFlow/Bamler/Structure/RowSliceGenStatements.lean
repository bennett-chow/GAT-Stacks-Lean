/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngine
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Bamler.Structure.WorkingAssumption
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Dimension-`n` row-slice statements (import-clean)

The frozen `…Gen'` statements of `RowSliceGenRadial`, `RowSliceGenDefects` and
`RowSliceGenRadiusTail` (Bamler III, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`,
lines 4010–4130, and `Thm_limit_from_almost_cone`, lines 5742–5856), moved here with their
bodies unchanged, together with the dimension-`n` slice quantities they mention. This file
imports definitions only, so consumers bound by the Thm 15.80 cycle rule can import it. The
`n = 4` bridges and the glue stay in the three original files, which import this one.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The shift `σ_a(x) = (x + √(x² + a²)) / 2` of the radial test profile; the same body as
`radialTestShift`, restated here so this file imports no proof module. -/
def radialTestShiftGen (a x : ℝ) : ℝ := (x + Real.sqrt (x ^ 2 + a ^ 2)) / 2

/-! ## Dimension-`n` slice quantities -/

/-- The dimension `2(n - k)` of the radial factor: on `ℝ^k × C(N)` with `q = r²`,
`Δ_f q = 2(n - k) - q/τ` (Bamler III, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`). -/
def radialDimGen (n k : ℕ) : ℝ := 2 * ((n : ℝ) - k)

theorem radialDimGen_four : radialDimGen 4 2 = 4 := by norm_num [radialDimGen]

/-- In codimension two the radial factor has dimension four. -/
theorem radialDimGen_of_add {n k : ℕ} (h : k + 2 = n) : radialDimGen n k = 4 := by
  subst h; unfold radialDimGen; simp only [Nat.cast_add, Nat.cast_ofNat]; ring

/-- The radial generator `L_τ ψ_a (x) = 4 x ψ_a''(x) + (m - x / τ) ψ_a'(x)` with radial
dimension `m`; `radialTestGenerator` is the case `m = 4`. -/
def radialTestGeneratorGen (m a τ x : ℝ) : ℝ :=
  4 * x * (-(radialTestShiftGen a x / Real.sqrt (x ^ 2 + a ^ 2)) /
      (a + radialTestShiftGen a x) ^ 2) +
    (m - x / τ) / (a + radialTestShiftGen a x)

/-- The slice drift defect `∫ |Δ_f q - m + q/τ| dν` with radial dimension `m` and `k`
coordinates; `rowSliceDriftDefect` is the case `m = 4`, `k = 2`. -/
def rowSliceDriftDefectGen (m : ℝ) (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, |laplacian (LeviCivita (X.data.S.base.metric t)) (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
      (X.data.S.base.metric t).inner x
        (gradientFun (X.data.S.base.metric t)
          (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x)
        (gradientFun (X.data.S.base.metric t)
          (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x) -
      m + almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x /
        (X.time - t)|
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-- The slice gradient defect `∫ ||∇q|² - 4q| dν` with `k` coordinates. -/
def rowSliceGradientDefectGen (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, |normGradSqFun (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
      4 * almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x|
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-- The tested radial slice integral `∫ L_τ ψ_a(q_t) dν_t` with radial dimension `m`. -/
def rowSliceRadialTestGen (m : ℝ) (X : ClosedUnitRicciSource.{u} E) {k : ℕ}
    (y : Fin k → ℝ → X.data.M → ℝ) (a t : ℝ) : ℝ :=
  ∫ x, radialTestGeneratorGen m a (X.time - t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x)
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t

/-! ## Pointwise bounds of the generator in radial dimension `m` -/

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceRadialTestSliceBoundStatement`: on every slice of age in `[1, 2]` of `k`-split static
rows, for `a > 0`, the tested integrand of radial dimension `2(n - k)` is integrable and
`∫ L_τ ψ_a(q) dν ≤ a⁻¹ D + a⁻² G`, with `D = ‖Δ_f q - 2(n - k) + q/τ‖_{L¹(ν)}` and
`G = ‖|∇q|² - 4q‖_{L¹(ν)}`. The exact Green identity `∫ Δ_f (ψ_a ∘ q) dν = 0` and the chain
rule give `L_τ ψ_a(q) = Δ_f(ψ_a ∘ q) + ψ_a'(q)(2(n-k) - q/τ - Δ_f q) + ψ_a''(q)(4q - |∇q|²)`
for every `k`. -/
def RowSliceRadialTestSliceBoundStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, 0 < a → ∀ i,
    Integrable (fun x => radialTestGeneratorGen (radialDimGen n k) a ((X i).time - t i)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x))
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) ∧
    ∫ x, radialTestGeneratorGen (radialDimGen n k) a ((X i).time - t i)
        (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x)
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) ≤
      a⁻¹ * rowSliceDriftDefectGen (radialDimGen n k) (X i) (y i) (t i) +
        a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) (t i)

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of the averaged
`RowSliceRadialTestLevelTwoStatement'`: along `(k, δᵢ, 1)`-split, static and selfsimilar rows,
the tested identity of radial dimension `2(n - k)`, averaged over windows `[uᵢ, uᵢ + h]` of
ages in `[1, 2]`, is eventually `≤ ε h`. -/
def RowSliceRadialTestAveragedLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ h : ℝ, 0 < h → h ≤ 1 →
  ∀ u : ℕ → ℝ, (∀ i, (X i).time - u i ∈ Icc (1 + h) 2) → ∀ᶠ i in atTop,
    (∀ t ∈ Icc (u i) (u i + h),
      Integrable (fun x => radialTestGeneratorGen (radialDimGen n k) a ((X i).time - t)
          (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) t x))
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t)) ∧
    IntegrableOn (fun t => rowSliceRadialTestGen (radialDimGen n k) (X i) (y i) a t)
      (Icc (u i) (u i + h)) ∧
    ∫ t in Icc (u i) (u i + h), rowSliceRadialTestGen (radialDimGen n k) (X i) (y i) a t ≤
      ε * h

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceRadialTestMeasurableLevelTwoStatement`: the tested integral is a.e. strongly
measurable on the age band. -/
def RowSliceRadialTestMeasurableLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ a : ℝ, 0 < a → ∀ i,
    AEStronglyMeasurable (fun t => rowSliceRadialTestGen (radialDimGen n k) (X i) (y i) a t)
      (volume.restrict (Icc ((X i).time - 2) ((X i).time - 1)))

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceDriftDefectAveragedLevelTwoStatement`: along `(k, δᵢ, 1)`-split, static and
selfsimilar rows, the drift defect `‖Δ_f q - 2(n - k) + q/τ‖_{L¹(ν_t)}` is integrable on the age
band and its time integral tends to zero (`Prop_construction_almost_radial`, clauses `Hq`,
`Pq`, `Eq`, with `Δq - 2(n-k) = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`). The
hypothesis `0 < n` is the nondegeneracy used by the almost-radial threshold. -/
def RowSliceDriftDefectAveragedLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → 0 < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  (∀ i, IntegrableOn (rowSliceDriftDefectGen (radialDimGen n k) (X i) (y i))
      (Icc ((X i).time - 2) ((X i).time - 1))) ∧
    Tendsto (fun i => ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      rowSliceDriftDefectGen (radialDimGen n k) (X i) (y i) t) atTop (𝓝 0)

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceGradientDefectAveragedLevelTwoStatement`: the gradient defect `‖|∇q|² - 4q‖_{L¹(ν_t)}`
is integrable on the age band and its time integral tends to zero (clause `Eq`, `α = 0`). -/
def RowSliceGradientDefectAveragedLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → 0 < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  (∀ i, IntegrableOn (rowSliceGradientDefectGen (X i) (y i))
      (Icc ((X i).time - 2) ((X i).time - 1))) ∧
    Tendsto (fun i => ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      rowSliceGradientDefectGen (X i) (y i) t) atTop (𝓝 0)

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceSmallMassTimeRegularityLevelTwoStatement`: `ν_{tᵢ}{q ≤ s} ≤ ν_{t'}{q ≤ 2s} + η` for
slices `t'` of age in `[1, 2]` within `h` of `tᵢ`, eventually. -/
def RowSliceSmallMassTimeRegularityLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ s : ℝ, 0 < s → ∀ η : ℝ, 0 < η → ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ᶠ i in atTop,
    ∀ t' : ℝ, (X i).time - t' ∈ Icc (1 : ℝ) 2 → |t' - t i| ≤ h →
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) (t i) x ≤ s} ≤
        conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
            (X i).data.basepoint t'
          {x | almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
              (X i).data.basepoint (y i) t' x ≤ 2 * s} + ENNReal.ofReal η

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceSmallRadialTailLevelTwoStatement`, at `k = n - 2` (the hypothesis `k + 2 = n`; the
working assumption is at `Δ = 2`): the slices of age in `[1, 2]` eventually give conjugate
mass at most `η` to `{q ≤ s}` for some `s > 0`. -/
def RowSliceSmallRadialTailLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k + 2 = n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x ≤ s} ≤ ENNReal.ofReal η

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceClaimGoodSetLevelTwoStatement` (`Lem_nu_Pstar_bound`, the Nash entropy floor and the
propagation of staticity; no dimension constant enters). -/
def RowSliceClaimGoodSetLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2),
  ∀ η : ℝ, 0 < η → ∃ A' Y : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ¬ (hrows.slabSlicePoint hage i x ∈ transportBall (X i).data.S.base.metric
            (X i).kernel (X i).isKernel (hrows.slabPole i) A' ∧
          -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i - r ^ 2) (t i) x ∧
          IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (t i) ε r x)} ≤
      ENNReal.ofReal η

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceClaimRadialMassLevelTwoStatement`, with the window `τ' = ℓ² / (8n)` of
`eq_intint_bigger_la2` (Bamler III, `RF-30-arxiv-2.tex`, line 5814:
`τ' ∈ (0, (8n)⁻¹ (λ r)²)`, via `Prop_extending_splitting_maps_almost_radial`, line 4210, closed
window), which is `ℓ² / 32` at `n = 4`. -/
def RowSliceClaimRadialMassLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → ∃ ℓ ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | s < almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x ∧
        (ℓ ^ 2 / (8 * (n : ℝ)))⁻¹ *
          ∫ σ in (t i - 2 * (ℓ ^ 2 / (8 * (n : ℝ))))..(t i - ℓ ^ 2 / (8 * (n : ℝ))),
          ∫ z, max (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) σ z) 0
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ < ℓ ^ 2} ≤
      ENNReal.ofReal η



/-! ## Pointwise row integrands with `k` coordinates -/

section Integrands
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)

/-- The Hessian defect `|∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|²` with `k` coordinates. -/
def rowBandHessDefectGen (t : ℝ) (x : X.data.M) : ℝ :=
  normSq0S (X.data.S.base.metric t) x 2
    (hessTensorAt (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
      (2 : ℝ) • (metricTensor0S (X.data.S.base.metric t) x - ∑ j : Fin k,
        (differential1FormFun (I := 𝓘(ℝ, E)) (y j t) x).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (y j t) x)))

/-- One diagonal Gram entry defect `||∇yⱼ|² - 1|`. -/
def rowBandGramEntryGen (j : Fin k) (t : ℝ) (x : X.data.M) : ℝ :=
  |(X.data.S.base.metric t).inner x (gradientFun (X.data.S.base.metric t) (y j t) x)
    (gradientFun (X.data.S.base.metric t) (y j t) x) - 1|

/-- The diagonal Gram defect `Σⱼ ||∇yⱼ|² - 1|` with `k` coordinates. -/
def rowBandGramDefectGen (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin k, rowBandGramEntryGen X y j t x

/-- The gradient defect `||∇q|² - 4q|` with `k` coordinates. -/
def rowBandEnergyDefectGen (t : ℝ) (x : X.data.M) : ℝ :=
  |normGradSqFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
    4 * almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x|

/-- The weighted pairing defect `Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩|` with `k` coordinates. -/
def rowBandPairingDefectGen (t : ℝ) (x : X.data.M) : ℝ :=
  ∑ j : Fin k, |y j t x| * |(X.data.S.base.metric t).inner x
    (gradientFun (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x)
    (gradientFun (X.data.S.base.metric t) (y j t) x)|

/-- The drift integrand `Δ_f q - m + q/τ` with radial dimension `m`. -/
def rowBandDriftIntegrandGen (m : ℝ) (t : ℝ) (x : X.data.M) : ℝ :=
  laplacian (LeviCivita (X.data.S.base.metric t)) (X.data.S.base.metric t)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x -
    (X.data.S.base.metric t).inner x
      (gradientFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x)
      (gradientFun (X.data.S.base.metric t)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t) x) -
    m + almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y t x /
      (X.time - t)

end Integrands

/-! ## The two children of the drift defect in dimension `n` -/

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceDriftPointwiseLevelTwoStatement`: on `k`-split static rows, at every time of age in
`[1, 2]` and every point,
`|Δ_f q - 2(n - k) + q/τ| ≤ √n √H + 2 Σⱼ ||∇yⱼ|² - 1| + ||∇q|² - 4q| + Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩|`.
With `4τ∇f = ∇q + 2Σ yⱼ∇yⱼ`,
`Δ_f q - 2(n-k) + q/τ = (Δq - 2(n-k)) - (|∇q|² - 4q)/(4τ) - Σ yⱼ⟨∇yⱼ, ∇q⟩/(2τ)`;
with `tr g = n`, `Δq - 2(n-k) = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`, and
`|tr B| ≤ √n |B|`, `τ ≥ 1`. -/
def RowSliceDriftPointwiseLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ i, ∀ t ∈ Icc ((X i).time - 2) ((X i).time - 1), ∀ x : (X i).data.M,
    |rowBandDriftIntegrandGen (X i) (y i) (radialDimGen n k) t x| ≤
      Real.sqrt n * Real.sqrt (rowBandHessDefectGen (X i) (y i) t x) +
        2 * rowBandGramDefectGen (X i) (y i) t x +
        rowBandEnergyDefectGen (X i) (y i) t x + rowBandPairingDefectGen (X i) (y i) t x

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSlicePairingMomentAveragedLevelTwoStatement`: along `(k, δᵢ, 1)`-split, static and
selfsimilar rows, `∫_{T-2}^{T-1} ∫ Σⱼ |yⱼ| |⟨∇q, ∇yⱼ⟩| dν_t dt → 0` (`eq_yi_nabq_naby`). -/
def RowSlicePairingMomentAveragedLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  Tendsto (fun i => ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
      ∫ x, rowBandPairingDefectGen (X i) (y i) t x
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) atTop (𝓝 0)


/-! ## The statements -/

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceRadiusClaimTailLevelTwoStatement`, at `k = n - 2`: under the working assumption at
`Δ = 2`, for every `η > 0` and `s > 0` there is `ρ > 0` such that the slices of age in `[1, 2]`
eventually give conjugate mass at most `η` to `{r_Rm < ρ, q > s}`. -/
def RowSliceRadiusClaimTailLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k + 2 = n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ η : ℝ, 0 < η → ∀ s : ℝ, 0 < s → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∧
        s < almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x} ≤ ENNReal.ofReal η

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceRadiusTailLevelTwoStatement`, at `k = n - 2`: the slices of age in `[1, 2]`
eventually give conjugate mass at most `ε` to `{r_Rm < ρ}` for some `ρ > 0`. -/
def RowSliceRadiusTailLevelTwoStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k + 2 = n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε


end RicciFlow.Bamler.Structure
