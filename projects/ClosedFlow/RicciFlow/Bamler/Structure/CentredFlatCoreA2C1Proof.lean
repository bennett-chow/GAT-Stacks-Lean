/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreKidsProof
import RicciFlow.Analysis.Heat.EuclideanJetLimits

/-! # The past linear coordinates (A2) and the forward coordinate limit (C1)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7147; `Lem_splitting_map_HE_control_beyond`, line 6454). The two open children
`CentredPastLinearCoordinatesStatement` (A2) and `CentredForwardCoordinateLimitStatement` (C1)
of `CentredFlatCoreKidsProof.lean` are closed here over analytic children about the coordinates
read in the given charts.

A2 over four children (`centredPastLinearCoordinates_of_children`):

* `CentredPastSliceJetBoundsStatement`: eventual smoothness and bounds on every derivative at
  the slice `zᵢ - 1/16` (interior parabolic estimates);
* `CentredPastSliceHessianDecayStatement`: the chart Hessians at that slice tend to `0`;
* `CentredPastSliceGramStatement`: the gradient Gram matrix at the centre tends to `δ`;
* `CentredPastPoleValueStatement`: `B (y(pᵢ, zᵢ - 1/16) - y(pᵢ, zᵢ)) → 0` (no charts).

The extraction is the proved generic theorem `exists_subseq_linear_limit` (Arzelà–Ascoli on an
exhaustion by balls, vanishing second derivative forces an affine limit, the value at `0` and
the Gram limit make it `⟪u, ·⟫` with `u` orthonormal).

C1 over three children (`centredForwardCoordinateLimit_of_children`):

* `CentredForwardJointJetBoundsStatement`: joint bounds on every derivative on
  `[-1/10, 1/10] × B̄(0, N + 1)`;
* `CentredForwardLinearGrowthStatement`: `|Y| ≤ C (1 + |x|)` with one `C`
  (`Lem_splitting_map_HE_control_beyond`);
* `CentredForwardHeatDefectStatement`: the Euclidean heat defect `∂_σ Y - ΔY → 0` in the charts.

The extraction is the proved generic theorem `exists_subseq_heat_limit` (Arzelà–Ascoli,
gluing of the limits over balls, passage to the limit in the heat equation and the growth
bound).

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2 or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness
open RicciFlow.Analysis.Heat.EuclideanJetLimits
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The coordinates read in the charts -/

section Coords
variable {X : ℕ → ClosedUnitRicciSource.{u} E}

/-- The centred coordinates `B (y - y(p, T))` along a subsequence `φ`. -/
def centredCoords (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (T : ℕ → ℝ) (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ) :
    ∀ i, Fin 2 → ℝ → (X (φ i)).data.M → ℝ :=
  fun i => splittingLinearAction (B (φ i)) (poleShiftedCoordinates (y (φ i)) (T (φ i)) (p (φ i)))

/-- The centred coordinates at the past slice `T - 1/16`, read in the charts `χ`. -/
def pastChartCoord (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (T : ℕ → ℝ) (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M) (i : ℕ) (j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  centredCoords B y T p φ i j (T (φ i) - 1 / 16) (χ i x)

/-- The centred coordinates at the time `T + σ`, read in the charts `χ`, as a function of
`(σ, x)`. -/
def forwardChartCoord (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M) (i : ℕ) (j : Fin 2)
    (q : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  centredCoords B y T p φ i j (T (φ i) + q.1) (χ i q.2)

end Coords

/-! ## The children -/

/-- **Child A2a: jet bounds at the past slice** (interior parabolic estimates, TeX lines
7128–7129). Same row hypotheses and charts as `CentredPastLinearCoordinatesStatement`. The
coordinates `B (y - y(pᵢ, zᵢ))` at time `zᵢ - 1/16`, read in the charts, are eventually smooth
on `B(0, N + 2)` and have eventually bounded derivatives of every order on `B̄(0, N + 1)`.

*Why true.* `Lem_splitting_map_HE_control_beyond` (TeX line 6454) bounds the coordinates on
`P*`-neighbourhoods of `(pᵢ, zᵢ)`, which contain the chart images on the past window (chart
distance is comparable to the metric distance there, and `HKCorPnbhdinPstar`); the
coordinates solve `∂_t Y = Δ_{g(t)} Y` with coefficients converging smoothly to the Euclidean
ones on `[zᵢ - 1/8, zᵢ - 1/16] × B̄(0, N + 3)`, so interior parabolic (Schauder) estimates
bound every derivative at the top slice `zᵢ - 1/16`. Smoothness: `y` is smooth on the band and
`χ i` is smooth on `U i ⊇ B̄(0, N + 2)` eventually.

*Strictly smaller.* Bounds only; no convergence and no limit. -/
def CentredPastSliceJetBoundsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) →
    ∀ (N : ℕ) (j : Fin 2),
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (pastChartCoord B y (fun i => (z i).time) p φ χ i j)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (N + 2))) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4))
        (N + 1), ‖iteratedFDeriv ℝ k (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x‖ ≤ C

/-- **Child A2b: Hessian decay at the past slice** (TeX lines 7130–7133). Same row hypotheses
and charts as `CentredPastLinearCoordinatesStatement`. The chart second derivatives of the
coordinates at time `zᵢ - 1/16` tend to `0` uniformly on every ball.

*Why true.* For a strong `(2, δᵢ, 1)`-splitting map, `∫∫ |∇² y|² dν dt ≤ C δᵢ → 0` over the
band (`Prop_properties_splitting_map`). The conjugate heat kernel based at `(pᵢ, zᵢ)` has a
positive lower bound on chart images of compact sets on `[zᵢ - 1/8, zᵢ - 1/16]` (entropy bound
`-A`, `r_Rm(pᵢ, zᵢ) ≥ 1`, Gaussian lower bounds), so `∇² y → 0` in `L²` on chart cylinders;
`∇² y` solves a linear parabolic system with converging coefficients and bounded derivatives
(A2a), so `∇² y → 0` uniformly there. The chart Hessian differs from `∇² y` by `Γ * ∂y`, and
`Γ → 0` by the `C¹` convergence of the metrics while `∂y` is bounded.

*Strictly smaller.* Only second derivatives, and no subsequence. -/
def CentredPastSliceHessianDecayStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) →
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) R,
      ∀ j : Fin 2, ‖iteratedFDeriv ℝ 2 (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x‖ ≤ ε

/-- **Child A2c: the gradient Gram matrix at the centre** (TeX lines 7130–7135). Same row
hypotheses and charts as `CentredPastLinearCoordinatesStatement`. The Euclidean gradients at
`0` of the chart coordinates at time `zᵢ - 1/16` have Gram matrix tending to the identity.

*Why true.* The strong splitting Gram error `∫∫ |⟨∇yₐ, ∇y_b⟩ - δₐ_b| dν dt ≤ δᵢ → 0`, the
kernel lower bound on chart images (as in A2b), the Hessian decay (A2b) and the derivative
bounds (A2a) give `⟨∇yₐ, ∇y_b⟩_{g} → δₐ_b` uniformly on chart balls at time `zᵢ - 1/16`; the
chart metric at `0` tends to the Euclidean one, so the Euclidean gradients have the same
limit Gram matrix.

*Strictly smaller.* One point and first derivatives only. -/
def CentredPastSliceGramStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) →
    ∀ j k : Fin 2, Tendsto (fun i => inner ℝ
      (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i j) 0)
      (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i k) 0)) atTop
      (𝓝 (if j = k then 1 else 0))

/-- **Child A2d: the pole value at the past slice** (TeX lines 7128–7135, `y∞(x∞) = 0` and
harmonicity on the two-sided neighbourhood). Same row hypotheses as
`CentredPastLinearCoordinatesStatement`, no charts. The coordinates `B (y - y(pᵢ, zᵢ))` at the
centre `pᵢ` and time `zᵢ - 1/16` tend to `0`.

*Why true.* `Y(pᵢ, zᵢ) = 0`, so `Y(pᵢ, zᵢ - 1/16) = -∫_{zᵢ - 1/16}^{zᵢ} ΔY(pᵢ, s) ds`. On
`P(pᵢ, zᵢ; 1)` the curvature is bounded (`r_Rm(pᵢ, zᵢ) ≥ 1`) and `|∇Y|`, hence all derivatives
of `Y`, are bounded (`Lem_splitting_map_HE_control_beyond` and interior estimates), so
`|ΔY(pᵢ, s)| ≤ C`. For fixed `η > 0` the kernel lower bound on `B(pᵢ, zᵢ, 1/2)` for
`s ≤ zᵢ - η` and the Hessian integral `≤ C δᵢ` give `sup_{s ≤ zᵢ - η} |ΔY(pᵢ, s)| → 0`.
Hence `limsup |Y(pᵢ, zᵢ - 1/16)| ≤ C η` for every `η`.

*Strictly smaller.* One point; no charts. -/
def CentredPastPoleValueStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
    ∀ j : Fin 2, Tendsto (fun i => splittingLinearAction (B i)
      (poleShiftedCoordinates (y i) (z i).time (p i)) j ((z i).time - 1 / 16) (p i)) atTop
      (𝓝 0)

/-- **Child C1a: joint jet bounds on the two-sided window** (interior parabolic estimates,
TeX lines 7128–7129 and 7147). Same row hypotheses and charts as
`CentredForwardCoordinateLimitStatement`. The coordinates `(σ, x) ↦ Y(zᵢ + σ, χᵢ x)` are
eventually smooth on `(-1/9, 1/9) × B(0, N + 2)` and have eventually bounded joint derivatives
of every order on `[-1/10, 1/10] × B̄(0, N + 1)`.

*Why true.* As in A2a: `Lem_splitting_map_HE_control_beyond` bounds `Y` on the chart images
of `[zᵢ - 1/8, zᵢ + 1/8] × B̄(0, N + 3)`, the metrics converge smoothly (jointly in time) to the
Euclidean metric there, and interior parabolic estimates for `∂_t Y = Δ_{g(t)} Y` with a
backward margin `1/40` bound all joint derivatives.

*Strictly smaller.* Bounds only. -/
def CentredForwardJointJetBoundsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (1 / 8) →
    ∀ (N : ℕ) (j : Fin 2),
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (forwardChartCoord B y (fun i => (z i).time) p φ χ i j)
        (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (N + 2))) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) (N + 1),
        ‖iteratedFDeriv ℝ k (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q‖ ≤ C

/-- **Child C1b: uniform linear growth** (`Lem_splitting_map_HE_control_beyond`, TeX line
6454). Same row hypotheses and charts as `CentredForwardCoordinateLimitStatement`. One constant
`C` bounds `|Y(zᵢ + σ, χᵢ x)| ≤ C (1 + |x|)` for `σ ∈ [-1/16, 0]`, eventually on each ball.

*Why true.* The lemma gives `|Y| ≤ C(A) r'` on `P*(pᵢ, zᵢ; r')` for `r' ∈ [ζ, ζ⁻¹]` once
`δᵢ ≤ ε̄(ζ)`, with `C(A)` independent of `ζ`. On the converging window the metric distance at
times `zᵢ + σ` between `pᵢ = χᵢ 0` and `χᵢ x` is at most `2|x|` eventually, so `χᵢ x` lies in
`P*(pᵢ, zᵢ; C'(1 + |x|))` (`HKCorPnbhdinPstar`), with `C'` depending only on `A`.

*Strictly smaller.* A zeroth-order bound only. -/
def CentredForwardLinearGrowthStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (1 / 8) →
    ∃ C : ℝ, ∀ R : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 16 : ℝ) 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) R, ∀ j : Fin 2,
        |forwardChartCoord B y (fun i => (z i).time) p φ χ i j (σ, x)| ≤ C * (1 + ‖x‖)

/-- **Child C1c: the Euclidean heat defect tends to zero** (TeX line 7128, `□ y = 0`). Same
row hypotheses and charts as `CentredForwardCoordinateLimitStatement`. In the charts,
`∂_σ Y - Σₐ ∂ₐ² Y → 0` uniformly on `[-1/10, 1/10] × B̄(0, R)`.

*Why true.* `∂_σ Y = Δ_{g(zᵢ + σ)} Y = gᵃᵇ (∂ₐ∂_b Y - Γᶜₐ_b ∂_c Y)` in the chart (the heat
equation, interior times of the band). The coefficients `gᵃᵇ → δᵃᵇ` and `Γ → 0` uniformly on
the window (`C¹` convergence of the metrics) and `∂Y`, `∂²Y` are bounded (C1a).

*Strictly smaller.* A first and second order identity up to an error; no limit. -/
def CentredForwardHeatDefectStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (1 / 8) →
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) R, ∀ j : Fin 2,
      |fderiv ℝ (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q (1, 0) -
        ∑ a, iteratedFDeriv ℝ 2 (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q
          ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a),
            (0, EuclideanSpace.basisFun (Fin 4) ℝ a)]| ≤ ε

/-! ## The assemblies -/

/-- **`CentredPastLinearCoordinatesStatement` over its four children.** The generic extraction
`exists_subseq_linear_limit` applied to the coordinates at the past slice read in the charts;
the value at `0` is the pole value since `χ i 0 = p (φ i)`. -/
theorem centredPastLinearCoordinates_of_children
    (hJ : CentredPastSliceJetBoundsStatement.{u} E)
    (hH : CentredPastSliceHessianDecayStatement.{u} E)
    (hG : CentredPastSliceGramStatement.{u} E) (hP : CentredPastPoleValueStatement.{u} E) :
    CentredPastLinearCoordinatesStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hH' := hH hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hG' := hG hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hP' := hP hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15
  have hP'' : ∀ j, Tendsto (fun i => pastChartCoord B y (fun i => (z i).time) p φ χ i j 0)
      atTop (𝓝 0) := by
    intro j
    refine Tendsto.congr (fun i => ?_) ((hP' j).comp hφ.tendsto_atTop)
    simp only [Function.comp_apply, pastChartCoord, centredCoords]
    rw [(hreg.1 i).2.2]
  obtain ⟨ψ, hψ, v, hv, hconv⟩ := exists_subseq_linear_limit
    (fun j i => pastChartCoord B y (fun i => (z i).time) p φ χ i j) (fun N j => hJ' N j) hH'
    hG' hP''
  exact ⟨ψ, hψ, v, hv, fun K hK m ε hε => hconv K hK m ε hε⟩

/-- **`CentredForwardCoordinateLimitStatement` over its three children.** The generic
extraction `exists_subseq_heat_limit` applied to the coordinates read in the charts as
functions of `(σ, x)`. -/
theorem centredForwardCoordinateLimit_of_children
    (hJ : CentredForwardJointJetBoundsStatement.{u} E)
    (hgrowth : CentredForwardLinearGrowthStatement.{u} E)
    (hheat : CentredForwardHeatDefectStatement.{u} E) :
    CentredForwardCoordinateLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hg' := hgrowth hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 φ hφ U χ hreg hflat
  have hh' := hheat hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 φ hφ U χ hreg hflat
  obtain ⟨ψ, hψ, F, hF, hconv⟩ := exists_subseq_heat_limit (n := 4)
    (fun j i => forwardChartCoord B y (fun i => (z i).time) p φ χ i j) (fun N j => hJ' N j)
    hg' hh'
  exact ⟨ψ, hψ, F, hF, fun σ hσ K hK m ε hε => hconv σ hσ K hK m ε hε⟩

end RicciFlow.Bamler.Structure
