/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplitProof
import RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness

/-! # Children of the past flat charts and of the forward coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7147). Two children of `CentredFlatCoreSplitProof.lean` are closed here.

`CentredPastFlatChartsStatement` (child A there) over two children:

* `CentredPastFlatLimitChartsStatement` (lines 7101–7146): along a subsequence, centred
  charts in which the metrics converge to the Euclidean metric on the past window
  `[zᵢ - 1/8, zᵢ - 1/16]`;
* `CentredPastLinearCoordinatesStatement` (lines 7128–7135): for any subsequence and any such
  centred past flat charts, along a further subsequence the splitting coordinates at time
  `zᵢ - 1/16` converge to `z ↦ ⟪u j, z⟫` with `u` orthonormal.

`CentredForwardCoordinatesStatement` (child C there) over one child:

* `CentredForwardCoordinateLimitStatement` (compactness, lines 7128–7129 and 7147): along a
  further subsequence, the coordinates read in the charts converge at every slice
  `zᵢ + σ`, `σ ∈ [-1/16, 0]`, to a linear-growth solution `F` of the Euclidean heat
  equation.

The identification of `F` is proved, not posited: `F(-1/16) = ⟪u, ·⟫` by uniqueness of
limits, so `F(0) = ⟪u, ·⟫` by the proved uniqueness theorem
`eq_inner_of_isLinearGrowthHeatSolution` (maximum principle with a paraboloid barrier), and
the whole sequence converges by the subsequence principle
`LinearCoordinatesConverge.of_forall_subseq`.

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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Subsequences -/

section Subsequences
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}
  {ψ : ℕ → ℕ}

/-- Centred charts pass to subsequences. -/
theorem CentredChartsRegular.subseq (h : CentredChartsRegular X p U χ) (hψ : StrictMono ψ) :
    CentredChartsRegular (fun i => X (ψ i)) (fun i => p (ψ i)) (fun i => U (ψ i))
      (fun i => χ (ψ i)) :=
  ⟨fun i => h.1 (ψ i), fun K hK => hψ.tendsto_atTop.eventually (h.2.1 K hK),
    fun i => h.2.2 (ψ i)⟩

/-- Flat window convergence passes to subsequences. -/
theorem FlatWindowConverges.subseq {a b : ℝ} (h : FlatWindowConverges X S χ a b)
    (hψ : StrictMono ψ) :
    FlatWindowConverges (fun i => X (ψ i)) (fun i => S (ψ i)) (fun i => χ (ψ i)) a b :=
  fun K hK q => (h K hK q).comp_subseq hψ

/-- Convergence of the coordinates read in the charts, at the times `S i`, to arbitrary
functions `f j` (`LinearCoordinatesConverge` is the case `f j = ⟪u j, ·⟫`). -/
def CoordinatesConvergeTo (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M)
    (Y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 4) → ℝ) :
    Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j : Fin 2,
      ‖iteratedFDeriv ℝ m (fun z => Y i j (S i) (χ i z) - f j z) x‖ ≤ ε

/-- Linear coordinate convergence passes to subsequences. -/
theorem LinearCoordinatesConverge.subseq {Y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
    {u : Fin 2 → EuclideanSpace ℝ (Fin 4)} (h : LinearCoordinatesConverge X S χ Y u)
    (hψ : StrictMono ψ) :
    LinearCoordinatesConverge (fun i => X (ψ i)) (fun i => S (ψ i)) (fun i => χ (ψ i))
      (fun i => Y (ψ i)) u :=
  fun K hK m ε hε => hψ.tendsto_atTop.eventually (h K hK m ε hε)

/-- **The subsequence principle.** If every subsequence has a further subsequence along which
the coordinates converge to `⟪u, ·⟫`, the whole sequence does. -/
theorem LinearCoordinatesConverge.of_forall_subseq {Y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
    {u : Fin 2 → EuclideanSpace ℝ (Fin 4)}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      LinearCoordinatesConverge (fun i => X (ψ (ψ' i))) (fun i => S (ψ (ψ' i)))
        (fun i => χ (ψ (ψ' i))) (fun i => Y (ψ (ψ' i))) u) :
    LinearCoordinatesConverge X S χ Y u := by
  intro K hK m ε hε
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨ψ', -, hgood⟩ := h ψ hψ
  obtain ⟨i, hi⟩ := (hgood K hK m ε hε).exists
  exact hbad (ψ' i) hi

end Subsequences

/-! ## The children -/

/-- **Child A1: the past flat limit charts** (`Lem_improve_rrm_10`, TeX lines 7101–7146).
Same hypotheses as `CentredPastFlatChartsStatement`. Along a subsequence there are centred
charts `χ i` in which the metrics converge to the Euclidean metric on the past window
`[zᵢ - 1/8, zᵢ - 1/16]`.

*Why true.* (Units `r = 1`.) `𝔽`-convergence of the rows (lines 7102–7106); the Claim (lines
7111–7119, `r_Rm(pᵢ, zᵢ) ≥ 1`) gives a regular limit `x∞` of the centres; by
`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2` and `Thm_limit_from_static` the past
part splits off `ℝ²` and is flat (lines 7130–7135); the fiber floor (`Dᵢ → ∞`) gives a
complete flat fiber, so the component of `ℛ_{(z∞ - 1/4, z∞)}` through `x∞` is a constant flow
on `ℝ⁴/Γ`, and `HKThmNLC` forces `Γ = 1` (lines 7137–7146). Smooth convergence on that
component, compact in time on `[-1/8, -1/16]`, gives the charts, centred since `pᵢ → x∞`.

*Strictly smaller.* No statement about the splitting coordinates. -/
def CentredPastFlatLimitChartsStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
      (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
      CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ ∧
      FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16)

/-- **Child A2: the past coordinates in given flat charts** (TeX lines 7128–7135). Same row
hypotheses as `CentredPastFlatChartsStatement`. For every subsequence `φ` and every family of
centred charts in which the metrics converge to the Euclidean metric on the past window
`[zᵢ - 1/8, zᵢ - 1/16]`, along a further subsequence the coordinates
`B (y - y(pᵢ, zᵢ))` at time `zᵢ - 1/16` converge to `z ↦ ⟪u j, z⟫` with `u` orthonormal.

*Why true.* The coordinates solve the heat equation; the strong splitting bounds
(`∫ |⟨∇yₐ, ∇y_b⟩ - δₐ_b| dν ≤ δ`, `∫∫ |∇² y|² dν dt ≤ δ`) and the conjugate heat kernel lower
bound on bounded sets about `pᵢ` give local `L²` bounds in the charts, and interior parabolic
estimates on the converging metrics give `C^m` bounds at time `zᵢ - 1/16`; a further
subsequence converges. The limit has vanishing Hessian (the Hessian integral tends to `0`) and
orthonormal gradients (the Gram defect tends to `0`), so it is affine with orthonormal
gradients `u`. Its value at `0` is `lim (y(pᵢ, zᵢ - 1/16) - y(pᵢ, zᵢ))`, which is `0`: on the
two-sided regular neighbourhood of `x∞` (`r_Rm(pᵢ, zᵢ) ≥ 1`) the limit coordinates are
harmonic (`Δ = tr ∇² = 0`), hence constant in time along the static worldline of `x∞`.

*Strictly smaller.* No charts are produced; the charts are given. -/
def CentredPastLinearCoordinatesStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ u : Fin 2 → EuclideanSpace ℝ (Fin 4), Orthonormal ℝ u ∧
      LinearCoordinatesConverge (fun i => X (φ (ψ i))) (fun i => (z (φ (ψ i))).time - 1 / 16)
        (fun i => χ (ψ i))
        (fun i => splittingLinearAction (B (φ (ψ i)))
          (poleShiftedCoordinates (y (φ (ψ i))) (z (φ (ψ i))).time (p (φ (ψ i))))) u

/-- **Child C1: the forward coordinate limit** (TeX lines 7128–7129 and 7147, compactness).
Same row hypotheses as `CentredForwardCoordinatesStatement`. For every subsequence `φ` and
centred charts in which the metrics converge to the Euclidean metric on the two-sided window
`[zᵢ - 1/8, zᵢ + 1/8]`, along a further subsequence the coordinates `B (y - y(pᵢ, zᵢ))` read
in the charts converge at every slice `zᵢ + σ`, `σ ∈ [-1/16, 0]`, to `F j σ`, where each `F j`
is a linear-growth solution of the Euclidean heat equation on `[-1/16, 0] × ℝ⁴`.

*Why true.* `Lem_splitting_map_HE_control_beyond` bounds the coordinates on
`P*`-neighbourhoods of `(pᵢ, zᵢ)` with at most linear growth in the distance, which is
comparable to the chart distance on the converging window; interior parabolic estimates for
`□ y = 0` with the converging metrics give uniform `C^m` bounds on `[-1/16, 0] × K`;
Arzelà–Ascoli and a diagonal argument give a further subsequence converging in `C^m` jointly,
so at every slice. The limit solves `∂_t F = Δ F` (the coefficients converge to the Euclidean
ones) and inherits the linear growth bound.

*Strictly smaller.* The limit is not identified; no initial value is used. -/
def CentredForwardCoordinateLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 4) → ℝ,
      (∀ j, IsLinearGrowthHeatSolution (-1 / 16) 0 (F j)) ∧
      ∀ σ ∈ Icc (-1 / 16 : ℝ) 0,
        CoordinatesConvergeTo (fun i => X (φ (ψ i))) (fun i => (z (φ (ψ i))).time + σ)
          (fun i => χ (ψ i))
          (fun i => splittingLinearAction (B (φ (ψ i)))
            (poleShiftedCoordinates (y (φ (ψ i))) (z (φ (ψ i))).time (p (φ (ψ i)))))
          (fun j => F j σ)

/-! ## The assemblies -/

/-- **`CentredPastFlatChartsStatement` over its two children.** Take the charts of A1 and pass
to the further subsequence of A2. -/
theorem centredPastFlatCharts_of_children (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hA2 : CentredPastLinearCoordinatesStatement.{u} E) :
    CentredPastFlatChartsStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨φ, hφ, U, χ, hreg, hflat⟩ := hA1 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨ψ, hψ, u, hu, hlin⟩ := hA2 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 h12 h13 h14 h15 φ hφ U χ hreg hflat
  exact ⟨fun i => φ (ψ i), hφ.comp hψ, fun i => U (ψ i), fun i => χ (ψ i), u, hu,
    hreg.subseq hψ, hflat.subseq hψ, hlin⟩

/-- **`CentredForwardCoordinatesStatement` over the forward coordinate limit.** For each
subsequence, C1 gives a further subsequence and a linear-growth heat solution `F`; the
hypothesis at `zᵢ - 1/16` forces `F(-1/16) = ⟪u, ·⟫` (uniqueness of limits), the proved
uniqueness theorem gives `F(0) = ⟪u, ·⟫`, and the slice `σ = 0` is the conclusion along that
subsequence. The subsequence principle concludes. -/
theorem centredForwardCoordinates_of_limit
    (hC1 : CentredForwardCoordinateLimitStatement.{u} E) :
    CentredForwardCoordinatesStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ u _ hreg hflat hpast
  refine LinearCoordinatesConverge.of_forall_subseq fun ψ hψ => ?_
  obtain ⟨ψ', hψ', F, hF, hconv⟩ := hC1 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5
    h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun i => φ (ψ i)) (hφ.comp hψ) (fun i => U (ψ i))
    (fun i => χ (ψ i)) (hreg.subseq hψ) (hflat.subseq hψ)
  refine ⟨ψ', hψ', ?_⟩
  have hpast' := (hpast.subseq hψ).subseq hψ'
  have hinit : ∀ j x, F j (-1 / 16) x = inner ℝ (u j) x := by
    intro j x
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hA := hpast' {x} isCompact_singleton 0 (ε / 2) (half_pos hε)
    have hB := hconv (-1 / 16) ⟨le_rfl, by norm_num⟩ {x} isCompact_singleton 0 (ε / 2)
      (half_pos hε)
    obtain ⟨i, hiA, hiB⟩ := (hA.and hB).exists
    have a1 := hiA x rfl j
    have b1 := hiB x rfl j
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at a1 b1
    have ht : (z (φ (ψ (ψ' i)))).time + -1 / 16 = (z (φ (ψ (ψ' i)))).time - 1 / 16 := by
      ring
    dsimp only at a1 b1
    rw [ht] at b1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  have hzero : (fun j => F j 0) = fun j x => inner ℝ (u j) x :=
    funext fun j => funext fun x => eq_inner_of_isLinearGrowthHeatSolution (hF j) (u j)
      (hinit j) 0 ⟨by norm_num, le_rfl⟩ x
  have h0 := hconv 0 ⟨by norm_num, le_rfl⟩
  rw [hzero] at h0
  simp only [add_zero] at h0
  exact h0

end RicciFlow.Bamler.Structure
