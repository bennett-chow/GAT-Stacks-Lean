/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreProof

/-! # The flat core of `Lem_improve_rrm_10`, split at the paper's steps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7147). `CentredFlatCoreStatement` is closed here over three children:

* `CentredPastFlatChartsStatement` (lines 7101–7146): the `𝔽`-limit, the regular limit of
  the centres, the splitting and flatness of the past part, the complete flat fiber and
  `HKThmNLC` give centred charts in which the metrics converge to the Euclidean metric on
  the past window `[-1/8, -1/16]` (the component of `ℛ_{(-3/2,-1)}` through `x∞` is the
  constant flow on `ℝ⁴`), and the splitting coordinates at the slice `-1/16` converge to
  orthonormal linear functions;
* `ForwardFlatChartsStatement` (line 7147, pseudolocality): past convergence to the flat
  metric on all compact sets extends to the two-sided window `[-1/8, 1/8]`;
* `CentredForwardCoordinatesStatement` (lines 7128–7129 at the centre slice): the splitting
  coordinates converge at the centre time to the same linear functions.

The assembly (`centredFlatCore_of_children`) is step 5 of the paper route: a rotation
`R` of `ℝ⁴` taking the last two coordinate vectors to the limit gradients, the charts
`ψ i = χ i ∘ R`, and the slices `0` and `-1/16`.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2 or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Chart vocabulary -/

/-- Centred charts: open domains containing `0` and exhausting `ℝ⁴`, smooth injective maps
with open image, and `χ i 0 = p i` (the first three clauses of `EuclideanChartsConverge`). -/
def CentredChartsRegular (X : ℕ → ClosedUnitRicciSource.{u} E) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M) : Prop :=
  (∀ i, IsOpen (U i) ∧ (0 : EuclideanSpace ℝ (Fin 4)) ∈ U i ∧ χ i 0 = p i) ∧
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (χ i) (U i) ∧
    InjOn (χ i) (U i) ∧ IsOpen (χ i '' U i))

/-- Joint smooth convergence of the pulled-back metrics `g(S i + σ)` to the Euclidean inner
product, for `σ ∈ [a, b]`, on every compact set, in the time, the point and both vectors. -/
def FlatWindowConverges (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M) (a b : ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ q : ℕ,
    MapCPConvergenceOn (Icc a b ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
      (fun i => rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))))
      (fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) => inner ℝ q.2.2.1 q.2.2.2)

/-- Smooth convergence of the time-`S i` metrics to the Euclidean metric, read on any pair
of vectors of norm at most one (frame-free form of the coefficient convergence). -/
def FlatSliceConverges (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ v w : EuclideanSpace ℝ (Fin 4), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun z => ((X i).data.S.base.metric (S i)).inner (χ i z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) z w) - inner ℝ v w) x‖ ≤ ε

/-- The time-`S i` coordinates `Y i j` read in the charts converge smoothly on compact sets
to the linear functions `z ↦ ⟪u j, z⟫`. -/
def LinearCoordinatesConverge (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M)
    (Y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j : Fin 2,
      ‖iteratedFDeriv ℝ m (fun z => Y i j (S i) (χ i z) - inner ℝ (u j) z) x‖ ≤ ε

/-! ## The children -/

/-- **Child A: the past flat charts** (`Lem_improve_rrm_10`, TeX lines 7101–7146). Same
hypotheses as `CentredFlatCoreStatement`. Along a subsequence there are centred charts
`χ i` in which the metrics converge to the Euclidean metric on the past window
`[zᵢ - 1/8, zᵢ - 1/16]`, and orthonormal `u` such that the splitting coordinates
`B (y - y(pᵢ, zᵢ))` at time `zᵢ - 1/16` converge to `z ↦ ⟪u j, z⟫`.

*Why true.* (Units `r = 1`; the paper's `r² = 2`, `t₀ = -1` halve times.) `𝔽`-convergence
of the rows pointed at `zᵢ + 1/2` (lines 7102–7106); the Claim (lines 7111–7119, with
`HKCenterConstantRmBound`, `SYNConvParabNbhd` and `r_Rm(pᵢ, zᵢ) ≥ 1`) gives a regular limit
`x∞` of the centres with an unscathed two-sided neighbourhood; change of base point
(line 7123); the coordinates converge smoothly on `ℛ` (lines 7128–7129); by
`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2` and `Thm_limit_from_static`
(conclusion (1), valid at `Δ = 2`) the past part splits off `ℝ²` and `Rm ≡ 0` there
(lines 7130–7135); the fiber floor gives a complete flat fiber, the component of
`ℛ_{(z∞ - 1/4, z∞)}` through `x∞` is a constant flow on `ℝ⁴/Γ`, and `HKThmNLC` forces `ℝ⁴`
(lines 7137–7146). Smooth convergence on that component (compact in time on
`[-1/8, -1/16]`, the per-row lower bound giving `ℛ ⊆ ℛ*` there) gives the charts, centred
since `pᵢ → x∞`. The limit coordinates split the flat metric, so they are affine with
orthonormal gradients; they are harmonic, hence constant in time along worldlines, and
vanish at `x∞` at the centre time (two-sided neighbourhood), so they are linear.

*Strictly smaller.* No convergence at the centre slice, no two-sided window and no
convergence of the coordinates at the centre time are claimed: these need pseudolocality
(line 7147). -/
def CentredPastFlatChartsStatement (E : Type uE) [NormedAddCommGroup E]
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
      (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 4)), Orthonormal ℝ u ∧
      CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ ∧
      FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) ∧
      LinearCoordinatesConverge (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 16) χ
        (fun i => splittingLinearAction (B (φ i))
          (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i)))) u

/-- **Child B: forward flat extension by pseudolocality** (TeX line 7147). Rows regular on
`[Tᵢ - 3, Tᵢ + 3]`, with centred charts in which the metrics converge to the Euclidean
metric on the past window `[Tᵢ - 1/8, Tᵢ - 1/16]` on every compact set, converge on the
two-sided window `[Tᵢ - 1/8, Tᵢ + 1/8]`, jointly and on every slice.

*Why true.* At `s = Tᵢ - 1/16` the charts converge to `ℝ⁴` on every compact set, so the
row balls of any radius about chart images are eventually almost Euclidean
(`chartsInitialGeometry`), and pseudolocality on the rows
(`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry`, regular on `[s-2, s+2]`)
gives `|Rm| ≤ a/t + b` on `(s, s + 1]` for all `a, b > 0`. B.-L. Chen's local estimate and
Shi's estimates give uniform `C^m` bounds of the pulled-back metrics on `[s, s + 1/2]`;
every subsequential limit is a Ricci flow from flat `ℝ⁴` with `|Rm| ≤ a/t + b` for all
`a, b`, hence flat and static. The limit is unique, so the whole sequence converges, on
`[Tᵢ - 1/8, Tᵢ + 1/8]`. Slice convergence is the restriction of joint convergence. Pure
Ricci flow: no splitting, entropy or fiber appears. -/
def ForwardFlatChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ →
  FlatWindowConverges X T χ (-1 / 8) (-1 / 16) →
  FlatWindowConverges X T χ (-1 / 8) (1 / 8) ∧
    ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), FlatSliceConverges X (fun i => T i + σ) χ

/-- **Child C: the coordinates at the centre slice** (TeX lines 7128–7129 read at the
centre time, after line 7147). Same row hypotheses as `CentredFlatCoreStatement`; along
any subsequence with centred charts converging to `ℝ⁴` on the two-sided window, if the
coordinates at time `zᵢ - 1/16` converge to `z ↦ ⟪u j, z⟫` with `u` orthonormal, they
converge to the same functions at time `zᵢ`.

*Why true.* `Lem_splitting_map_HE_control_beyond` bounds the coordinates on
`P*`-neighbourhoods of `(pᵢ, zᵢ)`, with at most linear growth in the chart distance;
interior parabolic estimates for `□ y = 0` on the converging metrics give `C^m` bounds on
`K × [-1/16, 1/16]`; every subsequential limit solves the heat equation on static flat
`ℝ⁴`, equals `⟪u j, ·⟫` at time `-1/16` and has at most linear growth, so it is
`⟪u j, ·⟫` (Tychonoff uniqueness); hence the whole sequence converges at time `0`.

*Strictly smaller.* No charts are produced; only the coordinate slice is moved. -/
def CentredForwardCoordinatesStatement (E : Type uE) [NormedAddCommGroup E]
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
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 4)), Orthonormal ℝ u →
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (1 / 8) →
  LinearCoordinatesConverge (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 16) χ
    (fun i => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i)))) u →
  LinearCoordinatesConverge (fun i => X (φ i)) (fun i => (z (φ i)).time) χ
    (fun i => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (z (φ i)).time (p (φ i)))) u

/-! ## Rotations -/

/-- An orthonormal pair in `ℝ⁴` is the image of the last two coordinate vectors under a
linear isometry. -/
theorem exists_rotation_lastTwo (u : Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hu : Orthonormal ℝ u) :
    ∃ R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ j : Fin 2, R (EuclideanSpace.single ⟨j.1 + 2, by omega⟩ 1) = u j := by
  classical
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun k =>
    if h : 2 ≤ k.1 then u ⟨k.1 - 2, by omega⟩ else 0
  let s : Set (Fin 4) := {k | 2 ≤ k.1}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : 2 ≤ i.1 := hi
    have hj' : 2 ≤ j.1 := hj
    simp only [Set.domRestrict_apply, v, hi', hj', ↓reduceDIte]
    rw [orthonormal_iff_ite.1 hu]
    have hiff : ((⟨i.1 - 2, by omega⟩ : Fin 2) = ⟨j.1 - 2, by omega⟩) ↔
        ((⟨i, hi⟩ : s) = ⟨j, hj⟩) := by
      rw [Subtype.mk.injEq, Fin.mk.injEq, Fin.ext_iff]
      omega
    simp only [hiff]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, fun j => ?_⟩
  have hj : (⟨j.1 + 2, by omega⟩ : Fin 4) ∈ s := show 2 ≤ j.1 + 2 by omega
  rw [b.repr_symm_single, hb _ hj]
  simp [v]

/-- The rotation of the joint variables `(σ, z, v, w)`. -/
def jointRotation (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    where
  toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr
    (R.toLinearEquiv.prodCongr (R.toLinearEquiv.prodCongr R.toLinearEquiv))
  norm_map' q := by simp [Prod.norm_def]

@[simp] theorem jointRotation_apply
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    jointRotation R q = (q.1, R q.2.1, R q.2.2.1, R q.2.2.2) := rfl

omit [FiniteDimensional ℝ E] in
/-- The chain rule for a chart precomposed with a linear isometry. -/
theorem mfderiv_comp_isometry_apply {V M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace E M] (χ : V → M)
    (R : V ≃ₗᵢ[ℝ] V) (x : V) (hd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) χ (R x)) (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => χ (R z)) x v =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) χ (R x) (R v) := by
  let Lr : V ≃L[ℝ] V := R.toContinuousLinearEquiv
  have hc := mfderiv_comp x (f := (Lr : V → V)) (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
    (I'' := 𝓘(ℝ, E)) hd Lr.mdifferentiableAt
  rw [Lr.mfderiv_eq] at hc
  exact congrArg (fun f => f v) hc

omit [FiniteDimensional ℝ E] in
/-- The coordinate expression in the identity chart. -/
theorem rowMetricCoord_refl_apply {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → M)
    (q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    rowMetricCoord g t φ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) q =
      (g (t + q.1)).inner (φ q.2.1)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ q.2.1 q.2.2.1)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ q.2.1 q.2.2.2) := rfl

/-! ## Transport through a rotation -/

section Transport
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}
  (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

/-- A chart is differentiable at points of its domain. -/
theorem CentredChartsRegular.mdifferentiableAt (hreg : CentredChartsRegular X p U χ)
    {i : ℕ} {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ U i) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x :=
  ((hreg.2.2 i).1.contMDiffAt ((hreg.1 i).1.mem_nhds hx)).mdifferentiableAt (by simp)

/-- Rotated charts are centred charts. -/
theorem CentredChartsRegular.rotate (hreg : CentredChartsRegular X p U χ) :
    CentredChartsRegular X p (fun i => R ⁻¹' U i) (fun i v => χ i (R v)) := by
  refine ⟨fun i => ⟨(hreg.1 i).1.preimage R.continuous, ?_, ?_⟩, fun K hK => ?_,
    fun i => ⟨?_, ?_, ?_⟩⟩
  · change R 0 ∈ U i
    rw [map_zero]
    exact (hreg.1 i).2.1
  · change χ i (R 0) = p i
    rw [map_zero]
    exact (hreg.1 i).2.2
  · filter_upwards [hreg.2.1 _ (hK.image R.continuous)] with i hi x hx
    exact hi (mem_image_of_mem _ hx)
  · exact (hreg.2.2 i).1.comp R.contDiff.contMDiff.contMDiffOn fun v hv => hv
  · intro v hv v' hv' h
    exact R.injective ((hreg.2.2 i).2.1 hv hv' h)
  · have : (fun v => χ i (R v)) '' (R ⁻¹' U i) = χ i '' U i := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨R.symm v, ?_, ?_⟩
        · change R (R.symm v) ∈ U i
          rwa [R.apply_symm_apply]
        · change χ i (R (R.symm v)) = χ i v
          rw [R.apply_symm_apply]
    rw [this]
    exact (hreg.2.2 i).2.2

/-- Joint window convergence survives the rotation of the charts. -/
theorem FlatWindowConverges.rotate (hreg : CentredChartsRegular X p U χ) {a b : ℝ}
    (h : FlatWindowConverges X S χ a b) :
    FlatWindowConverges X S (fun i v => χ i (R v)) a b := by
  intro K hK q ε hε
  have hK' : IsCompact (R '' K) := hK.image R.continuous
  obtain ⟨k0, hk0⟩ := h (R '' K) hK' q ε hε
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hreg.2.1 _ hK')
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  have hxU : R x.2.1 ∈ U k := hk1 k (le_of_max_le_right hk) (mem_image_of_mem _ hx2)
  have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) =>
        rowMetricCoord (X k).data.S.base.metric (S k) (fun v => χ k (R v))
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) q -
          inner ℝ q.2.2.1 q.2.2.2) =ᶠ[𝓝 x]
      (fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) =>
        rowMetricCoord (X k).data.S.base.metric (S k) (χ k)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) q -
          inner ℝ q.2.2.1 q.2.2.2) ∘ jointRotation R := by
    have hopen : IsOpen ((fun q : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) => R q.2.1) ⁻¹' U k) :=
      (hreg.1 k).1.preimage (R.continuous.comp (continuous_fst.comp continuous_snd))
    filter_upwards [hopen.mem_nhds hxU] with q hq
    have hd := hreg.mdifferentiableAt hq
    simp only [Function.comp_apply, rowMetricCoord_refl_apply, jointRotation_apply]
    rw [mfderiv_comp_isometry_apply _ R _ hd, mfderiv_comp_isometry_apply _ R _ hd,
      LinearIsometryEquiv.inner_map_map]
    rfl
  refine le_of_eq_of_le (congrArg norm (hev.iteratedFDeriv ℝ r).eq_of_nhds) ?_
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  refine hk0 k (le_of_max_le_left hk) r hr _ ⟨hx1, mem_image_of_mem _ hx2, ?_, ?_⟩
  · simpa [mem_closedBall_zero_iff] using hx3
  · simpa [mem_closedBall_zero_iff] using hx4

/-- Slice convergence gives the coefficient convergence of the rotated charts. -/
theorem euclideanChartsConverge_rotate (hreg : CentredChartsRegular X p U χ)
    (h : FlatSliceConverges X S χ) :
    EuclideanChartsConverge X 4 S p (fun i => R ⁻¹' U i) (fun i v => χ i (R v)) := by
  obtain ⟨h1, h2, h3⟩ := hreg.rotate R
  refine ⟨h1, h2, h3, fun K hK m ε hε => ?_⟩
  have hK' : IsCompact (R '' K) := hK.image R.continuous
  filter_upwards [h _ hK' m ε hε, hreg.2.1 _ hK'] with i hi hKU x hx a b
  have hxU : R x ∈ U i := hKU (mem_image_of_mem _ hx)
  have hev : (fun z => ((X i).data.S.base.metric (S i)).inner (χ i (R z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun v => χ i (R v)) z
          (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (fun v => χ i (R v)) z
          (EuclideanSpace.single b 1)) - if a = b then 1 else 0) =ᶠ[𝓝 x]
      (fun z => ((X i).data.S.base.metric (S i)).inner (χ i z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) z
          (R (EuclideanSpace.single a 1)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) z
          (R (EuclideanSpace.single b 1))) -
          inner ℝ (R (EuclideanSpace.single a 1)) (R (EuclideanSpace.single b 1))) ∘ R := by
    filter_upwards [((hreg.1 i).1.preimage R.continuous).mem_nhds hxU] with v hv
    have hd := hreg.mdifferentiableAt hv
    simp only [Function.comp_apply]
    rw [mfderiv_comp_isometry_apply _ R _ hd, mfderiv_comp_isometry_apply _ R _ hd,
      LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  refine le_of_eq_of_le (congrArg norm (hev.iteratedFDeriv ℝ m).eq_of_nhds) ?_
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hi (R x) (mem_image_of_mem _ hx) _ _ (by simp) (by simp)

/-- Linear coordinate convergence gives the split coordinates of the rotated charts. -/
theorem splitCoordinatesConverge_rotate {Y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
    {u : Fin 2 → EuclideanSpace ℝ (Fin 4)}
    (hR : ∀ j : Fin 2, R (EuclideanSpace.single ⟨j.1 + 2, by omega⟩ 1) = u j)
    (h : LinearCoordinatesConverge X S χ Y u) :
    SplitCoordinatesConverge X 4 S (fun i v => χ i (R v)) Y := by
  intro K hK m ε hε
  filter_upwards [h _ (hK.image R.continuous) m ε hε] with i hi x hx j
  have e : (fun v => Y i j (S i) (χ i (R v)) - v ⟨j.1 + 2, by omega⟩) =
      (fun v => Y i j (S i) (χ i v) - inner ℝ (u j) v) ∘ R := by
    funext v
    simp only [Function.comp_apply]
    rw [← hR j, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hi (R x) (mem_image_of_mem _ hx) j

end Transport

/-! ## The assembly -/

/-- **`CentredFlatCoreStatement` over its three children** (step 5 of the paper route). The
past charts of child A extend to the two-sided window by child B; child C moves the
coordinate limit to the centre slice; a rotation `R` with `R e_{j+2} = u j` makes the
limit coordinates the last two projections. The slices are `0` and `-τ`, `τ = 1/16`. -/
theorem centredFlatCore_of_children (hA : CentredPastFlatChartsStatement.{u} E)
    (hB : ForwardFlatChartsStatement.{u} E) (hC : CentredForwardCoordinatesStatement.{u} E) :
    CentredFlatCoreStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨φ, hφ, U, χ, u, hu, hreg, hpast, hcoord⟩ := hA hdim hWA A X e y w T₀ L z p B δ D
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨hwin, hslice⟩ := hB hdim (fun i => X (φ i)) (fun i => (z (φ i)).time)
    (fun i => p (φ i)) U χ
    (fun i => centred_window_subset_three (h1 (φ i)) (h3 (φ i)) (h6 (φ i))) hreg hpast
  have hcoordT := hC hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15 φ hφ U χ u hu hreg hwin hcoord
  obtain ⟨R, hR⟩ := exists_rotation_lastTwo u hu
  have hs0 : FlatSliceConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ := by
    have h0 := hslice 0 ⟨by norm_num, by norm_num⟩
    simp only [add_zero] at h0
    exact h0
  have hsτ : FlatSliceConverges (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 16) χ := by
    have h0 := hslice (-(1 / 16)) ⟨by norm_num, by norm_num⟩
    simp only [← sub_eq_add_neg] at h0
    exact h0
  have hwinR := hwin.rotate R hreg
  refine ⟨φ, hφ, fun i => R ⁻¹' U i, fun i v => χ i (R v),
    euclideanChartsConverge_rotate R hreg hs0,
    ⟨1 / 16, by norm_num, by norm_num, euclideanChartsConverge_rotate R hreg hsτ⟩,
    splitCoordinatesConverge_rotate R hR hcoordT, fun K hK => ⟨1 / 8, by norm_num, fun q => ?_⟩⟩
  exact (hwinR K hK q).mono_set
    (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl)

end RicciFlow.Bamler.Structure
