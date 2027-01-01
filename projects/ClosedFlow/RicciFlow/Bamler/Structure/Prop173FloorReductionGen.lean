/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173EntropyGapGen

/-! # The slicing and factor-ten layer of Proposition 17.3 in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_curv_bound_slice` (line 6981) with
`Cl_Y_prime_F`, `Cl_rprime_A` (line 6774) and `Cl_r_pp_point_picking`; `Prop_Slicing_c`;
`Lem_improve_rrm_10` (lines 7078–7150); the proof of `Prop_eps_reg_codim_4_weaker`
(lines 7299–7346).

This file reduces the frozen `SelectedFiberFloorReductionStatementGen E n` to three named
general-`n` children (`selectedFiberFloorReductionGen_of_children`):

1. `SplitFiberGoodSelectionStatementGen` (transverse disks, the regular-fiber selector with
   stopping parameters below a ceiling, `Cl_rprime_A`, and the slice oscillation
   `Prop_Slicing_c` on the selected fibers);
2. `FactorTenEntropyScaleScalingStatementGen` (parabolic rescaling from `r = 1` to `r > 0`);
3. `SplitFiberFloorOfImprovementStatementGen` (`Cl_Y_prime_F`, point picking and the
   application of `Lem_improve_rrm_10` at the picked point).

The interface between the selector and the factor-ten step is stated without a stopping
test: the dimension-four stopping test `noStrictStoppingFailure` is specific to two
coordinates, and only its consequences (strong splitting and staticity at every scale
`≤ 1/10`, and the quarter-power oscillation) are consumed downstream.

Proved here:

* `factorTenEntropyScaleUnitGen_of_centredLimit`: `Lem_improve_rrm_10`, line 7150, at `r = 1`,
  by contradiction from `CentredSplitStaticEntropyLimitStatementGen` and
  `Prop_eps_reg_codim_2` (as `factorTenEntropyScaleUnit_of_centredLimit` in dimension four);
* `exists_picked_original_radius_bound_of_regular_slab_entropy_gen`: Bamler I entropy
  ε-regularity at an arbitrary point, in every dimension `n ≥ 1`;
* `factorTenImprovementGen_of_entropyScale`: `Lem_improve_rrm_10` from the entropy scale
  statement (as `factorTenImprovement_of_children`);
* `selectedFiberFloorReductionGen_of_children`: the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-! ## The factor-ten statements in dimension `n` -/

/-- The intrinsic fiber floor of `Lem_improve_rrm_10` at scale `r`: `p` lies on the fiber
`y(s, ·)⁻¹(a)`, and every fiber point at intrinsic distance `< D r` from `p` has
`r_Rm ≥ r / 2` at time `s`. At `r = 1` this is `IntrinsicFiberFloorAtGen` up to `D * 1`. -/
def IntrinsicFiberFloorAtScaleGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (s : ℝ) (a : Fin k → ℝ) (p : X.data.M) (D r : ℝ) :
    Prop :=
  p ∈ splitFiber y s a ∧ ∀ p' ∈ splitFiber y s a,
    subsetPathEDist (X.data.S.base.metric s) (splitFiber y s a) p p' < ENNReal.ofReal (D * r) →
    ENNReal.ofReal (r / 2) ≤ curvatureRadius X.data.S p' s

/-- **The factor-ten entropy scale at `r = 1`, dimension `n`.** Bamler III,
`Lem_improve_rrm_10`, last step of the proof (line 7150): under the lemma's hypotheses at
scale one, with `ε` small and `D` large, the centred entropy at scale `Λ` is `≥ -η`. The
hypotheses are exactly the row hypotheses of `CentredSplitStaticEntropyLimitStatementGen`;
it is proved from that statement below (`factorTenEntropyScaleUnitGen_of_centredLimit`). -/
def FactorTenEntropyScaleUnitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y η Λ : ℝ, 0 < η → 1 ≤ Λ →
  ∃ D εbar : ℝ, 0 < D ∧ 0 < εbar ∧ εbar ≤ 1 / 100 ∧ εbar * Λ ^ 2 ≤ 1 ∧
  ∀ ε ∈ Ioc (0 : ℝ) εbar,
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (s : ℝ)
    (a : Fin (n - 2) → ℝ) (p : X.data.M) (B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
  B.det ≠ 0 → (∀ j, a j ∈ Ioo (-1 : ℝ) 1) →
  Icc (splittingStart s ε 1) (s + 100) ⊆ X.domain.regular →
  X.kernelStart ≤ splittingStart s ε 1 → s + 100 ≤ X.time →
  (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
    (Icc (splittingStart s ε 1) (s + 1) ×ˢ univ)) →
  (∀ j, ∀ s' ∈ Icc (splittingStart s ε 1) (s + 1), ∀ x,
    HasDerivWithinAt (fun s' => y j s' x) (sliceLaplacian X.data.S.base.metric s' (y j s') x)
      (Icc (splittingStart s ε 1) (s + 1)) s') →
  -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart s ε 1) s p →
  ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p s →
  IsStrongSplittingMap X.data.S.base.metric X.kernel s ε 1 p
    (splittingLinearAction B (poleShiftedCoordinates y s p)) →
  IsScaleNormalizedAlmostStatic X.data.S X.kernel s ε 1 p →
  RegularSplitFiber X y s a → IntrinsicFiberFloorAtGen X y s a p D →
  -η ≤ pointedNashEntropy X.data.S.base.metric X.kernel (s - Λ ^ 2) s p

/-- **The factor-ten entropy scale at every scale `r > 0`, dimension `n`.** As
`FactorTenEntropyScaleStatement` with `n - 2` coordinates, the fiber `y(s, ·)⁻¹(a)` and its
intrinsic path distance. -/
def FactorTenEntropyScaleStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y η Λ : ℝ, 0 < η → 1 ≤ Λ →
  ∃ D εbar : ℝ, 0 < D ∧ 0 < εbar ∧ εbar ≤ 1 / 100 ∧ εbar * Λ ^ 2 ≤ 1 ∧
  ∀ ε ∈ Ioc (0 : ℝ) εbar,
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (s : ℝ)
    (a : Fin (n - 2) → ℝ) (p : X.data.M) (r : ℝ) (B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
  0 < r → B.det ≠ 0 → (∀ j, a j ∈ Ioo (-1 : ℝ) 1) →
  Icc (splittingStart s ε r) (s + 100 * r ^ 2) ⊆ X.domain.regular →
  X.kernelStart ≤ splittingStart s ε r → s + 100 * r ^ 2 ≤ X.time →
  (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
    (Icc (splittingStart s ε r) (s + r ^ 2) ×ˢ univ)) →
  (∀ j, ∀ s' ∈ Icc (splittingStart s ε r) (s + r ^ 2), ∀ x,
    HasDerivWithinAt (fun s' => y j s' x) (sliceLaplacian X.data.S.base.metric s' (y j s') x)
      (Icc (splittingStart s ε r) (s + r ^ 2)) s') →
  -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart s ε r) s p →
  ENNReal.ofReal r ≤ curvatureRadius X.data.S p s →
  IsStrongSplittingMap X.data.S.base.metric X.kernel s ε r p
    (splittingLinearAction B (poleShiftedCoordinates y s p)) →
  IsScaleNormalizedAlmostStatic X.data.S X.kernel s ε r p →
  RegularSplitFiber X y s a → IntrinsicFiberFloorAtScaleGen X y s a p D r →
  -η ≤ pointedNashEntropy X.data.S.base.metric X.kernel (s - (Λ * r) ^ 2) s p

/-- **`Lem_improve_rrm_10` in dimension `n`** (line 7078). For an entropy bound `Y` there are
`D` and `εbar ≤ 1/100` such that for `ε ≤ εbar`: a point `p` of a regular fiber
`y(s, ·)⁻¹(a)` with entropy `≥ -Y` at age `ε⁻¹ r²`, `r_Rm ≥ r`, a strong `(n-2, ε, r)`-splitting
`B(y - y(p))`, scale-normalized `(ε, r)`-staticity, heat coordinates on
`[s - ε⁻¹ r², s + r²]`, and `r_Rm ≥ r/2` on the intrinsic `D r`-ball of the fiber, has
`r_Rm(p, s) ≥ 10 r`. Proved below from `FactorTenEntropyScaleStatementGen`. -/
def FactorTenImprovementStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → ∀ Y : ℝ,
  ∃ D εbar : ℝ, 0 < D ∧ 0 < εbar ∧ εbar ≤ 1 / 100 ∧
  ∀ ε ∈ Ioc (0 : ℝ) εbar,
  ∀ (X : ClosedUnitRicciSource.{u} E) (y : Fin (n - 2) → ℝ → X.data.M → ℝ) (s : ℝ)
    (a : Fin (n - 2) → ℝ) (p : X.data.M) (r : ℝ) (B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
  0 < r → B.det ≠ 0 → (∀ j, a j ∈ Ioo (-1 : ℝ) 1) →
  Icc (splittingStart s ε r) (s + 100 * r ^ 2) ⊆ X.domain.regular →
  X.kernelStart ≤ splittingStart s ε r → s + 100 * r ^ 2 ≤ X.time →
  (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
    (Icc (splittingStart s ε r) (s + r ^ 2) ×ˢ univ)) →
  (∀ j, ∀ s' ∈ Icc (splittingStart s ε r) (s + r ^ 2), ∀ x,
    HasDerivWithinAt (fun s' => y j s' x) (sliceLaplacian X.data.S.base.metric s' (y j s') x)
      (Icc (splittingStart s ε r) (s + r ^ 2)) s') →
  -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart s ε r) s p →
  ENNReal.ofReal r ≤ curvatureRadius X.data.S p s →
  IsStrongSplittingMap X.data.S.base.metric X.kernel s ε r p
    (splittingLinearAction B (poleShiftedCoordinates y s p)) →
  IsScaleNormalizedAlmostStatic X.data.S X.kernel s ε r p →
  RegularSplitFiber X y s a → IntrinsicFiberFloorAtScaleGen X y s a p D r →
  ENNReal.ofReal (10 * r) ≤ curvatureRadius X.data.S p s

/-! ## The good-fiber interface -/

/-- **Good selected fiber on one row** at potential cutoff `G`, tolerance `ε` and oscillation
constant `Cosc`. (i) `Cl_rprime_A`: every fiber point with potential `≤ G` has, at every scale
`h ≤ 1/10`, an invertible `B` making `B(y - y(x))` a strong `(n-2, ε, h)`-splitting map, and is
scale-normalized `(ε, h)`-static. (ii) `Prop_Slicing_c` with the potential bound: the
quarter-power oscillation of `e^{-f/4}` along the fiber at intrinsic distance `< h/10` from a
point of potential `≤ G` and `r_Rm ≥ h`. -/
def SplitFiberGoodGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (a : Fin k → ℝ) (G ε Cosc : ℝ) : Prop :=
  (∀ x ∈ splitFiber y t a,
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ G →
    ∀ h ∈ Ioc (0 : ℝ) (1 / 10), ∃ B : Matrix (Fin k) (Fin k) ℝ, B.det ≠ 0 ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel t ε h x
        (splittingLinearAction B (poleShiftedCoordinates y t x)) ∧
      IsScaleNormalizedAlmostStatic X.data.S X.kernel t ε h x) ∧
  (∀ x ∈ splitFiber y t a, ∀ x' ∈ splitFiber y t a, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
    h ≤ (curvatureRadius X.data.S x t).toReal →
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ G →
    subsetPathEDist (X.data.S.base.metric t) (splitFiber y t a) x x' <
      ENNReal.ofReal (h / 10) →
    |Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x / 4) -
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x' / 4)| ≤
      Cosc * h ^ (1 / 4 : ℝ))

/-! ## Children -/

/-- **Child (selection of good fibers), dimension `n`.** Bamler III, proof of `Prop_Slicing`
(choice of a regular value `(a, t') ∈ (-1,1)^{n-2} × (-2,-1)`, lines ~6425–6452), the
regular-fiber selector with stopping parameters below a ceiling, `Cl_rprime_A` (line 6774) and
`Prop_Slicing_c`, with `n - 2` coordinates and two-dimensional fibers. For normalized rows
and every schedule of target tolerances `εc m ∈ (0, 1/4]`, there are times `t i`, regular
values `a i` with regular fibers, and for every cutoff `m` an oscillation constant, such that
on late rows the fiber is good at cutoff `m` and tolerance `εc m`.

Why true: in dimension four this is the composite of `TwoSplitTransverseDiskStatement` (or the
attained-area route), `exists_small_stopping_test_projected_bad_tendsto_zero` with the ceiling
`σbar m` fixed by `εc m` through `PassingPointSplittingStaticStatement`, the selector
`exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer`, and the slice-chart
oscillation `SelectedFiberOscillationBound` together with the crude bound at scales above
`h_s` (see the `hosc` step of `selectedFiberFactorTen_of_children`). The measure argument
uses the coarea formula for `n - 2` scalars and the charge covering; neither uses `n = 4`.
The determinant demand is only `det B ≠ 0`, which holds for every `n`. -/
def SplitFiberGoodSelectionStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ εc : ℕ → ℝ, (∀ m, εc m ∈ Ioc (0 : ℝ) (1 / 4)) →
  ∃ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Ioo (-2 : ℝ) (-1)) ∧ (∀ i j, a i j ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ i, RegularSplitFiber (X i) (y i) (t i) (a i)) ∧
    ∀ m : ℕ, ∃ Cosc : ℝ, 0 ≤ Cosc ∧
      ∀ᶠ i in atTop, SplitFiberGoodGen (X i) (y i) (t i) (a i) m (εc m) Cosc

/-- **Child (parabolic rescaling), dimension `n`.** The unit form of the factor-ten entropy
statement implies the form at every scale `r > 0`: rescale the flow, kernel and times by
`r⁻²`, the coordinates by `r⁻¹` (absorbed in `B`), and the intrinsic fiber distance by `r⁻¹`.

Why true: the dimension-four statement is proved (`factorTenEntropyScaleScaling`); the
rescaling is dimension-free and the intrinsic path distance scales like the metric's
distance. -/
def FactorTenEntropyScaleScalingStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  FactorTenEntropyScaleUnitStatementGen.{u} E n → FactorTenEntropyScaleStatementGen.{u} E n

/-- **Child (floor from the factor-ten improvement), dimension `n`.** Bamler III,
`Lem_curv_bound_slice` (line 6981) on good fibers: `Cl_Y_prime_F` (an entropy floor at
fiber points of bounded potential), `Cl_r_pp_point_picking` (with the oscillation of
`SplitFiberGoodGen`) and `Lem_improve_rrm_10` at the picked point. Given
`Lem_improve_rrm_10`, for each entropy budget there is a tolerance schedule `εc` such that
good fibers at that schedule have a positive curvature-radius floor on every potential
sublevel, on late rows.

Why true: the four-dimensional proof `selectedFiberFactorTen_of_children` uses only the
splitting at fiber points (with `det B ≠ 0` for the improvement), the oscillation, the
potential floor `UnitSlicePotentialLowerStatement` (already inside the oscillation here), the
entropy floor `PotentialSublevelEntropyFloorStatement` and the compactness of the fiber, a
closed subset of the compact carrier; the picked point violating `r_Rm ≥ 10 r` contradicts the
improvement. None of this uses `n = 4`. -/
def SplitFiberFloorOfImprovementStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  FactorTenImprovementStatementGen.{u} E n →
  Module.finrank ℝ E = n → 2 ≤ n → ∀ A : ℝ,
  ∃ εc : ℕ → ℝ, (∀ m, εc m ∈ Ioc (0 : ℝ) (1 / 4)) ∧
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ),
  NormalizedSplitRowsGen (n - 2) A X δ y →
  ∀ (t : ℕ → ℝ) (a : ℕ → Fin (n - 2) → ℝ),
    (∀ i, t i ∈ Ioo (-2 : ℝ) (-1)) → (∀ i j, a i j ∈ Ioo (-1 : ℝ) 1) →
    (∀ i, RegularSplitFiber (X i) (y i) (t i) (a i)) →
    (∀ m : ℕ, ∃ Cosc : ℝ, 0 ≤ Cosc ∧
      ∀ᶠ i in atTop, SplitFiberGoodGen (X i) (y i) (t i) (a i) m (εc m) Cosc) →
    ∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x ∈ splitFiber (y i) (t i) (a i),
      kernelPotential (X i).data.S.base.metric (X i).kernel (t i) 0
        (X i).data.basepoint x ≤ F →
      ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (t i)

/-! ## Proved steps -/

/-- **`Lem_improve_rrm_10`, line 7150, at `r = 1`, dimension `n`**, from the centred static
entropy limit: along violating rows the centred entropies at scale `Λ²` converge to `0`. -/
theorem factorTenEntropyScaleUnitGen_of_centredLimit {n : ℕ}
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} E n) :
    FactorTenEntropyScaleUnitStatementGen.{u} E n := by
  intro hdim hn Y η Λ hη hΛ
  by_contra hne
  simp only [not_exists, not_and, not_forall, not_le, exists_prop] at hne
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  set D : ℕ → ℝ := fun i => (i : ℝ) + 1 with hDdef
  set εb : ℕ → ℝ := fun i => 1 / (100 * Λ ^ 2) * (1 / ((i : ℝ) + 1)) with hεbdef
  have hεbpos : ∀ i, 0 < εb i := fun i => by positivity
  have hεbΛ : ∀ i, εb i * Λ ^ 2 ≤ 1 / 100 := by
    intro i
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc εb i * Λ ^ 2 = 1 / 100 * (1 / ((i : ℝ) + 1)) := by
          simp only [hεbdef]; field_simp
      _ ≤ 1 / 100 * 1 := by gcongr
      _ = 1 / 100 := mul_one _
  have hεb100 : ∀ i, εb i ≤ 1 / 100 := fun i =>
    (le_mul_of_one_le_right (hεbpos i).le hΛ2).trans (hεbΛ i)
  have key := fun i : ℕ => hne (D i) (εb i) (by positivity) (hεbpos i) (hεb100 i)
    ((hεbΛ i).trans (by norm_num))
  choose ε hε X y s a p B hB ha hreg hstart htime hsmooth hheat hN hrad hsplit
    hstatic hfib hfloor hlt using key
  have hεb0 : Tendsto εb atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (100 * Λ ^ 2))
    rw [mul_zero] at h
    exact h
  have hδ0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun i => (hε i).1.le) (fun i => (hε i).2) hεb0
  have hD : Tendsto D atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨Lim⟩ := hLim hdim hn (workingAssumptionTwo_of_children hCodim2) Y X y s a p B ε D
    (fun i => (hε i).1) hδ0 (fun i => (hε i).2.trans (hεb100 i)) hD hB ha hreg hstart htime
    hsmooth hheat hN hrad hsplit hstatic hfib hfloor
  have ht := Lim.entropy_converges Λ hΛ
  rw [Lim.entropy_zero Λ hΛ] at ht
  have h0 := le_of_tendsto' ht (fun i => (hlt (Lim.subsequence i)).le)
  linarith

/-- Near-maximal entropy at an arbitrary original point and pole time gives an admissible
radius for the same original solution, in every dimension `n ≥ 1` (as
`exists_picked_original_radius_bound_of_regular_slab_entropy`). -/
theorem exists_picked_original_radius_bound_of_regular_slab_entropy_gen {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 1 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ X : ClosedUnitRicciSource.{u} E,
      ∀ q : X.data.M, ∀ τ R r : ℝ, 0 < R → 0 < r → r < ε * R →
        Icc (τ - R ^ 2) (τ + r ^ 2) ⊆ X.domain.regular →
        τ ≤ X.time → X.kernelStart ≤ τ - R ^ 2 →
        -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel (τ - R ^ 2) τ q →
        ENNReal.ofReal r ≤ curvatureRadius X.data.S q τ := by
  obtain ⟨ε, hε, hbound⟩ := exists_entropy_regularity_on_original_regular_slabs_gen.{u} hdim hn
  refine ⟨min ε 1, lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro X q τ R r hR hr hsmall hreg hτ hstart hN
  let Y : ClosedUnitRicciSource.{u} E :=
    { X with data := { X.data with basepoint := q } }
  have hsmall' : r < ε * R := hsmall.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hrR : r < R := by
    calc
      r < min ε 1 * R := hsmall
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right (min_le_right ε 1) hR.le
      _ = R := one_mul R
  have hsquares : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hr.le hR.le).mpr hrR.le
  have hN' : -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel (τ - R ^ 2) τ q :=
    (neg_le_neg (min_le_left _ _)).trans hN
  have hadm : IsCurvatureRadius X.data.S q τ r := by
    refine ⟨hr, ?_⟩
    intro s _ htime y hy
    have hs : s ∈ Icc (τ - R ^ 2) (τ + r ^ 2) := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp htime
      constructor <;> linarith
    have hm := hbound Y (τ - R ^ 2) (τ + r ^ 2) τ R hR hreg le_rfl
      (by nlinarith [sq_nonneg r]) hτ hstart hN' r ⟨hr, hsmall'⟩ s hs
      (abs_le.mp htime |>.elim (fun h₁ h₂ => ⟨by linarith, by linarith⟩)) y hy
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hm
  exact hadm.le_radius

/-- **`Lem_improve_rrm_10` in dimension `n`** from the entropy-scale statement: near-vanishing
entropy at scale `Λ r` with `10 r < ε₀ Λ r` gives the radius `10 r` by Bamler I's entropy
ε-regularity on the supplied regular slab (as `factorTenImprovement_of_children`). -/
theorem factorTenImprovementGen_of_entropyScale {n : ℕ}
    (hEnt : FactorTenEntropyScaleStatementGen.{u} E n) :
    FactorTenImprovementStatementGen.{u} E n := by
  intro hdim hn Y
  obtain ⟨ε₀, hε₀, _, hbound⟩ :=
    exists_picked_original_radius_bound_of_regular_slab_entropy_gen (E := E) hdim
      (by omega)
  set Λ : ℝ := 10 / ε₀ + 1 with hΛdef
  have hΛ1 : 1 ≤ Λ := by
    have : 0 < 10 / ε₀ := by positivity
    linarith
  obtain ⟨D, εbar, hD, hεbar, hεbar100, hεbarΛ, hchild⟩ := hEnt hdim hn Y ε₀ Λ hε₀ hΛ1
  refine ⟨D, εbar, hD, hεbar, hεbar100, ?_⟩
  intro ε hε X y s a p r B hr hB ha hreg hstart htime hsmooth hheat hN hrad hsplit hstatic
    hfib hfloor
  have hN' := hchild ε hε X y s a p r B hr hB ha hreg hstart htime hsmooth hheat hN hrad
    hsplit hstatic hfib hfloor
  have hΛr : 0 < Λ * r := mul_pos (by linarith) hr
  have hεpos : 0 < ε := hε.1
  have hslab : splittingStart s ε r ≤ s - (Λ * r) ^ 2 := by
    have hεΛ : ε * Λ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hε.2 (sq_nonneg Λ)).trans hεbarΛ
    have hinv : Λ ^ 2 ≤ ε⁻¹ := by
      calc Λ ^ 2 = (ε * Λ ^ 2) * ε⁻¹ := by field_simp
        _ ≤ 1 * ε⁻¹ := by gcongr
        _ = ε⁻¹ := one_mul _
    simp only [splittingStart]
    nlinarith [sq_nonneg r]
  have hsmall : 10 * r < ε₀ * (Λ * r) := by
    have : ε₀ * Λ = 10 + ε₀ := by rw [hΛdef]; field_simp
    nlinarith
  have hreg' : Icc (s - (Λ * r) ^ 2) (s + (10 * r) ^ 2) ⊆ X.domain.regular :=
    (Icc_subset_Icc hslab (by nlinarith)).trans hreg
  exact hbound X p s (Λ * r) (10 * r) hΛr (by positivity) hsmall hreg'
    (by nlinarith [sq_nonneg r]) (hstart.trans hslab) hN'

/-! ## Assembly -/

/-- **The slicing and factor-ten layer in dimension `n` over its three children.**
`Lem_improve_rrm_10` comes from the centred static entropy limit (at `r = 1`), the rescaling
child and entropy ε-regularity; the floor child fixes the tolerance schedule; the selection
child supplies good fibers at that schedule. -/
theorem selectedFiberFloorReductionGen_of_children {n : ℕ}
    (hSel : SplitFiberGoodSelectionStatementGen.{u} E n)
    (hScale : FactorTenEntropyScaleScalingStatementGen.{u} E n)
    (hFloor : SplitFiberFloorOfImprovementStatementGen.{u} E n) :
    SelectedFiberFloorReductionStatementGen.{u} E n := by
  intro hCodim2 hLim hdim hn A X δ y hrows
  have hImp : FactorTenImprovementStatementGen.{u} E n :=
    factorTenImprovementGen_of_entropyScale
      (hScale (factorTenEntropyScaleUnitGen_of_centredLimit hCodim2 hLim))
  obtain ⟨εc, hεc, hfl⟩ := hFloor hImp hdim hn A
  obtain ⟨t, a, ht, ha, hreg, hgood⟩ := hSel hdim hn A X δ y hrows εc hεc
  exact ⟨t, a, fun i => Ioo_subset_Icc_self (ht i), fun i j => Ioo_subset_Icc_self (ha i j),
    hfl X δ y hrows t a ht ha hreg hgood⟩

end RicciFlow.Bamler.Structure
