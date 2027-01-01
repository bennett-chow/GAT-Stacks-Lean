/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedThree

/-! # The `Δ = 3` cone contradiction `Prop171StaticConeStepThreeStatement`, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_reg_codim_4`
(lines 6011–6044). The frozen `Prop171StaticConeStepThreeStatement`
(`Prop171OtherDimensionsStagedThree.lean`) is proved here over three named children:

* `OrientedNormalizedRowsThreeStatement` (normalization and orientation double cover);
* `ConeLinkThreeAreaBoundStatement` (Gaussian mass of the cone limit bounds the link area);
* `Prop171StepThreeAssemblyStatement` (the cone contradiction proper).

Proved here:

* `unitSplitStaticRadiusBound_two_of_workingAssumption`: the case `n = 2`, from the static
  branch of the working assumption at `Δ = 3` (there `k = n + 1 - 3 = 0`, so the split
  condition holds by `isStronglySplit_of_nonpos`);
* `prop171StaticConeStepThree_of_children`: the parent. For `n ≥ 3` the selfsimilarity is
  removed by `unitSplitStaticRadiusBound_of_selfsimilarGen` at `k = n - 3`.

Only the working assumption at `Δ = 3` and the diagonal cone premise `(n - 3, 2, 3)` are
used; the other premises of the frozen statement are not consumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Open children -/

/-- **Child (normalization with orientation), `k = n - 3`.** `RF-30-arxiv-2.tex` lines
6016–6024 ("passing to the orientation double cover"; `Prop_NN_almost_constant_selfsimilar`)
and line 7302 ("without loss of generality `r = 1`, `t₀ = 0`"). Counterexample rows of the
unit selfsimilar bound with `n - 3` coordinates, tolerances tending to zero, give oriented
normalized rows with budget `A + 1` and radius below the new tolerance.

*Route.* Per row: the regular-pole shift `exists_regular_pole_split_rowGen` and the
selfsimilar-scale step `exists_normalized_row_of_regularGen` (`Prop173NormalizationGen.lean`,
private, already `k`-generic; copy them), with the orientation cover inserted between them:
if the shifted row is not orientable, replace it by
`ClosedUnitRicciSource.coverOnRegularSlab` along `tangentOrientationProjection hdim`
(as in `exists_oriented_regular_covered_counterexample`, `RegularOrientedCoverRows.lean`,
all dimension-generic), transferring the tests by `IsStronglySplit.localPullback`,
`IsAlmostStatic.localPullback`, the radius by `coverOnRegularSlab_radius` and the budget by
`entropy_le_coverOnRegularSlab`. The rescaling keeps the carrier, so it keeps the orientation.

*Truth check.* Each step is an existing proved argument; the cover is a local isometry, so
radius and tests are unchanged and the entropy does not decrease. Estimate ~380 lines
(~300 copied). -/
def OrientedNormalizedRowsThreeStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (A : ℝ)
    (Z : ℕ → UnitSplitStaticSelfsimilarCounterexampleGen.{u} (EuclideanSpace ℝ (Fin n))
      (n - 3) A),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∃ (X : ℕ → ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n))) (δ : ℕ → ℝ)
      (y : ∀ i, Fin (n - 3) → ℝ → (X i).data.M → ℝ),
      NormalizedSplitRowsGen (n - 3) (A + 1) X δ y ∧
      (∀ i, (X i).radius < ENNReal.ofReal (δ i)) ∧
      ∀ i, Nonempty (ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (X i).data.M n)

/-- **Child (cone-link area bound), link dimension `2`, `k = n - 3`.** `RF-30-arxiv-2.tex`
lines 6038–6043 (`vol N = e^{W∞} vol S²`; only `≤` is needed). For a cone limit of rows at
slices inside the kernel slabs, `vol(N, g^N) ≤ 4π e^{W∞}`.

*Route.* Two halves (~180 lines each). (a) Mass `≤ 1`: the row conjugate measures are
sub-probability, so every compact test `0 ≤ h ≤ 1` has limit integral `≤ 1`
(`S.tests`); on the σ-compact open set `cone '' {r > 0}` this gives mass `≤ 1`
(`measure_univ_le_of_tendsto_compact_tests`, `Prop17ConeTestMass.lean`); `S.cone_measure`
(the cone is `ContinuousOn` the open set `{r > 0}`, so the pushforward is genuine) moves it to
the Gaussian cone measure. (b) Gaussian integral: by Tonelli the cone measure has total
mass `vol(N) e^{-W} (4πτ)^{-n/2} (4πτ)^{(n-3)/2} · 2√π τ^{3/2} = vol(N) e^{-W} / (4π)`
(the `ℝ^{n-3}` factor as in `lintegral_exp_neg_div_sq_norm_euclidean`, the radial factor as
in `Prop17LinkGaussianMass`).

*Truth check.* Flat `ℝⁿ` (`N = S²`, `W = 0`) gives equality `4π = 4π`. Estimate ~360 lines. -/
def ConeLinkThreeAreaBoundStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (X : ℕ → ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)))
    (y : ∀ i, Fin (n - 3) → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ)
    (S : SplitConeLimitGen n (n - 3) 2 X y t),
    (∀ i, (X i).kernelStart ≤ t i ∧ t i < (X i).time) →
    riemannianVolumeMeasure (𝓡 2) S.Link S.linkMetric univ ≤
      ENNReal.ofReal (Real.exp S.entropy * (4 * Real.pi))

/-- **Child (the cone contradiction), `k = n - 3`.** `RF-30-arxiv-2.tex` lines 6029–6043.
Given the two children above, the working assumption at `Δ = 3` and the diagonal cone
premise `(n - 3, 2, 3)`, the unit selfsimilar bound with `n - 3` coordinates holds for every
budget.

*Route (~120 lines).* By contradiction:
`exists_splitStaticSelfsimilar_counterexample_sequenceGen`; oriented normalized rows from
`OrientedNormalizedRowsThreeStatement`; `NormalizedSplitRowsGen.toSplitStaticRows`;
slices `t i = -1`; the cone limit `S` from the premise (`2 + (n - 3) = n - 1`,
`(n - 3) + 3 = n`); `NormalizedSplitRowsGen.exists_entropy_gap` with `negativeEntropyGapGen`
gives `W∞ ≤ -ε < 0`; the link with `S.link_orientation` is a `ClosedOrientedManifold 2` of
unit curvature; `ConeLinkThreeAreaBoundStatement` and
`not_negative_entropy_area_le_of_orientable_unit_link` give `False`.

*Truth check.* Every input is a proved theorem or one of the two children; at `n = 3`
there are no split coordinates and the cone is a flat 3-cone over `N²`. -/
def Prop171StepThreeAssemblyStatement : Prop :=
  OrientedNormalizedRowsThreeStatement.{u} → ConeLinkThreeAreaBoundStatement.{u} →
  ∀ n : ℕ, 3 ≤ n →
    WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 3 →
    SplitConeLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n (n - 3) 2 3 →
    ∀ A : ℝ, UnitSplitStaticSelfsimilarRadiusBoundGen.{u} (EuclideanSpace ℝ (Fin n)) (n - 3) A

/-! ## The case `n = 2` -/

/-- **`n = 2`.** The static branch of the working assumption at `Δ = 3` has
`k = 2 + 1 - 3 = 0` split coordinates, which hold unconditionally. -/
theorem unitSplitStaticRadiusBound_two_of_workingAssumption
    (hW : WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin 2)) 3) (A : ℝ) :
    UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin 2)) (((2 : ℕ) : ℤ) - 3) A := by
  obtain ⟨ε₀, hε₀, hbound⟩ := hW A
  refine ⟨ε₀, hε₀, fun η hη X hstart hN _ hstatic => ?_⟩
  have hN' : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1 ^ 2) X.time
      X.data.basepoint := by
    rw [one_pow]
    exact hN
  have hstatic' := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mpr hstatic
  have hk : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℤ) + 1 - ((3 : ℕ) : ℤ) ≤ 0 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have h := hbound η hη X 1 one_pos hstart hstatic.time_domain hN'
    (Or.inr ⟨hstatic', isStronglySplit_of_nonpos _ _ _ _ _ _ hk⟩)
  rwa [mul_one] at h

/-! ## The parent -/

/-- **`Prop171StaticConeStepThreeStatement` over its children.** `n = 2` from the working
assumption; `n ≥ 3` from the assembly child and the selfsimilarity removal
`unitSplitStaticRadiusBound_of_selfsimilarGen` at `k = n - 3` (budget `A + 1`). -/
theorem prop171StaticConeStepThree_of_children
    (hNorm : OrientedNormalizedRowsThreeStatement.{u})
    (hArea : ConeLinkThreeAreaBoundStatement.{u})
    (hAsm : Prop171StepThreeAssemblyStatement.{u}) :
    Prop171StaticConeStepThreeStatement.{u} := by
  intro n hn _ _ hW3 _ _ _ _ _ hCone A
  rcases Nat.lt_or_ge n 3 with hlt | h3
  · obtain rfl : n = 2 := by omega
    exact unitSplitStaticRadiusBound_two_of_workingAssumption hW3 A
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
    have hk : (((n - 3 : ℕ)) : ℤ) = (n : ℤ) - 3 := by omega
    rw [← hk]
    exact unitSplitStaticRadiusBound_of_selfsimilarGen (hAsm hNorm hArea n h3 hW3 hCone (A + 1))

end RicciFlow.Bamler.Structure
