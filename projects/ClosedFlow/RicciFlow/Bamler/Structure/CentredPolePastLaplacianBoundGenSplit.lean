/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastPoleValueGenSplit
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import RicciFlow.Geometry.Operator.Hessian.GramAdjugateCoefficient

/-! # The pole Laplacian bound in dimension `n` (child A2d-bound), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(TeX line 6454), the bound `|y⃗ᵢ| ≤ C` on `P(xᵢ, 0; 1)` (TeX line 6512, via Bamler HK
`HKCorPnbhdinPstar`), and its use in the proof of `Lem_improve_rrm_10` (TeX line 7129). Job J104.

Target: `CentredPolePastLaplacianBoundStatementGen` (`CentredPastPoleValueGenSplit.lean:79`,
job J96). It is closed here (`centredPolePastLaplacianBoundGen_of_children`) over two named
children, one per proof step, with the third step proved:

* (L1) `CentredPoleCylinderSupBoundStatementGen`: the centred coordinates are bounded on the
  parabolic cylinder `B_{g(sᵢ)}(pᵢ, 1/2) × [sᵢ - 1/4, sᵢ]` (row level; TeX 6454 + 6512). Open.
* (L2) `PoleInteriorHessianEstimateStatement`: the interior Hessian estimate for heat
  solutions under `r_Rm(p, s) ≥ 1` (generic, no row, no splitting map). Open.
* (L3) `abs_sliceLaplacian_le_sqrt_finrank_mul_hessNorm`: `|Δu| ≤ √n |∇²u|`. Proved.

The constant of the target is `√n · C₀ · K`, with `K` from (L1) and `C₀` from (L2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (L3) The trace inequality -/

/-- **(L3) `|Δ_{g(t)} f| ≤ √n |∇²_{g(t)} f|`** for a smooth function on a closed unit Ricci
source, `n = dim E` (Cauchy–Schwarz on the trace; any dimension, including `0`). At `n = 4`
this is `abs_laplacian_le_two_hessNorm` (`ClosedRowWeightedPushforwardCore.lean:35`). -/
theorem abs_sliceLaplacian_le_sqrt_finrank_mul_hessNorm (X : ClosedUnitRicciSource.{u} E)
    (t : ℝ) {f : X.data.M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : X.data.M) :
    |sliceLaplacian X.data.S.base.metric t f x| ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) * hessNorm (X.data.S.base.metric t) f x := by
  have h := laplacian_sq_le_dim_mul_normSq_hessTensorAt (X.data.S.base.metric t) hf x
  have h2 := Real.abs_le_sqrt h
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h2
  exact h2

/-! ## (L1) The sup bound on the pole cylinder -/

/-- **(L1) The centred coordinates are bounded on the pole cylinder** (TeX lines 6454, 6512).
Same row premises as `CentredPolePastLaplacianBoundStatementGen`. For `Y = B (y - y(pᵢ, sᵢ))`,
one constant bounds `|Yⱼ(t, x)|` for `t ∈ [sᵢ - 1/4, sᵢ]` and `d_{g(sᵢ)}(pᵢ, x) < 1/2`,
eventually.

*Why true.* `Y` is a strong `(n-2, δᵢ, 1)`-splitting map at `(pᵢ, sᵢ)` (field `split`) and
`N(pᵢ, sᵢ; δᵢ⁻¹) ≥ -A`; `Lem_splitting_map_HE_control_beyond` (TeX 6454) bounds `|Y|` by
`C(A)` on `P*(pᵢ, sᵢ; 1)` once `δᵢ ≤ ε̄(A)` (eventually, `δᵢ → 0`), using `Y(pᵢ, sᵢ) = 0`.
`r_Rm(pᵢ, sᵢ) ≥ 1` (field `centre_radius`) and `HKCorPnbhdinPstar` put
`P(pᵢ, sᵢ; 1) = B(pᵢ, sᵢ, 1) × [sᵢ - 1, sᵢ + 1]` inside `P*` (TeX 6512: "`|y⃗ᵢ| ≤ C` on
`P(xᵢ, 0; 1)`"); our cylinder is a subset. The fiber floor is not used.

*`n = 4` counterpart.* None as a separate Prop; the `n = 4` bound
`CentredPolePastLaplacianBoundStatement` (`CentredFlatCoreGramPoleProof.lean:256`) is open with
no producer. The HE-control lemma is not in Lean. *Size.* 300+ (HE control and P*-containment);
split first. -/
def CentredPoleCylinderSupBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∀ j : Fin (n - 2), ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Icc (s i - 1 / 4) (s i),
      ∀ x : (X i).data.M,
        riemannianEDistOf ((X i).data.S.base.metric (s i)) (p i) x < ENNReal.ofReal (1 / 2) →
        |splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)) j t x| ≤ C

/-! ## (L2) The interior Hessian estimate -/

/-- **(L2) Interior Hessian estimate for heat solutions under `r_Rm ≥ 1`** (generic; the
"interior parabolic estimates" of TeX line 7129, cf. the n = 4 docstring at
`CentredFlatCoreGramPoleProof.lean:249`). One constant `C₀` (depending on `E`, i.e. on `n`, only)
such that: on a closed unit Ricci source with `[s - 1, s]` regular and `r_Rm(p, s) ≥ 1`, a
smooth solution of `∂ₜ u = Δ_{g(t)} u` on `[s - 1/4, s]` with `|u| ≤ K` on
`B_{g(s)}(p, 1/2) × [s - 1/4, s]` has `|∇²_{g(t)} u|(p) ≤ C₀ K` for `t ∈ [s - 1/16, s]`.

*Why true.* `r_Rm(p, s) ≥ 1` gives `|Rm| ≤ 1` on `B_{g(s)}(p, 1) × [s - 1, s]` (the window lies
in the domain since it is regular). Shi's local estimates bound `|∇Rm|` on
`B_{g(s)}(p, 3/4) × [s - 1/2, s]`, and `|Ric| ≤ n - 1` makes all `g(t)`, `t ∈ [s - 1/4, s]`,
uniformly equivalent to `g(s)` there. For `t ∈ [s - 1/16, s]` the backward cylinder
`B_{g(s)}(p, 1/2) × [s - 1/4, t]` has length `≥ 3/16`, so the standard interior (Bernstein or
Schauder in pulled-back exponential coordinates) estimates give `|∇² u|(p, t) ≤ C(n) K`. Top-time
estimates are backward only, so `t = s` is allowed. If `K < 0` the premise fails at `(p, s)`.

*`n = 4` counterpart.* No interior estimate for heat solutions found in Lean. Shi's local
curvature estimates exist in the foundation (`Geometry/Flow/RicciFlow/Estimates/Shi/`, e.g.
`LocalAllOrdersScaled`). *Size.* Several hundred lines (Bernstein cutoff on a manifold);
split first. -/
def PoleInteriorHessianEstimateStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∃ C₀ : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (p : X.data.M)
    (u : ℝ → X.data.M → ℝ) (K : ℝ),
    Icc (s - 1) s ⊆ X.domain.regular →
    ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p s →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (s - 1 / 4) s ×ˢ univ) →
    (∀ t ∈ Icc (s - 1 / 4) s, ∀ x, HasDerivWithinAt (fun t' => u t' x)
      (sliceLaplacian X.data.S.base.metric t (u t) x) (Icc (s - 1 / 4) s) t) →
    (∀ t ∈ Icc (s - 1 / 4) s, ∀ x : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) p x < ENNReal.ofReal (1 / 2) →
      |u t x| ≤ K) →
    ∀ t ∈ Icc (s - 1 / 16) s, hessNorm (X.data.S.base.metric t) (u t) p ≤ C₀ * K

/-! ## The bound over (L1) and (L2) -/

/-- **`CentredPolePastLaplacianBoundStatementGen` over (L1) and (L2)**, with (L3) proved. The
centred coordinates are smooth heat solutions on `[sᵢ - δᵢ⁻¹, sᵢ + 1] ⊇ [sᵢ - 1/4, sᵢ]`,
`[sᵢ - 1, sᵢ]` is regular and `r_Rm(pᵢ, sᵢ) ≥ 1`; (L1) gives `K`, (L2) gives
`|∇² Yⱼ|(pᵢ, t) ≤ C₀ K`, and (L3) gives `|ΔYⱼ|(pᵢ, t) ≤ √n C₀ K`. -/
theorem centredPolePastLaplacianBoundGen_of_children {n : ℕ}
    (hsup : CentredPoleCylinderSupBoundStatementGen.{u} E n)
    (hint : PoleInteriorHessianEstimateStatement.{u} E) :
    CentredPolePastLaplacianBoundStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows j
  obtain ⟨C₀, hC₀⟩ := hint
  obtain ⟨K, hK⟩ := hsup hdim hn hWA A X y s p B δ D hrows j
  refine ⟨Real.sqrt (n : ℝ) * (C₀ * K), ?_⟩
  filter_upwards [hK] with i hKi
  intro t ht
  have hT := splittingStart_le_sub_hundred (T := s i) (hrows.tol_pos i) (hrows.tol_le i)
  have hsub : Icc (s i - 1 / 4) (s i) ⊆ Icc (splittingStart (s i) (δ i) 1) (s i + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨hsm, hheat⟩ := poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (s i) (δ i) 1) (s i + 1)) (y i) (B i) (s i) (p i)
    (hrows.smooth i) (hrows.heat i)
  have hreg : Icc (s i - 1) (s i) ⊆ (X i).domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hrows.regular i)
  have hH := hC₀ (X i) (s i) (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)) j) K hreg
    (hrows.centre_radius i) ((hsm j).mono (prod_mono hsub subset_rfl))
    (fun t' ht' x => (hheat j t' (hsub ht') x).mono hsub) hKi t ht
  have htJ : t ∈ Icc (splittingStart (s i) (δ i) 1) (s i + 1) :=
    hsub ⟨by linarith [ht.1], ht.2⟩
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)) j t) :=
    (hsm j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨htJ, mem_univ x⟩)
  have hL := abs_sliceLaplacian_le_sqrt_finrank_mul_hessNorm (X i) t hf (p i)
  rw [hdim] at hL
  exact hL.trans (mul_le_mul_of_nonneg_left hH (Real.sqrt_nonneg _))

end RicciFlow.Bamler.Structure
