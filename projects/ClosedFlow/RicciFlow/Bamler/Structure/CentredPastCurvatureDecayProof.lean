/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatDevelopingChartsProof

/-! # Past curvature decay over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7144). `CentredPastCurvatureDecayStatement` (child 1 of
`CentredPastFlatDevelopingChartsProof.lean`) is closed here over two children, split at the
paper's own steps. Units: `r = 1` in the rows, the paper's `r² = 2`, `t₀ = -1`, so the row
window `[zᵢ - 1/8, zᵢ - 1/16]` is the paper's `[-5/4, -9/8] ⊂ (-3/2, -1)`.

* `CentredPastRadiusFloorStatement` (lines 7111–7119 and 7136–7144: the Claim, the complete
  flat fiber and the flat component of `ℛ_{(-3/2, -1)}`): for every `R` there is `ρ > 0` with,
  eventually, `r_Rm ≥ ρ` on the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` at every time of the window;
* `CentredPastFlatUnderFloorStatement` (lines 7102–7106 and 7128–7135: `𝔽`-convergence, smooth
  on `ℛ`, and `Rm ≡ 0` on `ℛ_{(-∞, -1)}` from `Thm_limit_from_strong_splitting`,
  `Prop_eps_reg_codim_2` and `Thm_limit_from_static`): if such a floor holds on `B(pᵢ, R)`
  over the window, then `|∇^m Rm| → 0` there, for every `m`.

The assembly (`centredPastCurvatureDecay_of_children`) takes the identity subsequence: both
children are stated for the full sequence. They are true for it because every hypothesis is
stable under passing to subsequences and the paper's contradiction argument applies to every
subsequence.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, all-`Δ`, fixed-time nullity, FlatCore, `hLim` or
`CentredSplitStaticLimit` (E2″) input is used.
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

/-! ## The children -/

/-- **Child 1: curvature radius floor on the past balls** (`Lem_improve_rrm_10`, the Claim,
TeX lines 7111–7119, and the fiber step, lines 7136–7144). Same hypotheses as
`CentredPastCurvatureDecayStatement`. For every `R` there is `ρ > 0` such that eventually
`r_Rm(x, s) ≥ ρ` for every `x` in the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` and every
`s ∈ [zᵢ - 1/8, zᵢ - 1/16]`.

*Why true.* By contradiction along a subsequence. The rows `𝔽`-converge (lines 7102–7106),
smoothly on `ℛ`; `r_Rm(pᵢ, zᵢ) ≥ 1` gives a regular limit `x∞` of the centres and an
unscathed neighbourhood (the Claim). The splitting maps converge on `ℛ`, the limit fiber
`Σ∞ = y∞⁻¹(0)` through `x∞` is totally geodesic and flat, and the fiber floor
`r_Rm ≥ 1/2` on the intrinsic `Dᵢ`-balls of `Σᵢ`, `Dᵢ → ∞`, makes its component `Σ⁰∞` complete
and surviving over `(-3/2, -1/2)` (lines 7137–7140). With the splitting of `ℛ_{(-∞,-1)}` and
`Rm ≡ 0` there (lines 7130–7135) the component of `ℛ_{(-3/2,-1)}` through `x∞` is the constant
flow on a complete flat `ℝ⁴/Γ` (lines 7141–7144). Its parabolic neighbourhoods about the
window times have radius bounded below, the convergence is smooth on compacta of it, and the
open–closed argument puts `B(pᵢ, R) × [zᵢ - 1/8, zᵢ - 1/16]` eventually in the image of a
compact part of it, so `r_Rm` is bounded below there.

*Strictly smaller.* It gives no curvature decay, only a positive floor. -/
def CentredPastRadiusFloorStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ R : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8) ((z i).time - 1 / 16),
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x s

/-- **Child 2: flatness under a curvature radius floor** (`Lem_improve_rrm_10`, TeX lines
7102–7106 and 7128–7135). Same hypotheses as `CentredPastCurvatureDecayStatement`. If, for
some `R` and `ρ > 0`, eventually `r_Rm ≥ ρ` on the time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` at every
time of the window `[zᵢ - 1/8, zᵢ - 1/16]`, then for every `m` and `ε > 0`, eventually
`|∇^m Rm| ≤ ε` on that ball at every time of the window.

*Why true.* By contradiction along a subsequence, with points `(xᵢ, sᵢ)` of the region where
`|∇^m Rm| > ε`. The rows `𝔽`-converge, smoothly on `ℛ` (lines 7102–7106, `Cor_RRstar_RR`).
The floor bounds `|Rm| ≤ ρ⁻²` along the worldline of `xᵢ` over `[zᵢ - 1/8, sᵢ]` and about
`(xᵢ, sᵢ)`, and `d_{zᵢ - 1/8}(pᵢ, xᵢ) < R` with `r_Rm(pᵢ, zᵢ) ≥ 1`; so the conjugate heat
kernels based at `(xᵢ, sᵢ)` stay at bounded `W₁`-distance from those based at the centres, and
`(xᵢ, sᵢ)` converges within the correspondence to a point of `ℛ` before the time of `x∞`
(`SYNConvParabNbhd`). The splitting maps converge on `ℛ` (line 7128),
`Thm_limit_from_strong_splitting` with `Prop_eps_reg_codim_2` splits off `ℝ²` (lines
7130–7132), `Thm_limit_from_static` (with `WA(2)` and the scale-normalized staticity) gives
`Ric ≡ 0` on `ℛ_{(-∞,-1)}`, and the remaining `2`-dimensional factor has `Rm = K g` with
`K = scal / 2 = 0`, so `Rm ≡ 0` there (lines 7133–7135). Smooth convergence at the limit point
gives `|∇^m Rm|(xᵢ, sᵢ) → 0`, a contradiction.

*Strictly smaller.* The floor on the region is an extra input: no completeness of the limit
fiber, no fiber floor argument and no open–closed capture of the balls is needed. -/
def CentredPastFlatUnderFloorStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ R ρ : ℝ, 0 < ρ →
    (∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8) ((z i).time - 1 / 16),
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x s) →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8) ((z i).time - 1 / 16),
        curvDerivNorm m ((X i).data.S.base.metric s) x ≤ ε

/-! ## The assembly -/

/-- **`CentredPastCurvatureDecayStatement` over its two children**, along the identity
subsequence. For `R`, child 1 gives the floor `ρ`; child 2 at `(R, ρ)` gives the decay. -/
theorem centredPastCurvatureDecay_of_children
    (hfloor : CentredPastRadiusFloorStatement.{u} E)
    (hflat : CentredPastFlatUnderFloorStatement.{u} E) :
    CentredPastCurvatureDecayStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfib
  refine ⟨id, strictMono_id, ?_⟩
  intro R m ε hε
  obtain ⟨ρ, hρ, hfl⟩ := hfloor hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks
    hkt hy hyh hN hrad hsplit hstat hfib R
  exact hflat hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfib R ρ hρ hfl m ε hε

end RicciFlow.Bamler.Structure
