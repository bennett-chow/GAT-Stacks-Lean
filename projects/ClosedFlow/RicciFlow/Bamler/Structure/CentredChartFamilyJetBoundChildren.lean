/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren

/-! # Child (a2), uniform jet bounds of the chart coordinates, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(lines 6454–6488) and its use in the proof of `Lem_improve_rrm_10` (line 7129: "the maps
`y_i` are locally uniformly bounded on `P^*`-parabolic neighborhoods … due to
`Lem_conv_P_star` … local smooth convergence"); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
`Thm_smooth_convergence` (Theorem 9.31).

`centredChartFamilyJetBound_of_children` proves the frozen
`CentredChartFamilyJetBoundStatement` (`CentredLimitSpaceTimeChartFamilyChildren.lean`) over:

* (a2-i) `CentredChartFamilyCoordSupStatement`: the `C⁰` bound of the normalized coordinates
  read along the glued maps on compact subsets of `ℛ*` (HE control plus `P^*`-distances);
* (a2-ii) `DriftParabolicJetFromSupStatement d` (**generic**, Euclidean): interior estimates for
  `∂_s f = A^{kl} ∂_k ∂_l f + b^k ∂_k f` in `ℝ^d × ℝ`, with coefficients eventually uniformly
  bounded in every `C^r` and uniformly elliptic on compacta: a locally uniform `C⁰` bound gives
  locally uniform bounds on every jet;
* (a2-iii) `CentredChartFamilyCoordPDEStatement`: in the moving chart
  `(x₁, s) ↦ Dg.map i (c(ch⁻¹ x₁, s))` the coordinates solve such an equation
  (`DriftParabolicFamily`), on open sets exhausting `ch.target × (a, b)`.

Proved here: the smoothness of the chart coordinates on the exhausting sets (from the proved
child (a1), `centredChartFamilyCoordSmooth`), the transfer of the `C⁰` bound from compacta of
`ℛ*` to compacta of `ch.target × (a, b)` (chart points lie in `ℛ*` only through
`mem_limitRowStar_of_regularStar` with `limitRowRegularStar`), and the assembly.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`LimitRowWindowNashTransfer`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity, `prop161_frontier`, `cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, 15.80 Gen
file, `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a
binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The generic parabolic child -/

/-- **A drift parabolic family on `U ⊆ ℝ^d × ℝ`** (time last). Open sets `W i ⊆ U` exhausting
the compacta of `U`; coefficients `A i k l`, `b i k` smooth on `W i`; on `W i` the function
`f i` solves `∂_s f = ∑ A^{kl} ∂_k ∂_l f + ∑ b^k ∂_k f`; on every compact subset of `U` the
coefficients are eventually bounded in every `C^r` and `A` is eventually uniformly elliptic. -/
structure DriftParabolicFamily {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (W : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (Ac : ℕ → Fin d → Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (bc : ℕ → Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop where
  isOpen : ∀ i, IsOpen (W i)
  subset : ∀ i, W i ⊆ U
  exhausts : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ i in atTop, K ⊆ W i
  smooth_A : ∀ i k l, ContDiffOn ℝ ∞ (Ac i k l) (W i)
  smooth_b : ∀ i k, ContDiffOn ℝ ∞ (bc i k) (W i)
  eqn : ∀ i, ∀ x ∈ W i, fderiv ℝ (f i) x (0, 1) =
    ∑ k, ∑ l, Ac i k l x * iteratedFDeriv ℝ 2 (f i) x
      ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
    ∑ k, bc i k x * fderiv ℝ (f i) x (EuclideanSpace.single k (1 : ℝ), 0)
  bound : ∀ K, IsCompact K → K ⊆ U → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    (∀ k l, ‖iteratedFDeriv ℝ r (Ac i k l) x‖ ≤ C) ∧ ∀ k, ‖iteratedFDeriv ℝ r (bc i k) x‖ ≤ C
  elliptic : ∀ K, IsCompact K → K ⊆ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ ξ : Fin d → ℝ, lam * ∑ k, ξ k ^ 2 ≤ ∑ k, ∑ l, Ac i k l x * ξ k * ξ l

/-- **Child (a2-ii), generic: interior jet bounds from a `C⁰` bound for drift parabolic
equations.** If `f i` solves a `DriftParabolicFamily` on the open `U ⊆ ℝ^d × ℝ`, is smooth on
`W i`, and is eventually uniformly bounded on every compact subset of `U`, then every jet of
`f i` is eventually uniformly bounded on every compact subset of `U`.

*Source.* Classical interior parabolic estimates (e.g. Lieberman, *Second order parabolic
differential equations*, Thm 4.9 and the bootstrap of §4.4; Krylov's Hölder-space lectures),
the "standard local derivative estimates" behind Bamler III line 7129 (`Lem_conv_P_star`).

*Route.* For `K ⊆ U` compact take `ρ > 0` with the closed `ρ`-neighbourhood `K'` of `K`
inside `U`; eventually `K' ⊆ W i`. On the backward cylinders `B_ρ(z₀) × (s₀ - ρ², s₀]`,
`(z₀, s₀) ∈ K`, the Krylov–Safonov Hölder bound and interior Schauder estimates bound
`‖f‖_{C^{2+α}}` by `sup_{K'} |f|`, the constants depending only on `d`, `ρ`, `λ` and the
`C^α` bounds of the coefficients; differentiating the equation (spatial derivatives solve the
same equation with a source made of lower jets; time derivatives are read off the equation)
bootstraps to every order. Size: beyond 400 lines in Lean; the existing proved
`euclideanParabolicInterior` (Moser plus coefficient cylinders, no drift, `L^p` input) is the
template; next split: (α) Moser/maximum principle `C⁰` on cylinders is given here, (β) the
cylinder energy bootstrap of `EuclideanCoefficientCylinderStatement` with a drift term.

*Refute verdict.* Not vacuous: `A = δ`, `b = 0`, `f = 0`. No junk: `iteratedFDeriv` is read at
points of `K ⊆ W i` (eventually), `W i` open and `f i` smooth there, so it is the genuine jet.
Quantifiers: `C` depends on `K`, `r` and the data, not on `i` or `x`; the `C⁰` hypothesis is
on every compact subset of the open `U` (backward cylinders around `K` are needed, and an open
`U` provides them). `A` need not be symmetric (only its symmetric part enters). -/
def DriftParabolicJetFromSupStatement (d : ℕ) : Prop :=
  ∀ (U : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (W : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (Ac : ℕ → Fin d → Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (bc : ℕ → Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ),
    IsOpen U → DriftParabolicFamily U W Ac bc f → (∀ i, ContDiffOn ℝ ∞ (f i) (W i)) →
    (∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, |f i x| ≤ C) →
    ∀ K, IsCompact K → K ⊆ U → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (f i) x‖ ≤ C

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two setting children -/

variable (E) in
/-- **Child (a2-i): the `C⁰` bound of the normalized coordinates on compacta of `ℛ*`**
(Bamler III, `Lem_splitting_map_HE_control_beyond`, lines 6454–6488, used at line 7129). For
the centred rows and any glued maps `Dg` of Theorem 9.31 along the whole sequence on the
window `(-1, 0)`, on every compact `S ⊆ ℛ*` the coordinates
`Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_j(Tᵢ + t(x), Dg.map i x)` are eventually bounded uniformly in `i`.

*Route.* `x ∈ S` has `t(x) ∈ (-1, 0)`, so the row time `zᵢ + 1/2 + t(x)` lies in
`(zᵢ - 1/2, zᵢ + 1/2)`, inside the smooth heat window `[zᵢ - δᵢ⁻¹, zᵢ + 1]` of `yᵢ`. Along the
whole sequence the row points `(Dg.map i x, Tᵢ + t(x))` converge within `C` to `x`, locally
uniformly on `S` (`Dg.point_tendsto`, Theorem 9.31(c), with the uniform convergence of the
kernels `Dg.kernel_pairs`, `Dg.density_tendsto`), so their conjugate kernels at a fixed earlier
time stay at bounded `W₁`-distance from those of the base point `(pᵢ, zᵢ)` (Bamler I,
`HKCorPnbhdinPstar`): `S` is eventually in `P^*(pᵢ, zᵢ; r')` for one `r'`. With
`-A ≤ 𝒩_{pᵢ,zᵢ}(δᵢ⁻¹)` (`CentredPastRows.entropy`), the strong splitting field
(`CentredPastRows.split`) and the heat equation on the window (`CentredPastRows.heat`), the
lemma gives `|Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))| ≤ C(A) r'` there once `δᵢ ≤ ε̄(r')`, i.e. eventually.
Size: beyond 400 lines (HE control needs `Prop_inheriting_bounds`, `Prop_int_ealphaf` and the
`P^*` comparison); next split: (α) the uniform `P^*`-radius of `S` along the sequence,
(β) `Lem_splitting_map_HE_control_beyond` for closed Ricci flows.

*Refute verdict.* Not vacuous (flat static rows, identity maps, linear `y`). Junk: before
`S ⊆ Dg.domain i` the value `Dg.map i x` is arbitrary, but the bound is only claimed
eventually, and `yᵢ` is a real function on all of `M` at every time. Subsequence: whole
sequence, through `Dg.point_tendsto` (whole sequence) and not the centre convergence along
`κ`. Quantifiers: `Cb` depends on `j`, `S` and the data, not on `i` or `x`. -/
def CentredChartFamilyCoordSupStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (j : Fin 2) (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat →
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ S,
      |centredPoleCoords B y (fun i => (z i).time) p (φ i) j
        ((h.limitRow Y hent (φ i)).T + (x.time : ℝ)) (Dg.map i x)| ≤ Cb

variable (E) in
/-- **Child (a2-iii): the chart coordinates solve a drift parabolic equation** (Bamler II
Theorem 9.31; `CentredPastRows.heat`). In the setting of child (a2), for every chart `ch` of
`c.Carrier` there are open sets `W i ⊆ ch.target × (a, b)`, with `c(ch⁻¹ x₁, π s) ∈ U_i` on
`W i`, exhausting the compacta of `ch.target × (a, b)`, and coefficients making
`(x₁, s) ↦ Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_j(Tᵢ + s, Dg.map i (c(ch⁻¹ x₁, π s)))` a
`DriftParabolicFamily`.

*Route.* Put `Ψ(s, x₁) = Dg.map i (c(ch⁻¹ x₁, s))` (`= lrstRead (Dg.map i) _ c ch (s, x₁)`,
smooth by `Dg.joint_smooth`; `π s = s` on `(a, b)`), `G_i` its pulled back metric
`lrstRowMetricCoord` and `W i` the open set of points of `U_i`-preimage where `G_i` is
positive definite (eventually all of a compact set: `G_i → c.metric` uniformly,
`Dg.joint_metric`, and `Dg.exhausts` on the compact image in `ℛ*`). There `Ψ(s, ·)` is a local
diffeomorphism (`c.dim = dim E`, `Dg.dim_eq`), and `∂_s f = (∂_t y)(Ψ) + dy(∂_s Ψ)
= Δ_{g(T+s)} y (Ψ) + ∂_{x₁} f · X` with `X = G^{-1} lrstTimeCoord`: `A = G^{-1}`,
`b^k = -G^{ab} Γ^k_{ab} + X^k` (`sliceChartLaplacianFormula`). The heat equation holds as a
two-sided derivative since `Tᵢ + s ∈ (zᵢ - 1/2, zᵢ + 1/2)` is interior to the window of
`CentredPastRows.heat`. `G_i → c.metric`, `lrstTimeCoord → 0` in `C^∞` on compacta give the
`C^r` bounds of `G^{-1}`, `Γ`, `X` and the ellipticity `A ≥ Λ⁻¹`. Size: 250–400 lines (chain
rule through `lrstRead`, the inverse metric and the coordinate Laplacian).

*Refute verdict.* Not vacuous (flat static rows, identity maps, linear `y`: `A = δ`, `b = 0`).
No junk: `W i` lies in the domain where all reads are genuine and `π s = s`. Quantifiers: one
family `(W, A, b)` for each `ch`, `j`; bounds and ellipticity eventually on each compact,
along the whole sequence (convergences of `Dg` are along the whole sequence). -/
def CentredChartFamilyCoordPDEStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.limitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∃ (W : ℕ → Set (EuclideanSpace ℝ (Fin c.dim) × ℝ))
      (Ac : ℕ → Fin c.dim → Fin c.dim → EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ)
      (bc : ℕ → Fin c.dim → EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ),
      (∀ i, ∀ x ∈ W i, stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i) ∧
      DriftParabolicFamily (ch.target ×ˢ Ioo a b) W Ac bc
        (fun i (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
          centredPoleCoords B y (fun i => (z i).time) p (φ i) j
            ((h.limitRow Y hent (φ i)).T + x.2)
            (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))

/-! ## The assembly -/

/-- **Child (a2) over (a2-i), (a2-ii), (a2-iii).** One family `(W, A, b)` from (a2-iii); the
coordinates are smooth on `W i` by the proved child (a1) composed with `ch⁻¹ × id`; the `C⁰`
bound on a compact `K' ⊆ ch.target × (a, b)` is (a2-i) on the compact image
`c(ch⁻¹ × π)(K') ⊆ ℛ*` (through `limitRowRegularStar`), whose time coordinate is `s`. -/
theorem centredChartFamilyJetBound_of_children
    (hsup : CentredChartFamilyCoordSupStatement.{u} E)
    (hpde : CentredChartFamilyCoordPDEStatement.{u} E)
    (hgen : ∀ d : ℕ, DriftParabolicJetFromSupStatement d) :
    CentredChartFamilyJetBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hS hI hIn hcompat Dg c a b hab
    hsub hwin j ch hch K hK hKsub r
  obtain ⟨W, Ac, bc, hWdom, hP⟩ := hpde hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hS
    hI hIn hcompat Dg c a b hab hsub hwin j ch hch
  refine hgen c.dim (ch.target ×ˢ Ioo a b) W Ac bc
    (fun i (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
      centredPoleCoords B y (fun i => (z i).time) p (φ i) j
        ((h.limitRow Y hent (φ i)).T + x.2)
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))
    (ch.open_target.prod isOpen_Ioo) hP ?_ ?_ K hK hKsub r
  · -- smoothness on `W i`, from child (a1)
    intro i
    have hF := (centredChartFamilyCoordSmooth (E := E)) hdim A X e y w T₀ L z p B δ D h Y hent
      φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin i j
    have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ ch.symm ch.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)
    have hmap : ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (ch.symm x.1, x.2)) (W i) :=
      (hsymm.comp contMDiffOn_fst fun x hx => (hP.subset i hx).1).prodMk contMDiffOn_snd
    have h2 := hF.comp hmap fun x hx => ⟨⟨mem_univ _, (hP.subset i hx).2⟩, hWdom i x hx⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  · -- the `C⁰` bound, from child (a2-i)
    intro K' hK' hK'U
    have htol := h.limitRow_tolerance_tendsto Y hent
    have hgc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        stChartWindowPoint c hab hsub (ch.symm x.1, x.2)) (ch.target ×ˢ Ioo a b) :=
      (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
        ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
          continuous_snd.continuousOn)
    have hSs : (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        stChartWindowPoint c hab hsub (ch.symm x.1, x.2)) '' K' ⊆
        limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat := by
      rintro _ ⟨x, -, rfl⟩
      have ht := (projIcc a b hab x.2).2
      exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c.isRegularPoint (ch.symm x.1, stChartWindowTime c hab hsub x.2)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
    obtain ⟨Cb, hCb⟩ := hsup hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hS hI hIn
      hcompat Dg j _ (hK'.image_of_continuousOn (hgc.mono hK'U)) hSs
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have htime : ((stChartWindowPoint c hab hsub (ch.symm x.1, x.2)).time : ℝ) = x.2 :=
      stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self (hK'U hx).2)
    have hb := hi _ ⟨x, hx, rfl⟩
    rw [htime] at hb
    exact hb

end RicciFlow.Bamler.Structure
