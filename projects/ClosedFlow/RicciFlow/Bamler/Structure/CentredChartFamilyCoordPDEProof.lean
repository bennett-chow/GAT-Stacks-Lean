/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyJetBoundChildren

/-! # Child (a2-iii), the chart coordinates solve a drift parabolic equation, over four children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (line 7129).

`centredChartFamilyCoordPDE_of_children` proves the frozen
`CentredChartFamilyCoordPDEStatement` (`CentredChartFamilyJetBoundChildren.lean`) with explicit
coefficients. Put `Ψᵢ(x₁, s) = Dg.map i (c(ch⁻¹ x₁, s))`, `Gᵢ(x₁, s)` the matrix of
`g(Tᵢ + s)(∂_a Ψᵢ, ∂_b Ψᵢ)` (`ccpMetric`, read off `lrstRowMetricCoord`), `∂_l Gᵢ`
(`ccpMetricDeriv`), its Christoffel symbols `Γ^k_ab` (`ccpChristoffel`) and the time-vector
coefficients `τ_m = g(∂_s Ψᵢ, ∂_m Ψᵢ)` (`ccpTime`, read off `lrstTimeCoord`). The coefficients
are `A = G⁻¹` (`ccpA`) and `b^k = -G^{ab} Γ^k_ab + G^{km} τ_m` (`ccpB`). The open sets are
`W i = (ch.target × (a, b)) ∩ c(ch⁻¹ ×)⁻¹ U_i ∩ interior {det Gᵢ ≠ 0}`.

Proved here: openness, `W i ⊆ ch.target × (a, b)`, the domain clause, and the exhaustion (a
compact `K` has a compact neighbourhood `K'` in `ch.target × (a, b)`; its chart image lies in
`ℛ*` only through `mem_limitRowStar_of_regularStar` with `limitRowRegularStar`, hence eventually
in `U_i` by `Dg.exhausts`; eventual ellipticity of `G⁻¹` on `K'` forces `det G ≠ 0` on `K'`,
whence `K ⊆ interior K' ⊆ interior {det ≠ 0}`). The children:

* `CentredChartCoordHeatDriftStatement` (the chart heat equation with the time-vector drift);
* `CentredChartCoordCoeffSmoothStatement` (smoothness of `A`, `b` at domain points with
  `det G ≠ 0`);
* `CentredChartCoordCoeffBoundStatement` (eventual `C^r` bounds of `A`, `b` on compacta);
* `CentredChartCoordEllipticStatement` (eventual uniform ellipticity of `A` on compacta).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, 15.80 Gen file, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The coefficients -/

section Coefficients

variable {Y : ℝ} {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The pulled back metric matrix `Gᵢ(x₁, s)_ab = g(Tᵢ + s)(∂_a Ψᵢ, ∂_b Ψᵢ)` of the moving chart
`Ψᵢ(x₁, s) = ψᵢ(c(ch⁻¹ x₁, s))`. -/
def ccpMetric (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) : Matrix (Fin c.dim) (Fin c.dim) ℝ :=
  Matrix.of fun a b => lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (ψ i) c ch
    (x.2, x.1, EuclideanSpace.single a 1, EuclideanSpace.single b 1)

/-- The spatial derivatives `∂_l Gᵢ_ab` of the pulled back metric matrix. -/
def ccpMetricDeriv (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) (l a b : Fin c.dim) : ℝ :=
  fderiv ℝ (fun x' => ccpMetric Z φ ψ c ch i x' a b) x (EuclideanSpace.single l 1, 0)

/-- The time-vector coefficients `τ_m = g(Tᵢ + s)(∂_s Ψᵢ, ∂_m Ψᵢ)` (`lrstTimeCoord`). -/
def ccpTime (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) (m : Fin c.dim) : ℝ :=
  lrstTimeCoord (Z (φ i)).S.base.metric (Z (φ i)).T (ψ i) (Z (φ i)).p c ch
    (x.2, x.1, EuclideanSpace.single m 1)

/-- The leading coefficients `A = G⁻¹`. -/
def ccpA (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (k l : Fin c.dim) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) : ℝ :=
  (ccpMetric Z φ ψ c ch i x)⁻¹ k l

/-- The Christoffel symbols `Γ^k_ab = G^{km} (∂_a G_bm + ∂_b G_am - ∂_m G_ab) / 2`
(as `jetChristoffel`). -/
def ccpChristoffel (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) (k a b : Fin c.dim) : ℝ :=
  ∑ m, ccpA Z φ ψ c ch i k m x * ((ccpMetricDeriv Z φ ψ c ch i x a b m +
    ccpMetricDeriv Z φ ψ c ch i x b a m - ccpMetricDeriv Z φ ψ c ch i x m a b) / 2)

/-- The drift `b^k = -G^{ab} Γ^k_ab + G^{km} τ_m`. -/
def ccpB (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (ψ : ∀ i, F.SpaceTime → (Z (φ i)).M)
    (c : F.RegularChart) (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (i : ℕ) (k : Fin c.dim) (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) : ℝ :=
  -∑ a, ∑ b, ccpA Z φ ψ c ch i a b x * ccpChristoffel Z φ ψ c ch i x k a b +
    ∑ m, ccpA Z φ ψ c ch i k m x * ccpTime Z φ ψ c ch i x m

end Coefficients

/-- A matrix whose inverse is uniformly elliptic is invertible. -/
theorem det_ne_zero_of_inv_elliptic {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hlam : 0 < lam) (h : ∀ ξ : Fin d → ℝ, lam * ∑ k, ξ k ^ 2 ≤ ∑ k, ∑ l, G⁻¹ k l * ξ k * ξ l) :
    G.det ≠ 0 := by
  intro hdet
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Matrix.det_isEmpty] at hdet
    exact one_ne_zero hdet
  · have hinv : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit G (by
      rw [hdet]
      exact not_isUnit_zero)
    have h1 := h fun _ => 1
    rw [hinv] at h1
    simp only [Matrix.zero_apply, Finset.sum_const_zero, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
    nlinarith

/-! ## The children -/

variable (E) in
/-- **Child (a2-iii-1): the chart heat equation with the time-vector drift** (Bamler II
Theorem 9.31; `CentredPastRows.heat`). At a point `x = (x₁, s)` of `ch.target × (a, b)` whose
chart point lies in `U_i` and where `det Gᵢ ≠ 0`, the coordinate
`f = Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_j(Tᵢ + s, Ψᵢ(x₁, s))` satisfies
`∂_s f = G^{kl} ∂_k ∂_l f + b^k ∂_k f` with `b^k = -G^{ab} Γ^k_ab + G^{km} τ_m`.

*Why true.* `f` is smooth near `x` (child (a1)). Chain rule:
`∂_s f = Σ B_jl ((∂_t y_l)(Ψ) + dy_l(∂_s Ψ))`. The row time `Tᵢ + s ∈ (zᵢ - 1/2, zᵢ + 1/2)` is
interior to the heat window, so `∂_t y_l = Δ_{g(Tᵢ+s)} y_l` (`CentredPastRows.heat`), and
`Δ y_l (Ψ) = G^{ab}(∂_a∂_b Y_l - Γ^k_ab ∂_k Y_l)` for `Y_l = y_l ∘ Ψ(·, s)`
(`sliceChartLaplacianFormula`, with `c.dim = dim E` from `Dg.dim_eq` and `y_l(t, ·)` smooth from
`CentredPastRows.smooth`; the jet's `∂_l G` is `ccpMetricDeriv`). As `dΨ_s` is bijective
(`det G ≠ 0`, equal dimensions), `∂_s Ψ = α^k ∂_k Ψ` with `G α = τ`, so
`dy_l(∂_s Ψ) = G^{km} τ_m ∂_k Y_l`. The spatial jets of the slice are those of `f` in the
directions `(e_k, 0)`. -/
def CentredChartCoordHeatDriftStatement : Prop :=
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
    ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ i,
    ∀ x ∈ ch.target ×ˢ Ioo a b, stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i →
    (ccpMetric (h.limitRow Y hent) φ Dg.map c ch i x).det ≠ 0 →
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        centredPoleCoords B y (fun i => (z i).time) p (φ i) j
          ((h.limitRow Y hent (φ i)).T + x.2)
          (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x (0, 1) =
      ∑ k, ∑ l, ccpA (h.limitRow Y hent) φ Dg.map c ch i k l x *
        iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          centredPoleCoords B y (fun i => (z i).time) p (φ i) j
            ((h.limitRow Y hent (φ i)).T + x.2)
            (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
      ∑ k, ccpB (h.limitRow Y hent) φ Dg.map c ch i k x *
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          centredPoleCoords B y (fun i => (z i).time) p (φ i) j
            ((h.limitRow Y hent (φ i)).T + x.2)
            (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          (EuclideanSpace.single k (1 : ℝ), 0)

variable (E) in
/-- **Child (a2-iii-2): the coefficients are smooth where `det G ≠ 0`** (Bamler II
Theorem 9.31). For limit rows and glued maps `Dg` along the whole sequence on the window
`(-1, 0)`, at a point of `ch.target × (a, b)` whose chart point lies in `U_i` and where
`det Gᵢ ≠ 0`, the coefficients `ccpA` and `ccpB` are smooth.

*Why true.* Near `x`, `Ψᵢ` is the joint read `lrstRead (Dg.map i) _ c ch` with the variables
swapped, smooth on the open `lrstChartRegion₀ c ch U_i` (`Dg.joint_smooth`); the row metrics are
jointly smooth in `(t, q)` at the interior times `Tᵢ + s` (`LimitRow.flow`), so `Gᵢ`, its
spatial derivatives and `τ` (built from `dΨᵢ`) are smooth near `x`; matrix inversion is smooth
at the invertible `Gᵢ(x)`. -/
def CentredChartCoordCoeffSmoothStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ,
    Setting (limitRowWindow Z φ R M (-1)) (limitRowWindowCorrespondence Z φ R C M (-1))
      (∅ ∩ Ioo (-1) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ i,
    ∀ x ∈ ch.target ×ˢ Ioo a b, stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i →
    (ccpMetric Z φ Dg.map c ch i x).det ≠ 0 →
    (∀ k l, ContDiffAt ℝ ∞ (ccpA Z φ Dg.map c ch i k l) x) ∧
      ∀ k, ContDiffAt ℝ ∞ (ccpB Z φ Dg.map c ch i k) x

variable (E) in
/-- **Child (a2-iii-3): eventual `C^r` bounds of the coefficients on compacta** (Bamler II
Theorem 9.31: `ψᵢ^* g → g^∞`, `ψᵢ^* ∂_t → ∂_t` in `C^∞_loc(ℛ*)`). In the setting of child
(a2-iii-2), on every compact `K ⊆ ch.target × (a, b)` the coefficients `ccpA`, `ccpB` are
eventually bounded in `C^r`, uniformly in `i`.

*Why true.* The chart image of a compact neighbourhood `K'` of `K` lies in `ℛ*`
(`limitRowRegularStar`), so the points `(s, x₁, e_a, e_b)`, `(x₁, s) ∈ K'`, form a compact subset
of `lrstChartRegion c ch ℛ*`; there `Gᵢ → G^∞ = (c.metric s)(dch⁻¹ ·, dch⁻¹ ·)` and `τ → 0` in
every `C^r` (`Dg.joint_metric`, `Dg.time_vector`), and `G^∞` is smooth and positive definite
(`c.isRicciFlowOn`). Eventually `Gᵢ` is smooth near `K` (`Dg.exhausts`, as in child
(a2-iii-2)) and uniformly invertible, so `G⁻¹`, `∂G`, `Γ`, `τ` and hence `A`, `b` are bounded in
`C^r` on `K` (Faà di Bruno for `G ↦ G⁻¹` on a compact set of invertible matrices). -/
def CentredChartCoordCoeffBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ,
    Setting (limitRowWindow Z φ R M (-1)) (limitRowWindowCorrespondence Z φ R C M (-1))
      (∅ ∩ Ioo (-1) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (_hab : a ≤ b) (_hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K, IsCompact K → K ⊆ ch.target ×ˢ Ioo a b → ∀ r : ℕ, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (ccpA Z φ Dg.map c ch i k l) x‖ ≤ Cb) ∧
        ∀ k, ‖iteratedFDeriv ℝ r (ccpB Z φ Dg.map c ch i k) x‖ ≤ Cb

variable (E) in
/-- **Child (a2-iii-4): eventual uniform ellipticity of `A = G⁻¹` on compacta** (Bamler II
Theorem 9.31). In the setting of child (a2-iii-2), on every compact `K ⊆ ch.target × (a, b)`
there is `λ > 0` with `λ |ξ|² ≤ G^{kl} ξ_k ξ_l` on `K`, eventually.

*Why true.* `Gᵢ → G^∞` uniformly on `{(s, x₁, v, w) : (x₁, s) ∈ K, |v|, |w| ≤ 1}`, a compact
subset of `lrstChartRegion c ch ℛ*` (`Dg.joint_metric` with `p = 0`); `G^∞` is continuous and
positive definite (`dch⁻¹` is invertible on `ch.target`), so `μ ≤ G^∞ ≤ μ⁻¹` on `K` for some
`μ > 0`, hence `μ/2 ≤ Gᵢ ≤ 2μ⁻¹` eventually (`Gᵢ` is bilinear in `(v, w)`), and
`G⁻¹ ≥ μ/2`. -/
def CentredChartCoordEllipticStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ M : ℕ,
    Setting (limitRowWindow Z φ R M (-1)) (limitRowWindowCorrespondence Z φ R C M (-1))
      (∅ ∩ Ioo (-1) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (_hab : a ≤ b) (_hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K, IsCompact K → K ⊆ ch.target ×ˢ Ioo a b → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ ξ : Fin c.dim → ℝ,
        lam * ∑ k, ξ k ^ 2 ≤ ∑ k, ∑ l, ccpA Z φ Dg.map c ch i k l x * ξ k * ξ l

/-! ## The assembly -/

/-- **Child (a2-iii) over its four children.** `W i` is the open set of points of
`ch.target × (a, b)` with chart point in `U_i` and in the interior of `{det Gᵢ ≠ 0}`; it exhausts
compacta by `Dg.exhausts` on the chart image of a compact neighbourhood (in `ℛ*` through
`limitRowRegularStar`) and by the eventual ellipticity of `G⁻¹` there. -/
theorem centredChartFamilyCoordPDE_of_children
    (heqn : CentredChartCoordHeatDriftStatement.{u} E)
    (hsm : CentredChartCoordCoeffSmoothStatement.{u} E)
    (hbd : CentredChartCoordCoeffBoundStatement.{u} E)
    (hell : CentredChartCoordEllipticStatement.{u} E) :
    CentredChartFamilyCoordPDEStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hS hI hIn hcompat Dg c a b hab
    hsub hwin j ch hch
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hsm' := hsm Y (h.limitRow Y hent) htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub
    hwin ch hch
  have hbd' := hbd Y (h.limitRow Y hent) htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub
    hwin ch hch
  have hell' := hell Y (h.limitRow Y hent) htol φ R C hlim M hS hI hIn hcompat Dg c a b hab
    hsub hwin ch hch
  set U : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := ch.target ×ˢ Ioo a b
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2)
  have hUo : IsOpen U := ch.open_target.prod isOpen_Ioo
  have hPc : ContinuousOn P U :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hPstar : ∀ x ∈ U, P x ∈ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat := by
    intro x hx
    have ht := (projIcc a b hab x.2).2
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (ch.symm x.1, stChartWindowTime c hab hsub x.2)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
  let W : ℕ → Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := fun i =>
    (U ∩ P ⁻¹' Dg.domain i) ∩
      interior {x | (ccpMetric (h.limitRow Y hent) φ Dg.map c ch i x).det ≠ 0}
  have hWdet : ∀ i, ∀ x ∈ W i, (ccpMetric (h.limitRow Y hent) φ Dg.map c ch i x).det ≠ 0 :=
    fun i x hx => interior_subset hx.2
  refine ⟨W, ccpA (h.limitRow Y hent) φ Dg.map c ch, ccpB (h.limitRow Y hent) φ Dg.map c ch,
    fun i x hx => hx.1.2, ?_⟩
  refine
    { isOpen := fun i => (hPc.isOpen_inter_preimage hUo (Dg.domain_open i)).inter isOpen_interior
      subset := fun i x hx => hx.1.1
      exhausts := ?_
      smooth_A := fun i k l x hx =>
        ((hsm' i x hx.1.1
          hx.1.2 (hWdet i x hx)).1 k l).contDiffWithinAt
      smooth_b := fun i k x hx =>
        ((hsm' i x hx.1.1
          hx.1.2 (hWdet i x hx)).2 k).contDiffWithinAt
      eqn := fun i x hx => heqn hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hS hI hIn
        hcompat Dg c a b hab hsub hwin j ch hch i x hx.1.1 hx.1.2 (hWdet i x hx)
      bound := fun K hK hKU r =>
        hbd' K hK hKU r
      elliptic := fun K hK hKU =>
        hell' K hK hKU }
  -- the exhaustion
  intro K hK hKU
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hUo hKU
  have hSs : P '' K' ⊆ limitRowStar (h.limitRow Y hent) φ R C M (-1) hI hIn hcompat := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPstar x (hK'U hx)
  obtain ⟨lam, hlam, hev⟩ :=
    hell' K' hK' hK'U
  filter_upwards [Dg.exhausts _ (hK'.image_of_continuousOn (hPc.mono hK'U)) hSs, hev]
    with i hi hel
  intro x hx
  have hxK' := interior_subset (hKK' hx)
  refine ⟨⟨hK'U hxK', hi (mem_image_of_mem _ hxK')⟩, interior_mono ?_ (hKK' hx)⟩
  intro x' hx'
  exact det_ne_zero_of_inv_elliptic hlam (hel x' hx')

end RicciFlow.Bamler.Structure
