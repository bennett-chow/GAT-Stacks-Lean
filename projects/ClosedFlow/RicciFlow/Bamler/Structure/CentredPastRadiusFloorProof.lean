/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastCurvatureDecayProof

/-! # The past curvature radius floor over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7144). `CentredPastRadiusFloorStatement` (child 1 of
`CentredPastCurvatureDecayProof.lean`) is closed here over two children. Units as there:
`r = 1` in the rows, the paper's `r² = 2`, `t₀ = -1`; row time `τ` is paper time
`-1 + 2 (τ - zᵢ)`. The row window `[zᵢ - 1/8, zᵢ - 1/16]` is the paper's `[-5/4, -9/8]`, and
the enlarged row window `[zᵢ - 3/16, zᵢ - 1/32]` is the paper's `[-11/8, -17/16]`, still inside
the flat interval `(-3/2, -1)` of TeX lines 7141–7144.

* `CentredPastWindowCurvatureBoundStatement` (the Bamler content, TeX lines 7102–7144): for
  every `R` there is `K` with, eventually, `|Rm| ≤ K` on the time-`(zᵢ - 1/8)` ball
  `B(pᵢ, R)` at every time of the enlarged window;
* `RowRadiusFloorOfCurvatureBoundStatement` (generic Ricci flow: the definition of `r_Rm` and
  distance distortion under bounded curvature): a curvature bound `K` on the time-`t₀` ball
  `B(p, R + 1)` over `[t₀ - 1/16, t₀ + 3/32]` gives `r_Rm ≥ ρ(K)` on `B(p, R)` over
  `[t₀, t₀ + 1/16]`.

The assembly (`centredPastRadiusFloor_of_children`) applies the first child at radius `R + 1`
and the second at `t₀ = zᵢ - 1/8`; the enlarged window lies in the regular row domain because
`δᵢ ≤ 1/100`.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, all-`Δ`, fixed-time nullity or `CentredSplitStaticLimit` (E2″) input
is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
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

/-- **Child A: curvature bound on the past cylinders** (`Lem_improve_rrm_10`, TeX lines
7102–7144). Same hypotheses as `CentredPastRadiusFloorStatement`. For every `R` there is `K`
such that eventually `|Rm|_{g(s)}(x) ≤ K` for every `x` in the time-`(zᵢ - 1/8)` ball
`B(pᵢ, R)` and every `s ∈ [zᵢ - 1/8 - 1/16, zᵢ - 1/8 + 3/32]` (paper times `[-11/8, -17/16]`).

*Why true (TeX route).* By contradiction along a subsequence with points `(xᵢ, sᵢ)` where
`|Rm| > K` for every fixed `K`. The rows `𝔽`-converge, smoothly on `ℛ` (lines 7102–7106,
`Cor_RRstar_RR`); the Claim (lines 7111–7119) gives a regular limit `x∞` of `(pᵢ, zᵢ)` with an
unscathed two-sided neighbourhood. The splitting maps converge on `ℛ` (line 7128); with
`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2` and `Thm_limit_from_static`,
`ℛ_{(-∞,-1)} ≅ ℛ' × ℝ²` with `Rm ≡ 0` (lines 7130–7135). The fiber floor (hypothesis `(v)`,
`IntrinsicFiberFloorAt`, `Dᵢ → ∞`) passes to the limit, so the fiber component `Σ⁰∞` through
`x∞` is complete and survives over `(-3/2, -1/2)` (lines 7136–7140), and the component of
`ℛ_{(-3/2,-1)}` through the worldline of `x∞` is the constant flow on a complete flat
`ℝ⁴/Γ` (lines 7141–7144). The time-`(zᵢ - 1/8)` balls `B(pᵢ, R)` (paper radius `√2 R`, paper
time `-5/4`) converge into a compact part of its `-5/4` slice; by completeness and the
open–closed argument their worldlines over the enlarged window stay in a compact part of that
flat component, where the convergence is smooth, so `|Rm| → 0` there, contradicting
`|Rm|(xᵢ, sᵢ) > K`. Size: this is the core of the lemma, well beyond 400 lines; it splits
further at the paper's steps (Claim / flat complete component / capture), each needing limit
vocabulary.

*Refute verdict (adversarial).* Not vacuous: the rows of the paper's contradiction sequence
satisfy every hypothesis. Junk values: the enlarged window `[zᵢ - 3/16, zᵢ - 1/32]` lies inside
`Icc (zᵢ - δᵢ⁻¹) (zᵢ + 100) ⊆ regular` (`δᵢ ≤ 1/100`), so the bound concerns genuine Ricci-flow
times; the norm is the intrinsic `|Rm|` used by `curvatureRadius`. Quantifier order: `K`
depends on `R` only, then eventually in `i`; uniformity in `i` is exactly what the
contradiction argument yields, and it holds for the full sequence because every hypothesis is
stable under passing to subsequences. The enlarged window stays inside the paper's flat
interval `(-3/2, -1)`, strictly before `-1`, so no future-side information is needed. -/
def CentredPastWindowCurvatureBoundStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ R : ℝ, ∃ K : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric ((z i).time - 1 / 8)) (p i) x <
        ENNReal.ofReal R →
      ∀ s ∈ Icc ((z i).time - 1 / 8 - 1 / 16) ((z i).time - 1 / 8 + 3 / 32),
        Real.sqrt (normSq0S ((X i).data.S.base.metric s) x 4
          ((X i).data.S.base.rm04 s x)) ≤ K

/-- **Child B: a radius floor from a curvature bound** (generic Ricci flow; the definition of
`r_Rm`, Bamler arXiv:2008.07093v3 Definition 10.1, and distance distortion under bounded
curvature). For every `K` there is `ρ > 0` such that, for every closed row `X`, point `p`,
time `t₀` and radius `R` with `[t₀ - 1/16, t₀ + 3/32]` in the regular domain: if
`|Rm|_{g(s)}(x) ≤ K` whenever `d_{t₀}(p, x) < R + 1` and `s ∈ [t₀ - 1/16, t₀ + 3/32]`, then
`r_Rm(x, s) ≥ ρ` whenever `d_{t₀}(p, x) < R` and `s ∈ [t₀, t₀ + 1/16]`.

*Why true (route).* Take `ρ = min (1/8) (min ((|K| + 1)^{-1/2}) (e^{-cK}/2))`, `c = c(dim)`.
For `x, s` as in the conclusion, `y` with `d_s(x, y) < ρ` and `|s' - s| ≤ ρ²` (so
`s' ∈ [t₀ - 1/16, t₀ + 3/32]`), one needs `|Rm|(y, s') ≤ ρ⁻²`, which follows from `K ≤ ρ⁻²`
once `d_{t₀}(p, y) < R + 1`. On the region `{d_{t₀}(p, ·) < R + 1}` the Ricci flow equation
`∂ₜg = -2 Ric` with `|Ric| ≤ c' K` gives `g(t₀) ≤ e^{2c'K/16} g(s)`, so a `g(s)`-curve from `x`
of `g(s)`-length `< ρ` has `g(t₀)`-length `< 1/2` while it stays in the region; by the
first-exit (open–closed) argument it never leaves `{d_{t₀}(p, ·) < R + 1/2}`. Hence
`d_{t₀}(p, y) < R + 1`. Size estimate: 250–400 lines (metric comparison along a curve, the
first-exit argument, and the `IsParabolicBoundRadius` bookkeeping).

*Refute verdict (adversarial).* Not vacuous (any flat row satisfies it with every `ρ`).
Junk values: the regular-domain binder covers the whole window where the bound is used, so the
Ricci flow equation holds there; outside the solution domain the radius condition only
intersects with the domain and is weaker. Quantifier order: `ρ` depends only on `K` (and the
fixed model `E`), not on `X`, `p`, `t₀` or `R`, which is what uniformity in `i` needs; this is
correct since the constant `c` is dimensional and the time gap is fixed. `R ≤ 0` is trivial.
`K < 0` makes the hypothesis false unless the ball is empty, harmless. -/
def RowRadiusFloorOfCurvatureBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ K : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (t₀ R : ℝ),
    Icc (t₀ - 1 / 16) (t₀ + 3 / 32) ⊆ X.domain.regular →
    (∀ x : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t₀) p x < ENNReal.ofReal (R + 1) →
      ∀ s ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32),
        Real.sqrt (normSq0S (X.data.S.base.metric s) x 4 (X.data.S.base.rm04 s x)) ≤ K) →
    ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric t₀) p x < ENNReal.ofReal R →
      ∀ s ∈ Icc t₀ (t₀ + 1 / 16), ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x s

/-! ## The assembly -/

/-- The enlarged past window lies in the regular row domain. -/
theorem enlargedPastWindow_subset_regular {I : Set ℝ} {T δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 100) (h : Icc (splittingStart T δ 1) (T + 100) ⊆ I) :
    Icc (T - 1 / 8 - 1 / 16) (T - 1 / 8 + 3 / 32) ⊆ I := by
  refine (Icc_subset_Icc ?_ ?_).trans h
  · have h100 : (100 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hδ]
      linarith
    simp only [splittingStart, one_pow, mul_one]
    linarith
  · linarith

/-- **`CentredPastRadiusFloorStatement` over its two children.** For `R`, child A at `R + 1`
gives the bound `K`; child B at `K` gives `ρ`, applied eventually at `t₀ = zᵢ - 1/8`. -/
theorem centredPastRadiusFloor_of_children
    (hbound : CentredPastWindowCurvatureBoundStatement.{u} E)
    (hfloor : RowRadiusFloorOfCurvatureBoundStatement.{u} E) :
    CentredPastRadiusFloorStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfib R
  obtain ⟨K, hK⟩ := hbound hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks
    hkt hy hyh hN hrad hsplit hstat hfib (R + 1)
  obtain ⟨ρ, hρ, hρK⟩ := hfloor K
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hK] with i hi x hx s hs
  have hwin : (z i).time - 1 / 8 + 1 / 16 = (z i).time - 1 / 16 := by ring
  rw [← hwin] at hs
  exact hρK (X i) (p i) ((z i).time - 1 / 8) R
    (enlargedPastWindow_subset_regular (hδ i) (hδ' i) (hreg i)) hi x hx s hs

end RicciFlow.Bamler.Structure
