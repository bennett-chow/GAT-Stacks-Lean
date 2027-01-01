/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof

/-! # (IG-PW) of `Cl_x_pp_no_expansion`: the past slab on a ball of any radius

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7240–7290 ("the claim now follows after possibly increasing `A'`").

The target is `WeakBckwdsDevNoExpansionCurvPastWideStatement`
(`WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof.lean`): for every radius `ϱ` there is
`A₀` with `|Rm| → 0` on `B(x'ᵢ, Tᵢ, ϱ) × [Tᵢ - 100, Tᵢ - σ]` along `L`'s indices, `A ≥ A₀`.

**Route.** The contradiction route of `weakBckwdsDevNoExpansionCurvPast_of_children`
(`WeakBckwdsDevNoExpansionCurvPastProof.lean`) with the radius `10` replaced by `ϱ`: bad points of
the region with `|Rm| > η` carry the two row-side floors at ages in `[σ, 100]`, and the proved
generic step `limitRowFloorPoints_exists_curvature_le_of_flat` with the proved flatness
`weakBckwdsDevFlatLimitCharts` gives one with `|Rm| ≤ η / 2`. The children are the `ϱ`-radius
analogues of (a1-R) and (a1-P), with `A₀` after `ϱ`:

* **(PW-R)** `WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement`;
* **(PW-P)** `WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement`.

At `ϱ = 10` they give J06's children (a1-R), (a1-P) (`..._of_wideRadius`, `..._of_widePotential`),
so (a1-R) and (a1-P) need not be proved separately.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (PW-R): a curvature-radius floor on the past region of radius `ϱ`** (Bamler III,
lines 7270–7290). For a row-maximal cone limit `L` and every radius `ϱ` there is `A₀` such that
for `A ≥ A₀`, far points `x'ᵢ`, `σ ∈ (0, 1)` and windows `D > 1` along `L.subsequence ∘ ξ`, some
`ρ > 0` has: eventually in `j`, `r_Rm(z, Tᵢ - a) ≥ ρ` for the limit row
(`weakBckwdsDevSlabRows`) at every `a ∈ [σ, 100]` and every `z` with `d_{Tᵢ}(x'ᵢ, z) < ϱ`
(`i = L.subsequence (ξ j)`).

*Why true (route).* (a1-R)'s route with the radius `10` replaced by `ϱ`: the far points'
kernels give `z'∞` at distance `≳ A` from the axis of the static flat cone; for `A ≥ A₀(A')`
the ball `B(z'∞, A')` is Euclidean and relatively compact in `ℛ` at an early slice
`t₀ ∈ [-103, -102]`; pseudolocality bounds `|Rm|` on `P(z'ᵢ, Tᵢ + t₀; ε A'/2, (ε A'/2)²)`,
which contains `B_{Tᵢ}(x'ᵢ, 2ϱ) × [Tᵢ - 101, Tᵢ]` once `A' ≥ A'(ϱ)` (the source's "after
possibly increasing `A'`"), and the time transfer gives the floor.

*Refute note.* Static flat rows: `r_Rm = ∞`. `ϱ = 10` is (a1-R)
(`weakBckwdsDevNoExpansionCurvPastRadius_of_wideRadius`). `A₀` depends on `ϱ`, as in the source. -/
def WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < ϱ →
        ENNReal.ofReal ρ ≤ curvatureRadius (weakBckwdsDevSlabRows h L hξ hD j).S z
          ((weakBckwdsDevSlabRows h L hξ hD j).T - a)

/-- **Child (PW-P): a pole-potential bound on the past region of radius `ϱ`** (Bamler III,
lines 7186–7190 and 7258–7294; Bamler II, Section 6 and Theorem 9.31). For a row-maximal cone
limit `L` and every radius `ϱ` there is `A₀` such that for `A ≥ A₀`, far points `x'ᵢ`,
`σ ∈ (0, 1)` and windows `D > 1` along `L.subsequence ∘ ξ`, some `ρ > 0` has: eventually in `j`,
the potential of the pole kernel `K(pᵢ, Tᵢ; ·, Tᵢ - a)` of the limit row is `≤ ρ⁻¹` at every
`a ∈ [σ, 100]` and every `z` with `d_{Tᵢ}(x'ᵢ, z) < ϱ` (`i = L.subsequence (ξ j)`).

*Why true (route).* (a1-P)'s route with `10` replaced by `ϱ`: bad points with `K → 0` have
`d_{W₁}(ν_{zᵢ,Tᵢ; t}, ν_{pᵢ,Tᵢ; t}) ≤ R + ϱ`, the curvature bound of (PW-R)'s route on
`B_{Tᵢ}(x'ᵢ, 2ϱ) × [Tᵢ - 101, Tᵢ]` keeps `ν_{zᵢ,Tᵢ; Tᵢ - aᵢ}` near `δ_{zᵢ}`, and the points
subconverge to a point of `ℛ` at time `-a ∈ [-100, -σ]` where the limit pole density is positive.

*Refute note.* Static flat rows: `f(z, Tᵢ - a) = |z - pᵢ|²/(4a) ≤ (R + ϱ)²/(4σ)` on the region.
`ϱ = 10` is (a1-P) (`weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential`). -/
def WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < ϱ →
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T - a)
          (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p z ≤ ρ⁻¹

/-- **(PW-R) at `ϱ = 10` is (a1-R).** -/
theorem weakBckwdsDevNoExpansionCurvPastRadius_of_wideRadius
    (hW : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastRadiusStatement.{u} E :=
  fun n hdim h2n Y X D ε y U ψ h t ht L hL => hW n hdim h2n Y X D ε y U ψ h t ht L hL 10

/-- **(PW-P) at `ϱ = 10` is (a1-P).** -/
theorem weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential
    (hW : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastPotentialStatement.{u} E :=
  fun n hdim h2n Y X D ε y U ψ h t ht L hL => hW n hdim h2n Y X D ε y U ψ h t ht L hL 10

/-! ## The closure -/

/-- **(IG-PW) over (PW-R) and (PW-P).** For `ϱ`, take `A₀` the larger threshold of the two
children at `ϱ`. If the target failed, a subsequence `ξ` (with windows `D > 1`) carries bad points
`(zⱼ, sⱼ)` of the region with `|Rm| > η`; eventually they carry the floors `min ρ_R ρ_P` at the
ages `Tⱼ - sⱼ ∈ [σ, 100]`. Along an `𝔽`-limit of the rows on the tail where the floors hold, the
generic step with the proved flatness `weakBckwdsDevFlatLimitCharts` gives a bad point with
`|Rm| ≤ η / 2`. -/
theorem weakBckwdsDevNoExpansionCurvPastWide_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₂, h₂⟩ := hpot n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨max A₁ A₂, fun A hA R x' hx' σ hσ η hη => ?_⟩
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨κ₀, hκ₀, hbad⟩ := Filter.extraction_of_frequently_atTop hne
  -- a tail on which the windows exceed `1`
  have hσ0 : Tendsto (fun k => L.subsequence (κ₀ k)) atTop atTop :=
    (L.strictMono.comp hκ₀).tendsto_atTop
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hσ0.eventually (hrows.window_tendsto.eventually_gt_atTop 1))
  set ξ : ℕ → ℕ := fun k => κ₀ (k + N₀) with hξdef
  have hξ : StrictMono ξ := fun a b hab => hκ₀ (by omega)
  have hD : ∀ j, 1 < D (L.subsequence (ξ j)) := fun j => hN₀ (j + N₀) (by omega)
  -- the bad points
  have hbad' : ∀ j, ∃ s ∈ Icc ((X (L.subsequence (ξ j))).time - 100)
      ((X (L.subsequence (ξ j))).time - σ), ∃ z : (X (L.subsequence (ξ j))).data.M,
      weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
        (x' (L.subsequence (ξ j))) z < ϱ ∧
      η < weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s z := by
    intro j
    have h := hbad (j + N₀)
    push Not at h
    exact h
  choose s hs z hz hzbad using hbad'
  -- the floors (PW-R), (PW-P) at the bad points
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨ρ₂, hρ₂, hfl₂⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hfl₁.and hfl₂)
  have hage : ∀ j, (X (L.subsequence (ξ j))).time - s j ∈ Icc σ 100 := fun j =>
    ⟨by linarith [(hs j).2], by linarith [(hs j).1]⟩
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hfloor : ∀ j, N₁ ≤ j → (weakBckwdsDevSlabRows hrows L hξ hD j).RegularScaleFloor'
      ((X (L.subsequence (ξ j))).time - s j) (min ρ₁ ρ₂) (z j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hN₁ j hj
    exact ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h1 _ (hage j) (z j) (hz j)),
      (h2 _ (hage j) (z j) (hz j)).trans (inv_anti₀ hρ (min_le_right _ _))⟩
  -- an `𝔽`-limit of the rows on the tail `j ≥ N₁`, and the generic step
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨φ₁, -, Rf, C, hlim⟩ := limitRowSubseqSlabLimit (E := E) Y
    (weakBckwdsDevSlabRows hrows L hξ hD) htol (fun k => k + N₁)
    (fun _ _ hab => Nat.add_lt_add_right hab N₁)
  obtain ⟨k, hk⟩ := limitRowFloorPoints_exists_curvature_le_of_flat htol hlim
    (fun c s' hs' hs0 q' => weakBckwdsDevFlatLimitCharts (E := E) n hdim h2n Y _ _ _ _ _ _
      (hrows.comp (L.strictMono.comp hξ).tendsto_atTop) hD _ Rf C hlim c s' hs' hs0 q')
    hσ.1 hρ (b := 100)
    (α := fun k => (X (L.subsequence (ξ (φ₁ k + N₁)))).time - s (φ₁ k + N₁))
    (fun k => hage _) (x := fun k => z (φ₁ k + N₁))
    (fun k => hfloor (φ₁ k + N₁) (Nat.le_add_left _ _)) (half_pos hη)
  have e : (X (L.subsequence (ξ (φ₁ k + N₁)))).time -
      ((X (L.subsequence (ξ (φ₁ k + N₁)))).time - s (φ₁ k + N₁)) = s (φ₁ k + N₁) := by ring
  have hk' : weakBckwdsDevRmNorm (X (L.subsequence (ξ (φ₁ k + N₁)))) (s (φ₁ k + N₁))
      (z (φ₁ k + N₁)) ≤ η / 2 := by
    unfold weakBckwdsDevRmNorm
    rw [← e]
    exact hk
  linarith [hzbad (φ₁ k + N₁)]

/-- **CurvPast over (PW-R) and (PW-P)**, through `weakBckwdsDevNoExpansionCurvPast_of_wide`. -/
theorem weakBckwdsDevNoExpansionCurvPast_of_wideChildren
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPast_of_wide
    (weakBckwdsDevNoExpansionCurvPastWide_of_children hrad hpot)

/-- **CurvBall over (IG-SC), (PW-R) and (PW-P).** -/
theorem weakBckwdsDevNoExpansionCurvBall_of_sliceChart_wideChildren
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvBall_of_sliceChart_pastWide hSC
    (weakBckwdsDevNoExpansionCurvPastWide_of_children hrad hpot)

end RicciFlow.Bamler.Structure
