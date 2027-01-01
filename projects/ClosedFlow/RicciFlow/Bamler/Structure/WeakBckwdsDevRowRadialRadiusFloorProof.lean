/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSliceRadiusFloorPosQProof
import RicciFlow.Bamler.Structure.WorkingAssumptionTwoProved
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverProof
import RicciFlow.Bamler.Structure.Thm1560SlabSublevelCoverProof

/-! # b1-i (the row floor of the slab radius on the radial band) over three row children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the Claim `eq_tdrrm_q_bound`
(l.5803–5838), `Prop_extending_splitting_maps_almost_radial` (l.4198), `Aspt_working_ass`
(l.4581) at `Δ = 2`, i.e. `Prop_eps_reg_codim_2` and its corollary (l.5862–5873).

`weakBckwdsDevRowRadialRadiusFloor_of_children` proves the frozen
`WeakBckwdsDevRowRadialRadiusFloorStatement` (b1-i, `WeakBckwdsDevSliceRadiusFloorPosQProof.lean`)
over three row children, all read at band points `(x, Tⱼ + s)`, `s ∈ [-4, t₂]`,
`qⱼ ≥ q₀/2`, `fⱼ ≤ G + 1` (`WeakBckwdsDevRowBand`):

* `WeakBckwdsDevRowRadialEntropyFloorStatement`: one `Y'` with `𝒩_{x, Tⱼ+s}(r²) ≥ -Y'` for every
  `r ∈ (0, 1]`, eventually;
* `WeakBckwdsDevRowRadialStaticStatement`: for every `η ∈ (0, 1)` and `r ∈ (0, 1]`, the band
  points are scale-normalized `(η, r)`-static, eventually;
* `WeakBckwdsDevRowRadialSplitStatement`: for every `η ∈ (0, 1)` there is `r ∈ (0, 1]` such that
  the band points are strongly `(n - 1, η, r)`-split, eventually
  (`Prop_extending_splitting_maps_almost_radial`).

Proved here: the working assumption at `Δ = 2` (`workingAssumptionTwo`, proved from Prop 16.1)
applied to the row source re-pointed at the band point (`ClosedUnitRicciSource.repoint`), with
`η = min(ε₀(Y'), 1/2)`, the time windows on late rows (`Dⱼ ≥ 4 + η⁻¹`), and the comparison of the
source radius with the slab radius (`curvatureRadius_le_of_carrier_subset`,
`LimitRow.pole_curvatureRadius_ge`, `selbrSlabRadius_eq_poleSolution`). The floor is `c = η r`.

*Refute verdict on b1-i.* Survives. The statement is a pointwise `ε`-regularity statement; the
integral hypotheses alone would allow a curvature bump of scale `δ` at a band point (its weighted
cost is `≈ δ^{n-2}`), but at such a point the row is not strongly `(n-1)`-split at a fixed scale,
and Prop_extending says it is. The constant may depend on the row sequence, `q₀`, `G` and `t₂`.
No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, `SurvivalFloorExit`, the endpoint floor nor the static-limit times clause
is a binder of any statement here.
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
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The band -/

/-- **The radial band of b1-i** at the row `j`: slab time `s ∈ [-4, t₂]`, radial value
`qⱼ(x, Tⱼ + s) ≥ q₀/2` and potential `fⱼ(x, Tⱼ + s) ≤ G + 1`. -/
def WeakBckwdsDevRowBand {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {D ε : ℕ → ℝ} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) (q₀ G t₂ : ℝ) (j : ℕ)
    (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ) : Prop :=
  s ∈ Icc (-4 : ℝ) t₂ ∧
    q₀ / 2 ≤ (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
      ((weakBckwdsDevSlabRows h L hξ hD j).T + s) x ∧
    kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T + s)
      (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p x ≤ G + 1

/-! ## The children -/

variable (E) in
/-- **Child (E): the entropy floor at band points** (Bamler III, l.5810–5812: `Lem_nu_Pstar_bound`
and `Prop_NN_almost_constant_selfsimilar`). For rows satisfying (i)–(v), `q₀ > 0`, `G` and
`t₂ < 0` there is `Y'` such that for every `r ∈ (0, 1]`, eventually in `j`, every band point
`(x, Tⱼ + s)` has `𝒩_{x, Tⱼ+s}(r²) ≥ -Y'`.

*Why true (route).* `fⱼ(x, Tⱼ + s) ≤ G + 1` and the Gaussian upper bound place `(x, Tⱼ + s)` in
`P*(pⱼ, Tⱼ; A)` with `A = A(G, Y)` (`Lem_nu_Pstar_bound`, l.4668). The rows are
`εⱼ`-selfsimilar at scale `1`, so `𝒩_{pⱼ,Tⱼ}(A²) ≥ -Y - 1` on late rows
(`Prop_NN_almost_constant_selfsimilar`); the Nash entropy variation bound over `P*` (Bamler I,
Corollary 5.11) gives `𝒩_{x, Tⱼ+s}(A²) ≥ -Y - 1 - C(n, A)`, and `𝒩` is nonincreasing in the
scale, so `Y' = Y + 1 + C(n, A)` works for `r ≤ 1 ≤ A`. The same argument is the bad-row child
`CodimTwoTdrrmRowEntropyFloorStatementGen`.

*Refute verdict.* Survives. Not vacuous (static flat rows: `𝒩 ≡ 0`); the bound on `fⱼ` is needed
(points far from the pole are not in a bounded `P*`). -/
def WeakBckwdsDevRowRadialEntropyFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ Y' : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ),
      WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s →
      -Y' ≤ pointedNashEntropy (X (L.subsequence (ξ j))).data.S.base.metric
        (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time + s - r ^ 2)
        ((X (L.subsequence (ξ j))).time + s) x

variable (E) in
/-- **Child (St): staticity at band points** (Bamler III, the propagation of staticity used in the
Claim `eq_tdrrm_q_bound` and in `Cl_eps_static`, l.5900). For rows satisfying (i)–(v), `q₀ > 0`,
`G`, `t₂ < 0`, every `η ∈ (0, 1)` and `r ∈ (0, 1]`, eventually in `j`, every band point
`(x, Tⱼ + s)` is scale-normalized `(η, r)`-static.

*Why true (route).* The rows are `εⱼ`-static at the pole at scale `1`, `εⱼ → 0`: `R ≥ -εⱼ`
everywhere on `[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ]` (which eventually contains the window
`[Tⱼ + s - η⁻¹r², Tⱼ + s - ηr²]`, as `s ≤ t₂ < 0`), so the pointwise lower bound
`R ≥ -η r⁻²` holds; and `∫∫ |Ric|²`, `∫ R` against `ν_{pⱼ,Tⱼ}` are `≤ εⱼ`. At band points
`(x, Tⱼ + s) ∈ P*(pⱼ, Tⱼ; A(G, Y))`, and at times `≤ Tⱼ + s - ηr²` the kernel `ν_{x, Tⱼ+s; t}` is
bounded by `C(A, η, r, Y) ν_{pⱼ,Tⱼ; t}` on the relevant region, with Gaussian tails elsewhere
(Bamler I, Theorems 7.1–7.2 and the heat kernel lower bound on `P*`), so the weighted integrals
at `(x, Tⱼ + s)` are `≤ C εⱼ + o(1) ≤ η` on late rows.

*Refute verdict.* Survives. Static flat rows are static everywhere. The scale is capped at `1`,
the scale of the pole data, and the tolerance `η` is fixed before `j → ∞`. -/
def WeakBckwdsDevRowRadialStaticStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ η ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ),
      WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s →
      IsScaleNormalizedAlmostStatic (X (L.subsequence (ξ j))).data.S
        (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time + s) η r x

variable (E) in
/-- **Child (Sp): strong `(n - 1)`-splitting at band points**
(`Prop_extending_splitting_maps_almost_radial`, l.4198, as used in the Claim, l.5812–5826). For
rows satisfying (i)–(v), `q₀ > 0`, `G`, `t₂ < 0` and every `η ∈ (0, 1)` there is `r ∈ (0, 1]`
such that, eventually in `j`, every band point `(x, Tⱼ + s)` is strongly `(n - 1, η, r)`-split.

*Why true (route).* Apply Prop_extending at the pole `(pⱼ, Tⱼ)` at scale `1` with the
`(n - 2)`-splitting map `yⱼ`, selfsimilarity and staticity at tolerance `εⱼ → 0`, entropy
`≥ -Y`, `A = A(G, Y)` (band points are in `P*(pⱼ, Tⱼ; A)`) and `λ = min(√q₀/4, 1/2)`. Its time
cap `t₁ ≤ Tⱼ - η` holds once `η ≤ -t₂`; for larger `η` use the conclusion at `min(η, -t₂/2)`,
which is stronger. Its radial-mass hypothesis
`τ*⁻¹ ∫_{t₁-2τ*}^{t₁-τ*} ∫ (qⱼ)₊ dν_{x, t₁; t} ≥ λ²` for one `τ* ∈ [ζλ², λ²/8n]` (uniform `ζ`)
follows from `qⱼ(x, t₁) ≥ q₀/2 ≥ 8λ²` and the drift of `qⱼ` along `ν_{x,t₁}` on time scale
`τ*`: `□qⱼ = -4Pⱼ - 2n + 4Wⱼ + 2|∇yⱼ|²` (`Pⱼ ≤ 0` Perelman's Harnack quantity), whose
`ν_{x,t₁}`-mean over `[t₁ - 2τ*, t₁]` is `O(1)` at band points by the comparison of `ν_{x,t₁}`
with `ν_{pⱼ,Tⱼ}` on `P*` (as in child (St)); so `τ* = ζλ²` with `ζ` small works. The output
scale is `r = β λ` with `β = β̄(Y, A, η)`.

*Refute verdict.* Survives. Static flat cone rows `C(N) × ℝ^{n-2}`: at distance `≥ √q₀/2` from
the axis the row is flat on a ball of radius `≈ √q₀`, hence `(n - 1)`-split (indeed `n`-split)
at scales `≲ √q₀`. `q₀ > 0` is needed (on the axis the cone of angle `< 2π` is not
`(n-1)`-split at any scale) and the bound on `fⱼ` is needed (Prop_extending needs `P*`). -/
def WeakBckwdsDevRowRadialSplitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ η ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ),
      WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s →
      IsStronglySplit (X (L.subsequence (ξ j))).data.S.base.metric
        (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time + s) η r x
        ((n : ℤ) - 1)

/-! ## Two steps of the assembly -/

/-- **The working assumption at `Δ = 2` at a re-pointed source.** If a source, re-pointed at
`(x, t)`, satisfies the time windows, the entropy floor and alternative (ii) at `(η, r)`, then
`r_Rm(x, t) ≥ η r`. -/
theorem curvatureRadius_ge_of_workingAssumptionTwo_repoint {Y' ε₀ : ℝ}
    (hWA : ∀ ε ∈ Ioc 0 ε₀, ∀ X : ClosedUnitRicciSource.{u} E,
      ∀ r : ℝ, 0 < r → X.kernelStart ≤ splittingStart X.time ε r →
      Icc (splittingStart X.time ε r) X.time ⊆ X.domain.carrier →
      -Y' ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
        X.data.basepoint →
      (IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
          ((Module.finrank ℝ E : ℤ) + 3 - ((2 : ℕ) : ℤ)) ∨
        (IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time ε r X.data.basepoint ∧
          IsStronglySplit X.data.S.base.metric X.kernel X.time ε r X.data.basepoint
            ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)))) →
      ENNReal.ofReal (ε * r) ≤ X.radius)
    (X : ClosedUnitRicciSource.{u} E) (x : X.data.M) (t : ℝ) (hs : X.kernelStart < t)
    (hsT : t ≤ X.time) (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {η r : ℝ}
    (hη : η ∈ Ioc 0 ε₀) (hr : 0 < r) (hks : X.kernelStart ≤ splittingStart t η r)
    (hdom : Icc (splittingStart t η r) t ⊆ X.domain.carrier)
    (hE : -Y' ≤ pointedNashEntropy X.data.S.base.metric X.kernel (t - r ^ 2) t x)
    (hSt : IsScaleNormalizedAlmostStatic X.data.S X.kernel t η r x)
    (hSp : IsStronglySplit X.data.S.base.metric X.kernel t η r x
      ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ))) :
    ENNReal.ofReal (η * r) ≤ curvatureRadius X.data.S x t :=
  hWA η hη (X.repoint x t hs hsT hreg) r hr hks hdom hE (Or.inr ⟨hSt, hSp⟩)

/-- **The slab radius dominates the source radius** at the row time `Tⱼ + s`: the row is the
source restricted to its kernel slab (a smaller time domain), and the slab radius is the
radius of the translated row (`LimitRow.pole_curvatureRadius_ge`). -/
theorem weakBckwdsDevSlabRows_curvatureRadius_le [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (j : ℕ)
    (x : (X (L.subsequence (ξ j))).data.M) (s : ℝ) :
    curvatureRadius (X (L.subsequence (ξ j))).data.S x ((X (L.subsequence (ξ j))).time + s) ≤
      selbrSlabRadius (weakBckwdsDevSlabRows h L hξ hD) R j x s := by
  rw [selbrSlabRadius_eq_poleSolution]
  refine le_trans ?_ (LimitRow.pole_curvatureRadius_ge (weakBckwdsDevSlabRows h L hξ hD j) x s)
  refine curvatureRadius_le_of_carrier_subset (X (L.subsequence (ξ j))).data.S
    (weakBckwdsDevSlabRows h L hξ hD j).S rfl ?_ x _
  intro u hu
  exact (X (L.subsequence (ξ j))).domain.regular_subset (h.regular (L.subsequence (ξ j)) hu)

/-! ## The assembly -/

/-- **b1-i over the entropy floor, staticity and splitting at band points.** With
`η = min(ε₀(Y'), 1/2)` (`workingAssumptionTwo` at the entropy budget `Y'` of child (E)) and the
scale `r` of child (Sp) at `η`: on late rows `Dⱼ ≥ 4 + η⁻¹`, the row source re-pointed at a band
point satisfies alternative (ii) of the working assumption at `Δ = 2`, so its radius is
`≥ η r`; the slab radius dominates it. -/
theorem weakBckwdsDevRowRadialRadiusFloor_of_children
    (hent : WeakBckwdsDevRowRadialEntropyFloorStatement.{u} E)
    (hst : WeakBckwdsDevRowRadialStaticStatement.{u} E)
    (hsp : WeakBckwdsDevRowRadialSplitStatement.{u} E) :
    WeakBckwdsDevRowRadialRadiusFloorStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD R q₀ G t₂ hq₀ ht₂
  obtain ⟨Y', hY'⟩ := hent n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂
  obtain ⟨ε₀, hε₀, hWA⟩ := workingAssumptionTwo.{u} (E := E) Y'
  obtain ⟨η, hη, hηε₀, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε₀ ∧ η < 1 :=
    ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨r, hr, hsplit⟩ :=
    hsp n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂ η ⟨hη, hη1⟩
  refine ⟨η * r, mul_pos hη hr.1, ?_⟩
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hk : ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)) = (n : ℤ) - 1 := by
    rw [hn]
    push_cast
    ring
  have hηinv : 0 < η⁻¹ := inv_pos.2 hη
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hηr : η⁻¹ * r ^ 2 ≤ η⁻¹ := by nlinarith
  filter_upwards [hY' r hr, hst n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂ η
    ⟨hη, hη1⟩ r hr, hsplit, (h.window_tendsto.comp hσ).eventually_ge_atTop (4 + η⁻¹)]
    with j hEj hSj hPj hDj
  intro x s hs hq hf
  have hb : WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s := ⟨hs, hq, hf⟩
  have hDj' : 4 + η⁻¹ ≤ D (L.subsequence (ξ j)) := hDj
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hs1 : (X (L.subsequence (ξ j))).kernelStart < (X (L.subsequence (ξ j))).time + s := by
    linarith [hs.1]
  have hs2 : (X (L.subsequence (ξ j))).time + s ≤ (X (L.subsequence (ξ j))).time := by
    linarith [hs.2]
  have hks' : (X (L.subsequence (ξ j))).kernelStart ≤
      splittingStart ((X (L.subsequence (ξ j))).time + s) η r := by
    simp only [splittingStart]
    linarith [hs.1]
  have hdom : Icc (splittingStart ((X (L.subsequence (ξ j))).time + s) η r)
      ((X (L.subsequence (ξ j))).time + s) ⊆ (X (L.subsequence (ξ j))).domain.carrier := by
    intro u hu
    simp only [splittingStart] at hu
    exact (X (L.subsequence (ξ j))).domain.regular_subset
      (h.regular (L.subsequence (ξ j)) ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩)
  have hSp := hPj x s hb
  rw [← hk] at hSp
  exact (curvatureRadius_ge_of_workingAssumptionTwo_repoint hWA (X (L.subsequence (ξ j))) x
    ((X (L.subsequence (ξ j))).time + s) hs1 hs2 (h.regular (L.subsequence (ξ j)))
    ⟨hη, hηε₀⟩ hr.1 hks' hdom (hEj x s hb) (hSj x s hb) hSp).trans
    (weakBckwdsDevSlabRows_curvatureRadius_le h L hξ hD R j x s)

end RicciFlow.Bamler.Structure
