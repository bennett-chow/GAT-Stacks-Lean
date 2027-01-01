/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureProof
import RicciFlow.Bamler.Structure.RowRadiusFloorOfCurvatureBoundProof

/-! # The curvature-radius floor of child (b1) from child (a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7258–7290; Bamler arXiv:2008.07093v3 Definition 10.1 (`r_Rm`).

Child (a) (`WeakBckwdsDevNoExpansionCurvStatement`) gives `|Rm| ≤ η` on
`B(x'ᵢ, Tᵢ, 10) × [Tᵢ - 100, Tᵢ]`. With `η = 1/(6n² + 6)` the Ricci bound `n² η ≤ 1/6` on
`[Tᵢ - 3, Tᵢ]` gives `B(x'ᵢ, tᵢ, 2) ⊆ B(x'ᵢ, Tᵢ, 10)` (`ball_subset_of_local_ricci_norm`,
distortion factor `e^{-3/6} ≥ 1/2`), so the floor `rowRadiusFloorOfCurvatureBound` at
`(x'ᵢ, tᵢ)` with `R = 1` applies. Hence child (b1)
(`WeakBckwdsDevNoExpansionCaptureBoundsStatement`) reduces to (a) and its potential half:

* `WeakBckwdsDevNoExpansionCapturePotentialStatement`: `fᵢ(x'ᵢ, tᵢ) ≤ G` eventually.

`weakBckwdsDevNoExpansionCaptureBounds_of_curv` proves (b1) over (a) and the potential child,
and `weakBckwdsDevNoExpansionCapture_of_curv` the capture target over (a), the potential
child and the singular-row child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (b1-pot): a potential bound at the far points** (Bamler III, line 7290). For a
row-maximal cone limit `L` there is `A₀` such that for `A ≥ A₀`, `R` and far points `x'ᵢ`
as in child (1) of the development, `fᵢ(x'ᵢ, tᵢ) ≤ G` eventually along `L`'s indices, with
`fᵢ` the potential of `ν_{xᵢ,Tᵢ}` at the slice `tᵢ`.

*Why true.* The source: along subsequences `(x'ᵢ, tᵢ) → x''∞ ∈ ℛ_{t*}` with smooth
convergence, `f∞(x''∞) = W∞ + d(x''∞, o)²/4τ∞` and `d(x''∞, o) ≤ R + C(n)` (`W₁` distance of the
two kernels at most `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`, and `ν_{x'ᵢ,Tᵢ; tᵢ}` concentrated within `C` of
`x'ᵢ` under the curvature bound of child (a)); `G = W∞ + (R + C)²/4 + 1` is uniform.

*Refute notes.* Static flat rows: `fᵢ(x') = Wᵢ + |x' - xᵢ|²/4τᵢ ≤ Wᵢ + R²/4`. `G` may depend on
`A` and `R`. A lower bound on the conjugate heat kernel at `(x'ᵢ, tᵢ)` is what is asked; it
fails without curvature control near `x'ᵢ` on `[tᵢ, Tᵢ]`, which is why the source needs (a). -/
def WeakBckwdsDevNoExpansionCapturePotentialStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ G : ℝ, ∀ᶠ i in atTop,
      kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
        (x' (L.subsequence i)) ≤ G

/-- **A radius floor at a slice below a small-curvature parabolic ball.** If `|Rm| ≤ η` on
`B(q, T, 10) × [T - 100, T]` with `η = 1/(6n² + 6)`, `[T - 3, T]` is regular and
`T - t ∈ [1, 2]`, then `r_Rm(q, t) ≥ ρ` for the `ρ` of `rowRadiusFloorOfCurvatureBound` at
`K = η`. -/
theorem weakBckwdsDev_radiusFloor_of_curvSmall {ρ : ℝ}
    (hρ : ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (t₀ R : ℝ),
      Icc (t₀ - 1 / 16) (t₀ + 3 / 32) ⊆ X.domain.regular →
      (∀ x : X.data.M,
        riemannianEDistOf (X.data.S.base.metric t₀) p x < ENNReal.ofReal (R + 1) →
        ∀ s ∈ Icc (t₀ - 1 / 16) (t₀ + 3 / 32),
          Real.sqrt (normSq0S (X.data.S.base.metric s) x 4 (X.data.S.base.rm04 s x)) ≤
            1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6)) →
      ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric t₀) p x < ENNReal.ofReal R →
        ∀ s ∈ Icc t₀ (t₀ + 1 / 16), ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x s)
    (X : ClosedUnitRicciSource.{u} E) (q : X.data.M) (t : ℝ)
    (ht : X.time - t ∈ Icc (1 : ℝ) 2) (hreg : Icc (X.time - 3) X.time ⊆ X.domain.regular)
    (hcurv : WeakBckwdsDevCurvSmall X q (1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6))) :
    ENNReal.ofReal ρ ≤ curvatureRadius X.data.S q t := by
  set η : ℝ := 1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6) with hη
  set C : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * η with hCdef
  have hn2 : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hC : 0 ≤ C := mul_nonneg hn2 hηpos.le
  have hC6 : C ≤ 1 / 6 := by
    rw [hCdef, hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hslab : Icc (X.time - 3) X.time ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hreg' : Ioo (X.time - 3) X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hRic : ∀ r ∈ Icc (X.time - 3) X.time, ∀ z,
      riemannianEDistOf (X.data.S.base.metric X.time) q z < ENNReal.ofReal 10 →
        Real.sqrt (normSq0S (X.data.S.base.metric r) z 2 (X.data.S.ricciAt r z)) ≤ C := by
    intro r hr z hz
    have h2 := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain r z
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric r) z 2 (X.data.S.ricciAt r z)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (X.data.S.base.metric r) z 4 (X.data.S.base.rm04 r z)) := h2
    have hb := hcurv r ⟨by linarith [hr.1], hr.2⟩ z (ENNReal.toReal_lt_of_lt_ofReal hz)
    exact h3.trans (mul_le_mul_of_nonneg_left hb hn2)
  have htW : t ∈ Icc (X.time - 3) X.time := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub := ball_subset_of_local_ricci_norm X.data.S X.data.isSolution
    (a := X.time - 3) (b := X.time) (K := C) (t := t) (t₀ := X.time) (R := 10) hC q
    hslab hreg' hRic htW ⟨by linarith, le_rfl⟩
  have hdisp : Real.timeDisplacementSup (X.time - 3) X.time X.time ≤ 3 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith)]
    rw [show X.time - 3 - X.time = -3 by ring, sub_self, abs_neg, abs_zero]
    norm_num
  have hdisp0 : 0 ≤ Real.timeDisplacementSup (X.time - 3) X.time X.time :=
    Real.timeDisplacementSup_nonneg ⟨by linarith, le_rfl⟩
  have hexp : (2 : ℝ) ≤ Real.exp (-(C * Real.timeDisplacementSup (X.time - 3) X.time X.time))
      * 10 := by
    have h1 := Real.add_one_le_exp (-(C * Real.timeDisplacementSup (X.time - 3) X.time X.time))
    have h2 : C * Real.timeDisplacementSup (X.time - 3) X.time X.time ≤ 1 / 6 * 3 :=
      mul_le_mul hC6 hdisp hdisp0 (by norm_num)
    linarith
  have hball : ∀ x : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (1 + 1) →
      weakBckwdsDevDist X X.time q x < 10 := by
    intro x hx
    have hx' : riemannianEDistOf (X.data.S.base.metric t) q x <
        ENNReal.ofReal (Real.exp (-(C * Real.timeDisplacementSup (X.time - 3) X.time X.time))
          * 10) :=
      hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    exact ENNReal.toReal_lt_of_lt_ofReal (hsub hx')
  have hregt : Icc (t - 1 / 16) (t + 3 / 32) ⊆ X.domain.regular :=
    (Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.1])).trans hreg
  refine hρ X q t 1 hregt (fun x hx s hs => ?_) q ?_ t ⟨le_rfl, by linarith⟩
  · exact hcurv s ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩ x (hball x hx)
  · rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr one_pos

/-- **Child (b1) over child (a) and the potential child.** The floor comes from (a) at
`η = 1/(6n² + 6)` through `weakBckwdsDev_radiusFloor_of_curvSmall`, eventually (where
`Dᵢ ≥ 3`, so `[Tᵢ - 3, Tᵢ]` is regular). -/
theorem weakBckwdsDevNoExpansionCaptureBounds_of_curv
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hp : WeakBckwdsDevNoExpansionCapturePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureBoundsStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, h₁⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hp n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨ρ, hρ, hfloor⟩ := rowRadiusFloorOfCurvatureBound.{u} (E := E)
    (1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6))
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ?_⟩
  obtain ⟨G, hG⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx'
  have hcurv := h₁ A ((le_max_left _ _).trans hA) R x' hx'
    (1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6)) (by positivity)
  have hD : ∀ᶠ i in atTop, (3 : ℝ) ≤ D (L.subsequence i) :=
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 3)
  refine ⟨ρ, hρ, G, ?_⟩
  filter_upwards [hcurv, hG, hD] with i hc hg hd
  refine ⟨weakBckwdsDev_radiusFloor_of_curvSmall hfloor _ _ _ (ht _) ?_ hc, hg⟩
  refine (Icc_subset_Icc ?_ le_rfl).trans (hrows.regular _)
  linarith [hrows.kernel_start (L.subsequence i)]

/-- **`WeakBckwdsDevNoExpansionCaptureStatement` over child (a), the potential child and the
singular-row child.** -/
theorem weakBckwdsDevNoExpansionCapture_of_curv
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hp : WeakBckwdsDevNoExpansionCapturePotentialStatement.{u} E)
    (hJ : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureStatement.{u} E :=
  weakBckwdsDevNoExpansionCapture_of_children
    (weakBckwdsDevNoExpansionCaptureBounds_of_curv ha hp) hJ

end RicciFlow.Bamler.Structure
