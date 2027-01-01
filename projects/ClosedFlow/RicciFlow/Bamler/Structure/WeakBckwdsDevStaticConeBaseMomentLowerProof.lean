/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarKernelSplit

/-! # (KP-lo) truth check: the off-axis sibling (KP-lo′) and (KP) over it

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`) and 7262–7277 (Claim
`Cl_x_pp_no_expansion`, bounds `eq_bounds_limit_mu`).

**Gap in the route of (KP-lo) for `n ≥ 3`.** (KP-lo)
`WeakBckwdsDevStaticConeBaseMomentLowerStatement` asks for the backward lower bound
`∫ d_t(q, ·) dν_{x; t} - B ≤ ∫ d_{s₀}(q, ·) dν_{x; s₀}` at *every* row point `q` with
`A₀ ≤ ∫ d_t(q, ·) dν_{x; t} ≤ D'`. Its docstring route keeps `q∞` off the singular axis by
`A₀` large. For `n ≥ 3` the axis `{o} × ℝⁿ⁻²` is unbounded and passes through the centre of
`ν_{x∞}`, so `A₀` does not do this: `q∞ = (o, v)`, `|v|` large, satisfies both bounds. At such
`q` the left side involves the worldline of `q` at the earlier slice `s₀`, which is controlled
by `W₁` monotonicity only up to the drift `∫ d_{s₀}(q, ·) dν_{q, t; s₀}`, and that needs a
lower Ricci bound near the axis (no limit control there). In the source the point is kept off
the axis by `|y∞(z'∞)|² ≤ C` (`eq_bounds_limit_mu`), i.e. by a bound on the splitting
coordinates. (KP-lo) itself is still believed true (in the real flows the limit is `ℝⁿ`), but
only via the conclusion of `Lem_weak_bckwds_pseudo`, which is circular here.

**Minimal fix (add-only).** (KP-lo′) `WeakBckwdsDevStaticConeBaseMomentLowerStatement'` adds
`|yⱼ(t, q)| ≤ C_y` (with `B, A₀` depending on `C_y`); it follows from (KP-lo)
(`weakBckwdsDevStaticConeBaseMomentLower'_of_unprimed`), and (KP) follows from (KP-lo′),
(KP-up) and the existing leaf (FC) `WeakBckwdsDevStaticConeFarCoordStatement` used at the
slice `s₀ = t` (`weakBckwdsDevStaticConeFarKernelPersist_of_children'`). No guarded statement
(SC, FX, WC1/2, PW-*, K′, D, D-K, K1(-a), `LemWeakBckwdsPseudo`) is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

variable (E) in
/-- **(KP-lo′): base-kernel moments about far, off-axis points persist backward** (Bamler III,
lines 7186–7199, 7270–7277). As (KP-lo), with the extra hypothesis `|yⱼ(t, q)| ≤ C_y` on the
point `q` (and `B, A₀` depending on `C_y`).

*Why true.* Along a sub-subsequence the rows `𝔽`-converge on `[-131, -1]` to the static split
cone and `qₖ → q∞` with `|y∞(q∞)| ≤ C_y` and `d(q∞, centre) ≥ A₀ - C`, so the cone radius of
`q∞` is at least `√((A₀ - C)² - C_y²)`: for `A₀ ≥ A₀(C_y)` a ball of radius `≫ 1` about `q∞`
is flat, static and in the regular part, where the worldline of `qₖ` converges smoothly. On
the static cone `ν_{x∞; s₀} = ∫ H_{t∞ - s₀}(w, ·) dν_{x∞; t∞}(w)` and `Δ d_w² ≤ 2n` give
`∫ d(q∞, ·) dν_{x∞; s₀} ≥ ∫ d(q∞, ·) dν_{x∞; t∞} - √(262 n)`, so `B = √(262 n) + 1`.
*Refute note:* static flat `ℝⁿ`, linear `y`: `B = 0`. -/
def WeakBckwdsDevStaticConeBaseMomentLowerStatement' : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      A₀ ≤ (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) ≤ D' →
      (∀ j, |y (L.subsequence k) j (t (L.subsequence k)) q| ≤ Cy) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) - B ≤
        ∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)

/-- **(KP-lo′) is no stronger than (KP-lo).** -/
theorem weakBckwdsDevStaticConeBaseMomentLower'_of_unprimed
    (h : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL _Cy
  obtain ⟨B, A₀, hB⟩ := h n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨B, A₀, fun D' => ?_⟩
  filter_upwards [hB D'] with k hk s₀ hs₀ q h1 h2 _
  exact hk s₀ hs₀ q h1 h2

/-- **(KP) over (KP-lo′), (KP-up) and (FC).** As
`weakBckwdsDevStaticConeFarKernelPersist_of_children`, with `C₀ = √(2 H_n)`: the `H_n`-centre
`z` of `ν_{x', T; t}` has `∫ d_t(z, ·) dν_{x'; t} ≤ C₀`,
so (FC) at the slice `s₀ = t` gives `|yⱼ(t, z)| ≤ B_FC`, and (KP-lo′) is applied at
`C_y = B_FC`. -/
theorem weakBckwdsDevStaticConeFarKernelPersist_of_children'
    (hlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFC : WeakBckwdsDevStaticConeFarCoordStatement.{u} E) :
    WeakBckwdsDevStaticConeFarKernelPersistStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set C₀ := Real.sqrt (Hn (Module.finrank ℝ E) * 2) with hC₀
  obtain ⟨Bc, Ac, hFC'⟩ := hFC n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  obtain ⟨B₀, A₀, hlo'⟩ := hlo n hdim h2n Y X D ε y U ψ hrows t ht L hL Bc
  obtain ⟨B₁, A₂, hup'⟩ := hup n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  refine ⟨C₀ + B₀ + B₁, max (A₀ + C₀) (max A₂ (max Ac 0)), fun A hA R x' hx' => ?_⟩
  have hA0 : A₀ + C₀ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : A₂ ≤ A := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hA
  have hAc : Ac ≤ A :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hA
  have hApos : 0 ≤ A :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hA
  filter_upwards [hlo' (R + C₀), hup' A hA2 R x' hx', hFC' A hAc R x' hx',
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hlok hupk hfck hx'k hwin s₀ hs₀
  set i := L.subsequence k
  have hts := ht i
  have hat : (X i).kernelStart ≤ t i := by
    linarith [hrows.kernel_start i, hts.2, hwin]
  have htT : t i ≤ (X i).time := by linarith [hts.1]
  obtain ⟨z, hz⟩ := (X i).exists_isHnCenter_of_regular hn (hrows.regular i) hat htT (x' i)
  have hzx' : (∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)))
        ≤ C₀ := by
    have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter (X i) hat (c := z) hz
    have h0 : weakBckwdsDevDist (X i) (t i) z z = 0 := by
      simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]
    rw [h0, zero_add] at h1
    exact h1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith [hts.2]) (Hn_pos _).le))
  have hy : ∀ j, |y i j (t i) z| ≤ Bc :=
    hfck (t i) ⟨by linarith [hts.2], le_rfl⟩ z hzx'
  have hlo_t := le_integral_add_of_weakBckwdsDevKernelFar (X i) hat htT hx'k.2.1 z
  have hup_t := weakBckwdsDevDist_integral_le_add_dist (X i) (hrows.regular i) hat htT
    (X i).data.basepoint (x' i) z
  have hfar_z : A₀ ≤ ∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) := by linarith
  have hnear_z : (∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) ≤ R + C₀ := by linarith [hx'k.1]
  have hL0 := hlok s₀ hs₀ z hfar_z hnear_z hy
  have hU0 := hupk s₀ hs₀ z hzx'
  refine ⟨fun w => -weakBckwdsDevDist (X i) s₀ z w,
    fun a b => abs_neg_weakBckwdsDevDist_sub_le (X i) s₀ z a b, ?_⟩
  simp only [integral_neg]
  linarith

end RicciFlow.Bamler.Structure
