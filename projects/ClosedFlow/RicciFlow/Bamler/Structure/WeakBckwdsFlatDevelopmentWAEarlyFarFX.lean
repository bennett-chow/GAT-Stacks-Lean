/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarTerminal
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseMomentLowerProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevCentreKernelDistProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreCoordBoundProof

/-! # (FX‴-s) and (e12‴-s), PROVED (job J680)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
`Cl_x_p_i_existence` with `t* = T - 133` (lines 7213–7238) and `Cl_x_pp_no_expansion`
(lines 7240–7281).

Target: (FX‴-s) `WeakBckwdsDevStaticConeFarKernelEarlyOfMomentsStatement`
(`WeakBckwdsFlatDevelopmentWAEarlyFarTerminal.lean`), the copy of the frozen route
`weakBckwdsDevStaticConeFarKernel_of_children
  (weakBckwdsDevStaticConeFarKernelPersist_of_children' hKPlo' hKPup fc) fc`
with the far point `x'` far at `T - 133` (early far) instead of at `t`.

* `weakBckwdsDev_eventually_far_of_earlyFar`: the early-far row hypothesis gives the frozen
  (far at `t`) row hypothesis (`weakBckwdsDevKernelFar_of_earlier`, as in
  `weakBckwdsDevFarPoint_of_early`). It feeds the proved leaf (FC)
  `weakBckwdsDevStaticConeFarCoord` (J558) and the lower `W₁` bound at the slice `t`.
* (KP‴) `WeakBckwdsDevStaticConeFarKernelPersistEarlyStatement`: the frozen (KP) with `x'`
  early far. Proved over (KP-lo‴), (KP-up‴) and (FC) by the copy of
  `weakBckwdsDevStaticConeFarKernelPersist_of_children'`. The new input of (KP-lo‴), the early
  separation of the `H_n`-centre `z` of `ν_{x', T; t}`, is `≥ A - √(2 H_n)` by the proved bridge
  `weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar` (J666).
* (FX‴) over (KP‴) and (FC): the copy of `weakBckwdsDevStaticConeFarKernel_of_children`.
* (e12‴-s) `weakBckwdsDevFarCentreEarlyChartEarly_of_farPointEarly`: (e12‴) from (FP‴), the
  copy of `weakBckwdsDevFarCentreEarlyChart_of_children` over the proved (CB-lo), (CB-up) and
  (CB-y); the `H_n`-centre of `ν_{x', T; t}` carries the early separation `≥ A - √(2 H_n)`.

Nothing here uses hstar, `NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA, a spine
box, `d_s|ℛ = d_g`, a single-circle link or time-shift invariance. No frozen statement changes;
the only cited non-generic theorems are the hypothesis-free proved (FC), (CB-lo), (CB-up) and
(CB-y).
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

/-- **Early far rows are far at `t`.** Eventually `D ≥ 133`, so `T - 133` lies in the regular
kernel slab and `T - 133 < t`; `weakBckwdsDevKernelFar_of_earlier` moves the far-ness forward
with the same `A`. -/
theorem weakBckwdsDev_eventually_far_of_earlyFar {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hrows : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {A R : ℝ} {x' : ∀ i, (X i).data.M}
    (hx' : ∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) :
    ∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0 := by
  filter_upwards [hx', hrows.window_tendsto.eventually_ge_atTop 133] with i hi hD
  obtain ⟨hd, hfar, hy⟩ := hi
  have hstart := hrows.kernel_start i
  have hti := ht i
  exact ⟨hd, weakBckwdsDevKernelFar_of_earlier (X i) (hrows.regular i) (by linarith)
    (by linarith [hti.2]) (by linarith [hti.1]) hfar, hy⟩

variable (E) in
/-- **(KP‴) far kernels stay separated back across the slab, early-far form.** The frozen (KP)
`WeakBckwdsDevStaticConeFarKernelPersistStatement` (`WeakBckwdsDevStaticConeFarKernelProof.lean`
:75) with the far point `x'` far at `T - 133` (`WeakBckwdsDevKernelFar (X i) (Tᵢ - 133) A (x' i)`)
instead of at `tᵢ`. Weaker than (KP) (early far-ness gives far-ness at `t` by
`weakBckwdsDev_eventually_far_of_earlyFar`); proved below over (KP-lo‴), (KP-up‴) and (FC). -/
def WeakBckwdsDevStaticConeFarKernelPersistEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
      WeakBckwdsDevKernelFar (X (L.subsequence k)) s₀ (A / 2 - B) (x' (L.subsequence k))

/-- **(KP‴) over (KP-lo‴), (KP-up‴) and (FC).** Copy of
`weakBckwdsDevStaticConeFarKernelPersist_of_children'` with `C₀ = √(2 H_n)`: the `H_n`-centre
`z` of `ν_{x', T; t}` has `∫ d_t(z, ·) dν_{x'; t} ≤ C₀`, so (FC) at the slice `t` gives
`|yⱼ(t, z)| ≤ B_FC`, the early separation of `z` is `≥ A - C₀ ≥ A₀`
(`weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`), and (KP-lo‴) is applied at
`C_y = B_FC`. -/
theorem weakBckwdsDevStaticConeFarKernelPersistEarly_of_children
    (hlo : WeakBckwdsDevStaticConeBaseMomentLowerEarlyStatement.{u} E)
    (hup : WeakBckwdsDevStaticConeFarMomentUpperEarlyStatement.{u} E)
    (hFC : WeakBckwdsDevStaticConeFarCoordStatement.{u} E) :
    WeakBckwdsDevStaticConeFarKernelPersistEarlyStatement.{u} E := by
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
  have hx't := weakBckwdsDev_eventually_far_of_earlyFar hrows ht hx'
  filter_upwards [hlo' (R + C₀), hup' A hA2 R x' hx', hFC' A hAc R x' hx't,
    L.strictMono.tendsto_atTop.eventually hx't,
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 133)]
    with k hlok hupk hfck hx'k hx'e hwin s₀ hs₀
  set i := L.subsequence k
  have hts := ht i
  have hstart := hrows.kernel_start i
  have hat : (X i).kernelStart ≤ t i := by linarith [hts.2]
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
  have hearly_z : A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X i) (t i) z := by
    have he := weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X i) (hrows.regular i)
      (by linarith) (by linarith [hts.2]) htT hx'e.2.1 hzx'
    linarith
  have hnear_z : (∫ w, weakBckwdsDevDist (X i) (t i) z w
      ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) ≤ R + C₀ := by linarith [hx'k.1]
  have hL0 := hlok s₀ hs₀ z hfar_z hearly_z hnear_z hy
  have hU0 := hupk s₀ hs₀ z hzx'
  refine ⟨fun w => -weakBckwdsDevDist (X i) s₀ z w,
    fun a b => abs_neg_weakBckwdsDevDist_sub_le (X i) s₀ z a b, ?_⟩
  simp only [integral_neg]
  linarith

/-- **(FX‴) over (KP‴) and (FC).** Copy of `weakBckwdsDevStaticConeFarKernel_of_children`:
`B = max (B_KP + C) (max B_FC C)`, `A₁ = max A₁_KP A₁_FC`; (FC) is fed the far-at-`t` row
hypothesis from `weakBckwdsDev_eventually_far_of_earlyFar`. -/
theorem weakBckwdsDevStaticConeFarKernelEarly_of_children
    (hP : WeakBckwdsDevStaticConeFarKernelPersistEarlyStatement.{u} E)
    (hY : WeakBckwdsDevStaticConeFarCoordStatement.{u} E) :
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨B₁, A₁, hP'⟩ := hP n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨B₂, A₂, hY'⟩ := hY n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  refine ⟨max (B₁ + C) (max B₂ C), max A₁ A₂, fun A hA R x' hx' => ?_⟩
  have hB1 : B₁ + C ≤ max (B₁ + C) (max B₂ C) := le_max_left _ _
  have hB2 : B₂ ≤ max (B₁ + C) (max B₂ C) := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : C ≤ max (B₁ + C) (max B₂ C) := (le_max_right _ _).trans (le_max_right _ _)
  have hx't := weakBckwdsDev_eventually_far_of_earlyFar hrows ht hx'
  filter_upwards [hP' A (le_trans (le_max_left _ _) hA) R x' hx',
    hY' A (le_trans (le_max_right _ _) hA) R x' hx't,
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hfar hcoord hx'k hwin s₀ hs₀ z hz
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1, hwin]
  have hsT : s₀ ≤ (X (L.subsequence k)).time := by linarith [hs₀.2, hts.1]
  have hlo := le_integral_add_of_weakBckwdsDevKernelFar (X (L.subsequence k)) has hsT
    (hfar s₀ hs₀) z
  have hup := weakBckwdsDevDist_integral_le_add_dist (X (L.subsequence k))
    (hrows.regular _) has hsT (X (L.subsequence k)).data.basepoint (x' (L.subsequence k)) z
  exact ⟨by linarith, by linarith [hx'k.1], fun j => (hcoord s₀ hs₀ z hz j).trans hB2⟩

/-- **(FX‴-s) PROVED.** (FX‴) from (KP-lo‴) and (KP-up‴), with the proved hypothesis-free (FC)
`weakBckwdsDevStaticConeFarCoord` (J558). -/
theorem weakBckwdsDevStaticConeFarKernelEarly_of_moments :
    WeakBckwdsDevStaticConeFarKernelEarlyOfMomentsStatement.{u} E := fun hlo hup =>
  weakBckwdsDevStaticConeFarKernelEarly_of_children
    (weakBckwdsDevStaticConeFarKernelPersistEarly_of_children hlo hup
      weakBckwdsDevStaticConeFarCoord)
    weakBckwdsDevStaticConeFarCoord

/-! ## (e12‴-s): (e12‴) from (FP‴) -/

/-- **(e12‴-s) PROVED.** Copy of `weakBckwdsDevFarCentreEarlyChart_of_children` (J591's closer
`weakBckwdsDevFarCentreEarlyChart_of_coordBound weakBckwdsDevFarCentreCoordBound`) with (FP‴)
for (FP): the proved (CB-lo) `weakBckwdsDevCentreKernelDistLower` (fed far-ness at `t` from
`weakBckwdsDev_eventually_far_of_earlyFar`), (CB-up) `weakBckwdsDevCentreKernelDistUpper` and
(CB-y) `weakBckwdsDevFarCentreCoordBound`. The new input of (FP‴), the early separation of the
`H_n`-centre `z` of `ν_{x', T; t}`, is `≥ A - √(2 H_n) ≥ A₀`
(`IsHnCenter.mean_distance_le` and `weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`). -/
theorem weakBckwdsDevFarCentreEarlyChartEarly_of_farPointEarly :
    WeakBckwdsDevFarCentreEarlyChartEarlyOfFarPointStatement.{u} E := by
  intro hFP n hdim h2n Y X D ε y U ψ h t ht L hL η₀ hη₀ r₁ hr₁
  obtain ⟨C, hC⟩ := weakBckwdsDevFarCentreCoordBound n hdim h2n Y X D ε y U ψ h t ht
  obtain ⟨lam, δ, hlam, hδ, hδ1, hδη, hblo, hbhi⟩ := exists_wideSlabRescaleParams' hη₀
  obtain ⟨A₀, hA₀⟩ :=
    hFP n hdim h2n Y X D ε y U ψ h t ht L hL C (lam * r₁) (mul_pos hlam hr₁)
  refine ⟨A₀ + Real.sqrt (Hn (Module.finrank ℝ E) * 2), fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hx't := weakBckwdsDev_eventually_far_of_earlyFar h ht hx'
  have hgood : ∀ᶠ i in atTop, ∀ z : (X i).data.M,
      IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time (t i) z →
      A₀ ≤ (∫ w, weakBckwdsDevDist (X i) (t i) z w
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i))) ∧
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X i) (t i) z ∧
      (∫ w, weakBckwdsDevDist (X i) (t i) z w
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * 2) + R ∧
      ∀ j, |y i j (t i) z| ≤ C := by
    filter_upwards [hx't, hx', h.eventually_slice ht,
      hC R x' (hx'.mono fun i hi => ⟨hi.1, hi.2.2⟩),
      h.window_tendsto.eventually_ge_atTop 133] with i hi hie hsl hyi hD
    intro z hz
    have hsq : Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - t i)) ≤
        Real.sqrt (Hn (Module.finrank ℝ E) * 2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ht i).2 (Hn_pos _).le)
    have hreg : Icc (t i) (X i).time ⊆ (X i).domain.regular := fun s hs =>
      h.regular i ⟨hsl.1.trans hs.1, hs.2⟩
    have hmean : (∫ w, weakBckwdsDevDist (X i) (t i) z w
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time (x' i)
          (t i))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - t i)) :=
      IsHnCenter.mean_distance_le (X i).isKernel hsl.1 le_rfl hz
    have hstart := h.kernel_start i
    refine ⟨?_, ?_, ?_, hyi z hz⟩
    · have := weakBckwdsDevCentreKernelDistLower (X i) (t i) A (x' i) z hsl.1 hsl.2 hi.2.1 hz
      linarith
    · have := weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X i) (h.regular i)
        (by linarith) (by linarith [(ht i).2]) hsl.2 hie.2.1 (hmean.trans hsq)
      linarith
    · have := weakBckwdsDevCentreKernelDistUpper (X i) (t i) (x' i) z hsl.1 hsl.2 hreg hz
      linarith [hi.1]
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hφP⟩ :=
    Filter.extraction_of_frequently_atTop ((hσ.eventually hgood).and_frequently hbad)
  choose z hz using fun k => not_forall.mp (hφP k).2
  have hzc : ∀ k, IsHnCenter (X (L.subsequence (φ k))).data.S.base.metric
      (X (L.subsequence (φ k))).kernel (x' (L.subsequence (φ k)))
      (X (L.subsequence (φ k))).time (t (L.subsequence (φ k))) (z k) :=
    fun k => (not_imp.mp (hz k)).1
  obtain ⟨φ', -, hconv⟩ := hA₀ (Real.sqrt (Hn (Module.finrank ℝ E) * 2) + R) φ hφ
    (fun k => t (L.subsequence (φ k))) z
    (fun k => ⟨by linarith [(ht (L.subsequence (φ k))).2], le_rfl⟩)
    (fun k => ((hφP k).1 (z k) (hzc k)).1) (fun k => ((hφP k).1 (z k) (hzc k)).2.1)
    (fun k => ((hφP k).1 (z k) (hzc k)).2.2.1)
    (fun k => ((hφP k).1 (z k) (hzc k)).2.2.2)
  obtain ⟨k, Ψ, hsrc, h0, hctl, -⟩ := (hconv δ hδ hδ1).exists
  obtain ⟨Φ, hΦsrc, hΦ, hband⟩ := wideSlabChartRescale' (X (L.subsequence (φ (φ' k))))
    (Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))))
    lam r₁ δ hlam Ψ hsrc fun s hs => (hctl s hs).1
  refine (not_imp.mp (hz (φ' k))).2 ⟨Φ, hΦsrc, by rw [hΦ, smul_zero, h0],
    fun s hs => ⟨fun w hw v => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hband s hs w hw v
    have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right hblo hv).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hbhi hv)⟩
  · have hlv : lam • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (lam * r₁) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) hlam
    rw [hΦ]
    exact ((hctl s hs).2 _ hlv).trans hδη

end RicciFlow.Bamler.Structure
