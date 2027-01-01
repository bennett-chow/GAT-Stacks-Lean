/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceLipProof

/-! # The three local `C¹` leaves over one shared local jet bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2009.03244v2, Theorem 9.31.

The child `WeakBckwdsDevRowSliceQuantityLocalC1Statement' Q` (`WeakBckwdsDevRowSliceLipProof.lean`)
is proved here at the three defects `Q = sliceScalarDefect`, `sliceTraceDefect`,
`sliceBracketDefect` over one shared child, `WeakBckwdsDevRowLocalJetBoundC3Statement'`
(**open**): a uniform `C¹` jet bound, near the slice of the regular point `z`, on the four atoms

* `R(x, T + u)` (`sliceJetScalarAtom`),
* `Δf(x, T + u)` (`sliceJetLaplacianAtom`),
* `|∇f|²(x, T + u)` (`sliceJetGradSqAtom`),
* `f(x, T + u)` (`sliceJetPotentialAtom`),

with `f = -log K - (n/2) log(4πτ)` the kernel potential of the pole. The atoms involve the
spatial jets of `g` up to order 2 and of `K` up to order 2; their `C¹` bound is the bound on the
space-time jets of `g` and `K` one order higher (spatial order 3, plus one time derivative).

Proved here, with no further input: the jet bound is stable under sums, constant multiples and
multiplication by `τ = -u` on the window `u ∈ [t(z) - ρ₀, t(z)] ⊆ [-3, 0]`
(`SliceAtomJetAlong.add`, `.const_mul`, `.tau_mul`), and gives the `C¹` conclusion after
subtracting a row constant (`SliceAtomJetAlong.toC1`, `SliceC1Along.sub_const`). The defects are

* `sliceScalarDefect = τ R`,
* `sliceTraceDefect = τ (R + Δf) - n/2`,
* `sliceBracketDefect = τ (2Δf - |∇f|² + R) + f - (n + W)` with `W = 𝒩_{p,T}(1)` constant in
  `(x, u)`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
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
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Jet bounds along a sequence of rows -/

section Along

variable {Y : ℝ}

/-- **The atom jet bound along a sequence of rows**: eventually in `m`, for every slab time
`σ ∈ [s - ρ₀, s]`, `|a(p m, σ)| ≤ B`, `u ↦ a(p m, u)` has a derivative at `σ` of size `≤ B`,
`a(·, σ)` is `C¹` and `|d_x a(·, σ)(w)| ≤ B |w|_{g(T + σ)}` on the slice ball of radius `ρ₀`. -/
def SliceAtomJetAlong (Zs : ℕ → LimitRow.{u} E Y) (p : ∀ m, (Zs m).M) (s : ℝ)
    (a : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) (B : ℝ≥0) (ρ₀ : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ σ ∈ Icc (s - ρ₀) s,
    |a (Zs m) (p m) σ| ≤ B ∧
    (∃ d : ℝ, HasDerivAt (fun u => a (Zs m) (p m) u) d σ ∧ |d| ≤ B) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun x => a (Zs m) x σ) ∧
    ∀ x ∈ (Zs m).sliceBall (p m) σ ρ₀, ∀ w : TangentSpace 𝓘(ℝ, E) x,
      |mvfderiv 𝓘(ℝ, E) (fun x' => a (Zs m) x' σ) x w| ≤
        B * Real.sqrt (((Zs m).S.base.metric ((Zs m).T + σ)).inner x w w)

/-- **The local `C¹` conclusion along a sequence of rows** (the conclusion of
`WeakBckwdsDevRowSliceQuantityLocalC1Statement'`). -/
def SliceC1Along (Zs : ℕ → LimitRow.{u} E Y) (p : ∀ m, (Zs m).M) (s : ℝ)
    (Q : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) (A : ℝ≥0) (ρ₀ : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ σ ∈ Icc (s - ρ₀) s,
    (∃ d : ℝ, HasDerivAt (fun u => Q (Zs m) (p m) u) d σ ∧ |d| ≤ A) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun x => Q (Zs m) x σ) ∧
    ∀ x ∈ (Zs m).sliceBall (p m) σ ρ₀, ∀ w : TangentSpace 𝓘(ℝ, E) x,
      |mvfderiv 𝓘(ℝ, E) (fun x' => Q (Zs m) x' σ) x w| ≤
        A * Real.sqrt (((Zs m).S.base.metric ((Zs m).T + σ)).inner x w w)

theorem sliceBall_subset_of_le (Z : LimitRow.{u} E Y) (x : Z.M) (σ : ℝ) {ρ ρ' : ℝ}
    (h : ρ ≤ ρ') : Z.sliceBall x σ ρ ⊆ Z.sliceBall x σ ρ' :=
  fun _ hy => lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal h)

variable {Zs : ℕ → LimitRow.{u} E Y} {p : ∀ m, (Zs m).M} {s : ℝ}

/-- Sums of atoms. -/
theorem SliceAtomJetAlong.add {a b : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ} {B₁ B₂ : ℝ≥0}
    {ρ₁ ρ₂ : ℝ} (ha : SliceAtomJetAlong Zs p s a B₁ ρ₁) (hb : SliceAtomJetAlong Zs p s b B₂ ρ₂) :
    SliceAtomJetAlong Zs p s (fun Z x u => a Z x u + b Z x u) (B₁ + B₂) (min ρ₁ ρ₂) := by
  filter_upwards [ha, hb] with m hma hmb σ hσ
  have hσ₁ : σ ∈ Icc (s - ρ₁) s := ⟨by linarith [hσ.1, min_le_left ρ₁ ρ₂], hσ.2⟩
  have hσ₂ : σ ∈ Icc (s - ρ₂) s := ⟨by linarith [hσ.1, min_le_right ρ₁ ρ₂], hσ.2⟩
  obtain ⟨ha0, ⟨da, hda, hdaB⟩, ha1, hag⟩ := hma σ hσ₁
  obtain ⟨hb0, ⟨db, hdb, hdbB⟩, hb1, hbg⟩ := hmb σ hσ₂
  refine ⟨?_, ⟨da + db, hda.add hdb, ?_⟩, ha1.add hb1, fun x hx w => ?_⟩
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add ha0 hb0)
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add hdaB hdbB)
  · have hxa := sliceBall_subset_of_le (Zs m) (p m) σ (min_le_left ρ₁ ρ₂) hx
    have hxb := sliceBall_subset_of_le (Zs m) (p m) σ (min_le_right ρ₁ ρ₂) hx
    rw [mvfderiv_fun_add ((ha1.mdifferentiable one_ne_zero) x)
      ((hb1.mdifferentiable one_ne_zero) x), add_apply]
    push_cast
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hag x hxa w) (hbg x hxb w))

/-- Constant multiples of atoms. -/
theorem SliceAtomJetAlong.const_mul {a : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ} {B : ℝ≥0}
    {ρ : ℝ} (c : ℝ) (ha : SliceAtomJetAlong Zs p s a B ρ) :
    SliceAtomJetAlong Zs p s (fun Z x u => c * a Z x u) (‖c‖₊ * B) ρ := by
  filter_upwards [ha] with m hm σ hσ
  obtain ⟨h0, ⟨d, hd, hdB⟩, h1, hg⟩ := hm σ hσ
  have hc : ((‖c‖₊ : ℝ≥0) : ℝ) = |c| := by simp
  refine ⟨?_, ⟨c * d, hd.const_mul c, ?_⟩, contMDiff_const.mul h1, fun x hx w => ?_⟩
  · rw [NNReal.coe_mul, hc, abs_mul]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg c)
  · rw [NNReal.coe_mul, hc, abs_mul]
    exact mul_le_mul_of_nonneg_left hdB (abs_nonneg c)
  · rw [DifferentialGeometry.mvfderiv_const_mul 𝓘(ℝ, E) c ((h1.mdifferentiable one_ne_zero) x),
      smul_apply, smul_eq_mul, abs_mul, NNReal.coe_mul, hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg x hx w) (abs_nonneg c)

/-- Multiplication by `τ = -u` on a window `[s - ρ, s]` with `-2 ≤ s ≤ 0` and `ρ ≤ 1`. -/
theorem SliceAtomJetAlong.tau_mul {a : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ} {B : ℝ≥0}
    {ρ : ℝ} (ha : SliceAtomJetAlong Zs p s a B ρ) (hs₁ : -2 ≤ s) (hs₂ : s ≤ 0) :
    SliceAtomJetAlong Zs p s (fun Z x u => (-u) * a Z x u) (4 * B) (min ρ 1) := by
  filter_upwards [ha] with m hm σ hσ
  have hσ' : σ ∈ Icc (s - ρ) s := ⟨by linarith [hσ.1, min_le_left ρ 1], hσ.2⟩
  have hσabs : |σ| ≤ 3 := abs_le.2 ⟨by linarith [hσ.1, min_le_right ρ 1], by linarith [hσ.2]⟩
  obtain ⟨h0, ⟨d, hd, hdB⟩, h1, hg⟩ := hm σ hσ'
  have hB : (0 : ℝ) ≤ B := B.coe_nonneg
  have hσ0 := abs_nonneg σ
  refine ⟨?_, ⟨-a (Zs m) (p m) σ + (-σ) * d, ?_, ?_⟩, contMDiff_const.mul h1, fun x hx w => ?_⟩
  · rw [abs_mul, abs_neg]
    push_cast
    nlinarith [abs_nonneg (a (Zs m) (p m) σ)]
  · have h2 := (hasDerivAt_neg σ).mul hd
    convert h2 using 1
    ring
  · push_cast
    calc |-a (Zs m) (p m) σ + -σ * d| ≤ |a (Zs m) (p m) σ| + |σ| * |d| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_neg]
      _ ≤ B + 3 * B := by nlinarith [abs_nonneg d]
      _ = 4 * B := by ring
  · have hx' := sliceBall_subset_of_le (Zs m) (p m) σ (min_le_left ρ 1) hx
    rw [DifferentialGeometry.mvfderiv_const_mul 𝓘(ℝ, E) (-σ)
      ((h1.mdifferentiable one_ne_zero) x), smul_apply, smul_eq_mul,
      abs_mul, abs_neg]
    have hg' := hg x hx' w
    have hsq := Real.sqrt_nonneg (((Zs m).S.base.metric ((Zs m).T + σ)).inner x w w)
    push_cast
    nlinarith [abs_nonneg (mvfderiv 𝓘(ℝ, E) (fun x' => a (Zs m) x' σ) x w)]

/-- An atom jet bound gives the local `C¹` conclusion. -/
theorem SliceAtomJetAlong.toC1 {a : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ} {B : ℝ≥0}
    {ρ : ℝ} (ha : SliceAtomJetAlong Zs p s a B ρ) : SliceC1Along Zs p s a B ρ := by
  filter_upwards [ha] with m hm σ hσ
  obtain ⟨-, hd, h1, hg⟩ := hm σ hσ
  exact ⟨hd, h1, hg⟩

/-- Subtracting a row constant. -/
theorem SliceC1Along.sub_const {Q : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ} {A : ℝ≥0}
    {ρ : ℝ} (hQ : SliceC1Along Zs p s Q A ρ) (c : LimitRow.{u} E Y → ℝ) :
    SliceC1Along Zs p s (fun Z x u => Q Z x u - c Z) A ρ := by
  filter_upwards [hQ] with m hm σ hσ
  obtain ⟨⟨d, hd, hdA⟩, h1, hg⟩ := hm σ hσ
  refine ⟨⟨d, hd.sub_const _, hdA⟩, h1.sub contMDiff_const, fun x hx w => ?_⟩
  rw [mvfderiv_fun_sub ((h1.mdifferentiable one_ne_zero) x) mdifferentiableAt_const,
    mvfderiv_const, sub_zero]
  exact hg x hx w

/-- Pointwise equal quantities. -/
theorem SliceC1Along.congr {Q Q' : (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ} {A : ℝ≥0}
    {ρ : ℝ} (hQ : SliceC1Along Zs p s Q A ρ) (h : ∀ Z x u, Q Z x u = Q' Z x u) :
    SliceC1Along Zs p s Q' A ρ := by
  have : Q = Q' := funext fun Z => funext fun x => funext fun u => h Z x u
  exact this ▸ hQ

end Along

/-! ## The four atoms and the shared child -/

/-- The scalar curvature `R(x, T + u)` of a limit row. -/
def sliceJetScalarAtom (Y : ℝ) (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  metricScalarAt (Z.S.base.metric (Z.T + u)) x

/-- `Δf(x, T + u)`, `f` the kernel potential of the pole. -/
def sliceJetLaplacianAtom (Y : ℝ) (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  sliceLaplacian Z.S.base.metric (Z.T + u)
    (kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p) x

/-- `|∇f|²(x, T + u)`, `f` the kernel potential of the pole. -/
def sliceJetGradSqAtom (Y : ℝ) (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  normGradSqFun (Z.S.base.metric (Z.T + u))
    (kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p) x

/-- The kernel potential `f(x, T + u) = -log K(p, T; x, T + u) - (n/2) log(4π(-u))`. -/
def sliceJetPotentialAtom (Y : ℝ) (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p x

variable (E) in
/-- **Child (generic): a uniform local jet bound on one row atom near the slice of a regular
point.** In the setting of `WeakBckwdsDevRowSliceQuantityLocalC1Statement'`: there are `B ≥ 0` and
`ρ₀ > 0` such that eventually in `m`, for every slab time `σ ∈ [t(z) - ρ₀, t(z)]`,
`|a(p m, σ)| ≤ B`, `u ↦ a(p m, u)` has a derivative at `σ` of size `≤ B`, `a(·, σ)` is `C¹` on
the row manifold and `|d_x a(·, σ)(w)| ≤ B |w|_{g(T + σ)}` for `d_{g(T + σ)}(p m, x) < ρ₀`. -/
def WeakBckwdsDevRowSliceAtomJetStatement'
    (a : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∃ (B : ℝ≥0) (ρ₀ : ℝ), 0 < ρ₀ ∧
      SliceAtomJetAlong (fun m => weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) p
        ((z : R.flow.SpaceTime).time : ℝ) (a Y) B ρ₀

variable (E) in
/-- **Child (J): the shared local jet bound near a regular point.** The atom jet bound
`WeakBckwdsDevRowSliceAtomJetStatement'` for the four atoms `R`, `Δf`, `|∇f|²` and `f`
(`f` the kernel potential of the pole at `T + u`).

*Why true.* `t(z) < 0`, so the window `[T + t(z) - ρ₀, T + t(z)]` lies in the open smooth slab
before the pole time; the pole kernel is positive on the closed connected row there, so `f` is
smooth and the four atoms are smooth in space-time (global `C¹` in `x`). `z ∈ ℛ ⊆ ℛ*`
(`limitRowRegularStar`); on a compact backward parabolic neighbourhood of `z` in `ℛ` the rows
converge smoothly (Bamler II Theorem 9.31: `joint_metric`, `time_vector`, `density_joint`) with a
kernel floor (`density_lower`), so `g`, `g⁻¹`, `K`, `K⁻¹` and their space-time derivatives
(spatial order `≤ 3`, plus one time derivative of the order-`≤ 2` jets) are uniformly bounded
there; the four atoms are polynomials in these jets (and `log K`, `log(-u)` for `f`). For `ρ₀`
small the parabolic ball lies in that neighbourhood (the curvature bound controls the metric
distortion over a time interval of length `ρ₀`). The same input as
`WeakBckwdsDevRowRadialLocalJetBoundStatement'`, one derivative higher; the `R` atom needs no
kernel.

*Refute check.* Static flat rows with a Gaussian pole: `R = 0`, `f = |x|²/(4τ)`,
`Δf = n/(2τ)`, `|∇f|² = |x|²/(4τ²)`; on `τ ∈ [-t(z), -t(z) + ρ₀] ⊆ (0, 3]` and a bounded ball
around a convergent point all four and their first space-time derivatives are bounded. -/
def WeakBckwdsDevRowLocalJetBoundC3Statement' : Prop :=
  WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetScalarAtom ∧
    WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom ∧
    WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom ∧
    WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom

/-! ## The three defects -/

/-- **`τR` is locally `C¹`** over the jet bound of `R`. -/
theorem weakBckwdsDevRowSliceScalarLocalC1'_of_atom
    (hR : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetScalarAtom) :
    WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s) := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ p hκ
    hconv
  obtain ⟨B, ρ, hρ, hA⟩ := hR n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  refine ⟨4 * B, min ρ 1, lt_min hρ one_pos, ?_⟩
  exact ((hA.tau_mul hz.1 hz.2.le).toC1).congr fun _ _ _ => rfl

/-- **`τ(R + Δf) - n/2` is locally `C¹`** over the jet bounds of `R` and `Δf`. -/
theorem weakBckwdsDevRowSliceTraceLocalC1'_of_atoms
    (hR : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetScalarAtom)
    (hL : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom) :
    WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s) := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ p hκ
    hconv
  obtain ⟨B₁, ρ₁, hρ₁, hA₁⟩ := hR n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  obtain ⟨B₂, ρ₂, hρ₂, hA₂⟩ := hL n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  refine ⟨4 * (B₁ + B₂), min (min ρ₁ ρ₂) 1, lt_min (lt_min hρ₁ hρ₂) one_pos, ?_⟩
  exact ((((hA₁.add hA₂).tau_mul hz.1 hz.2.le).toC1).sub_const
    (fun _ => (Module.finrank ℝ E : ℝ) / 2)).congr fun _ _ _ => rfl

/-- **`w - W` is locally `C¹`** over the jet bounds of `R`, `Δf`, `|∇f|²` and `f`. -/
theorem weakBckwdsDevRowSliceBracketLocalC1'_of_atoms
    (hJ : WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E) :
    WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s) := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ p hκ
    hconv
  obtain ⟨B₁, ρ₁, hρ₁, hA₁⟩ := hJ.1 n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  obtain ⟨B₂, ρ₂, hρ₂, hA₂⟩ := hJ.2.1 n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt
    hS hI hIn hcompat z hz κ p hκ hconv
  obtain ⟨B₃, ρ₃, hρ₃, hA₃⟩ := hJ.2.2.1 n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M
    hlt hS hI hIn hcompat z hz κ p hκ hconv
  obtain ⟨B₄, ρ₄, hρ₄, hA₄⟩ := hJ.2.2.2 n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M
    hlt hS hI hIn hcompat z hz κ p hκ hconv
  have hA := ((((hA₂.const_mul 2).add (hA₃.const_mul (-1))).add hA₁).tau_mul hz.1
    hz.2.le).add hA₄
  refine ⟨_, _, lt_min (lt_min (lt_min (lt_min hρ₂ hρ₃) hρ₁) one_pos) hρ₄,
    (hA.toC1.sub_const fun Z => (Module.finrank ℝ E : ℝ) +
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p).congr fun Z x u => ?_⟩
  simp only [LimitRow.sliceBracketDefect, perelmanDifferentialBracket, sliceJetScalarAtom,
    sliceJetLaplacianAtom, sliceJetGradSqAtom, sliceJetPotentialAtom, sliceLaplacian]
  ring

/-- **The three local `C¹` leaves over the shared jet child (J).** -/
theorem weakBckwdsDevRowSliceLocalC1'_of_jet
    (hJ : WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E) :
    WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
        (fun _ Z x s => Z.sliceScalarDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
        (fun _ Z x s => Z.sliceTraceDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
        (fun _ Z x s => Z.sliceBracketDefect x s) :=
  ⟨weakBckwdsDevRowSliceScalarLocalC1'_of_atom hJ.1,
    weakBckwdsDevRowSliceTraceLocalC1'_of_atoms hJ.1 hJ.2.1,
    weakBckwdsDevRowSliceBracketLocalC1'_of_atoms hJ⟩

/-- **The three hDevWA Lip leaves over the shared jet child (J).** -/
theorem weakBckwdsDevRowSliceLocalLip'_of_jet
    (hJ : WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceScalarDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceTraceDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceBracketDefect x s) :=
  let h := weakBckwdsDevRowSliceLocalC1'_of_jet hJ
  ⟨weakBckwdsDevRowSliceScalarLocalLip'_of_C1 h.1,
    weakBckwdsDevRowSliceTraceLocalLip'_of_C1 h.2.1,
    weakBckwdsDevRowSliceBracketLocalLip'_of_C1 h.2.2⟩

end RicciFlow.Bamler.Structure
