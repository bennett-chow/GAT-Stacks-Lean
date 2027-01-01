/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectMassSplit
import RicciFlow.Bamler.Structure.Thm1569LimitDefectContinuity

/-! # Theorem 15.69, (15.71), limit route: the split of (L-init) (J775)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
l.5615–5709 (the vanishing initial value `D(·, s₀) = 0`, l.5620 at `t = h`). Research note:
the project notes, §2 (L-init).

The node `Thm1569LimitDefectInitStatement` (J753, `Thm1569LimitDefectMassSplit.lean`) asks that
`D = thm1569LimitDefectField` tend to `0` at every `z ∈ ℛ_{s₀}` through `ℛ_{(s₀, ·)}`.

## The split

With `τ = 𝔱(x₀) - t`, the chart defect is `Λ = τ A - τ B + τ₀ Dh` (`thm1569LimitTranslationDefect`):
`A = ∂_σ U` (`U` the reproduced value of `v`), `B = ⟨∇f, ∇U⟩`, `Dh = ∂_h u''^∞_h|_{h = s₀}`.
`thm1569ChartRead P` reads a chart quantity `P` at a point of spacetime through the same chosen
chart as `thm1569LimitDefectField`, so `D = read(τA) - read(τB) + read(τ₀ Dh)` holds pointwise
(`thm1569LimitDefectField_eq_pieces`, proved). `thm1569SliceExt φ` is a function `φ` on the slice
`c₀(·, s₀)` read on spacetime (`0` off the slice). The limits at `z` are, with
`Δv = sliceLaplacian` and `⟨∇f, ∇v⟩` on the slice `c₀(·, s₀)`:

* (init-A) `Thm1569InitPieceAStatement`: `τ A → τ₀ Δv(z)` (`U` is `C^{2,1}` up to `s₀`,
  `∂_t U = ΔU`);
* (init-B) `Thm1569InitPieceBStatement`: `τ B → τ₀ ⟨∇f, ∇v⟩(z)` (`∇U → ∇v`, `f` smooth on `ℛ`);
* (init-Dh) `Thm1569InitPieceDStatement`: `τ₀ Dh → τ₀ (⟨∇f, ∇v⟩ - Δv)(z)`, proved
  (`thm1569InitPieceD_of_children`) over
  - (Dh-id) `Thm1569InitPieceDKernelStatement`: `Dh(w) = ∫ (⟨∇f, ∇v⟩ - Δv) K(w; c₀(·, s₀))` for
    `w ∈ ℛ_{(s₀, 0)}` ((K-W-D), `□* K = 0`, Green's identity);
  - (init-P) `Thm1569InitApproxIdentityStatement`: `∫ g K(w; c₀(·, s₀)) → g(z)` for continuous
    compactly supported `g` (approximate identity).

The sum of the limits is `τ₀ (Δv - ⟨∇f, ∇v⟩ + ⟨∇f, ∇v⟩ - Δv)(z) = 0`.

## Results

* `thm1569LimitDefectField_eq_pieces`: the pointwise decomposition (proved);
* `thm1569SliceExt_sub`: the slice reading is additive (proved);
* `thm1569LimitDefectInit_of_children : Thm1569LimitDefectInitStatement E` over (init-A),
  (init-B), (init-Dh);
* `thm1569InitPieceD_of_children`: (init-Dh) over (Dh-id) and (init-P);
* `thm1569LimitDefectInit_of_children'`: (L-init) over (init-A), (init-B), (Dh-id), (init-P).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The pieces -/

section Pieces

variable {I : Set ℝ}

open Classical in
/-- **A chart quantity read on spacetime**: at `z = c(p)`, the value `P c p` for the regular chart
`c` and point `p` chosen as in `thm1569LimitDefectField`; `0` off the regular charts. -/
def thm1569ChartRead (F : MetricFlow.{u} I)
    (P : (c : F.RegularChart) → c.Carrier × c.times → ℝ) (z : F.SpaceTime) : ℝ :=
  if h : ∃ (c : F.RegularChart) (p : c.Carrier × c.times), c.toSpaceTime p = z then
    P h.choose h.choose_spec.choose
  else 0

open Classical in
/-- **A function on the slice `c₀(·, s₀)` read on spacetime** (`0` off the slice). -/
def thm1569SliceExt (F : MetricFlow.{u} I) (c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times)
    (φ : c₀.Carrier → ℝ) (z : F.SpaceTime) : ℝ :=
  if h : ∃ p : c₀.Carrier, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) = z then φ h.choose else 0

/-- The slice reading is additive. -/
theorem thm1569SliceExt_sub (F : MetricFlow.{u} I) (c₀ : F.RegularChart) (s₀ : ℝ)
    (h₀ : s₀ ∈ c₀.times) (φ ψ : c₀.Carrier → ℝ) (z : F.SpaceTime) :
    thm1569SliceExt F c₀ s₀ h₀ (fun p => φ p - ψ p) z =
      thm1569SliceExt F c₀ s₀ h₀ φ z - thm1569SliceExt F c₀ s₀ h₀ ψ z := by
  unfold thm1569SliceExt
  split_ifs <;> simp

/-- **The source `⟨∇f, ∇v⟩ - Δv`** on the slice `c₀(·, s₀)` (`f` the potential of `x₀`). -/
def thm1569InitSource (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) (c₀ : F.RegularChart)
    (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ) : c₀.Carrier → ℝ :=
  fun p => (c₀.metric s₀).inner p
      (gradientFun (c₀.metric s₀)
        (fun q => thm1569Potential F n x₀ (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p)
      (gradientFun (c₀.metric s₀) v p) - sliceLaplacian c₀.metric s₀ v p

/-- **Piece `τ A`**: `τ(s) ∂_σ U(c(q, σ))|_{s}`, `U = thm1569ReproducedValue … v`. -/
def thm1569InitPieceA (F : MetricFlow.{u} I) (x₀ : F.SpaceTime) (c₀ : F.RegularChart) {s₀ : ℝ}
    (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ) (c : F.RegularChart)
    (p : c.Carrier × c.times) : ℝ :=
  ((x₀.time : ℝ) - p.2) * deriv (fun σ => c.chartValue (thm1569ReproducedValue F c₀ h₀ v) σ p.1) p.2

/-- **Piece `τ B`**: `τ(s) ⟨∇f, ∇U⟩_{g_s}(c(q, s))`. -/
def thm1569InitPieceB (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) (c₀ : F.RegularChart)
    {s₀ : ℝ} (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ) (c : F.RegularChart)
    (p : c.Carrier × c.times) : ℝ :=
  ((x₀.time : ℝ) - p.2) *
    (c.metric p.2).inner p.1
      (gradientFun (c.metric p.2)
        (fun q' => thm1569Potential F n x₀ (c.toSpaceTime (q', ⟨p.2, p.2.2⟩))) p.1)
      (gradientFun (c.metric p.2)
        (fun q' => thm1569ReproducedValue F c₀ h₀ v (c.toSpaceTime (q', ⟨p.2, p.2.2⟩))) p.1)

/-- **Piece `τ₀ Dh`**: `τ₀ ∂_h u''^∞_h(c(q, s))|_{h = s₀}`. -/
def thm1569InitPieceD (F : MetricFlow.{u} I) (x₀ : F.SpaceTime) (c₀ : F.RegularChart) (s₀ : ℝ)
    (Wt : ℝ → c₀.Carrier → ℝ) (c : F.RegularChart) (p : c.Carrier × c.times) : ℝ :=
  ((x₀.time : ℝ) - s₀) *
    deriv (fun h => thm1569TransportedValue F c₀ Wt h (c.toSpaceTime (p.1, ⟨p.2, p.2.2⟩))) s₀

/-- **The pointwise decomposition** `D = read(τ A) - read(τ B) + read(τ₀ Dh)`. -/
theorem thm1569LimitDefectField_eq_pieces (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ)
    (Wt : ℝ → c₀.Carrier → ℝ) (z : F.SpaceTime) :
    thm1569LimitDefectField F n x₀ c₀ s₀ h₀ v Wt z =
      thm1569ChartRead F (thm1569InitPieceA F x₀ c₀ h₀ v) z -
        thm1569ChartRead F (thm1569InitPieceB F n x₀ c₀ h₀ v) z +
        thm1569ChartRead F (thm1569InitPieceD F x₀ c₀ s₀ Wt) z := by
  unfold thm1569LimitDefectField thm1569ChartRead
  split_ifs with h
  · simp only [thm1569LimitTranslationDefect, thm1569InitPieceA, thm1569InitPieceB,
      thm1569InitPieceD]
    ring
  · simp

end Pieces

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (init-A): `τ ∂_t U → τ₀ Δv` at the initial slice** (TeX l.5620 at `t = h`). Setting of
`Thm1569LimitDefectInitStatement`. At every `z ∈ ℛ_{s₀}`, `read(τ A)(w) → τ₀ (Δ_{g_{s₀}} v)(z)`
as `w → z` through `ℛ_{(s₀, ·)}` (`Δv` read on the slice `c₀(·, s₀)`, `0` off it).

*Why true.* `U(x) = ∫ v K(x; c₀(·, s₀)) dg_{s₀}` is the heat flow of `v` on `ℛ_{(s₀, 0)}`; at a
regular point the time is an open time of the chosen chart (`mem_openTimes_of_isRegularPoint`),
and the chart lines are worldlines (`thm1560_compat`), so `A = ∂_t U = ΔU` intrinsically. Near
`z`, `U` is `C^{2,1}` up to `t = s₀` with `U(·, s₀) = v`: local parabolic regularity in a chart
around `z` from the approximate identity (Duhamel:
`U(x) - v(x) = ∫_{s₀}^{𝔱(x)} ∫ Δ_{g_s} v K(x; ·, s) dg_s ds`, from
`d/ds ∫ v K(x; ·, s) dg_s = -∫ Δv K` and `ν_{x; s} → δ_x` as `s ↑ 𝔱(x)`). Off `c₀(supp v, s₀)`
(compact), `U` has zero initial data near `z` and its derivatives tend to `0`. `τ → τ₀` because
chart coordinates are continuous on the open chart image. *Model check:* static `ℝⁿ`:
`∂_t (e^{tΔ} v) → Δv`. Est. 150–200. -/
def Thm1569InitPieceAStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart =>
                thm1569ChartRead R.flow (thm1569InitPieceA R.flow x₀ c₀ (interior_subset h₀) v) w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z)
              (𝓝 (((x₀.time : ℝ) - s₀) * thm1569SliceExt R.flow c₀ s₀ (interior_subset h₀)
                (sliceLaplacian c₀.metric s₀ v) z))

variable (E) in
/-- **Child (init-B): `τ ⟨∇f, ∇U⟩ → τ₀ ⟨∇f, ∇v⟩` at the initial slice.** Setting of
`Thm1569LimitDefectInitStatement`. At every `z ∈ ℛ_{s₀}`, `read(τ B)(w) → τ₀ ⟨∇f, ∇v⟩_{g_{s₀}}(z)`
as `w → z` through `ℛ_{(s₀, ·)}` (read on the slice `c₀(·, s₀)`, `0` off it).

*Why true.* `f` is smooth on `ℛ` (`K(x₀; ·) > 0`, `s₀ < 0`), and `∇U → ∇v` locally uniformly at
`s₀` (the `C^{2,1}` regularity of (init-A)); `⟨∇f, ∇U⟩_{g_t}` is invariant under the chart
transitions (local isometries). Off `c₀(supp v, s₀)`, `∇U → 0`. *Model check:* static `ℝⁿ`,
`f = |x|²/4τ`. Est. 80 given the regularity of (init-A). -/
def Thm1569InitPieceBStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart => thm1569ChartRead R.flow
                (thm1569InitPieceB R.flow (Module.finrank ℝ E) x₀ c₀ (interior_subset h₀) v) w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z)
              (𝓝 (((x₀.time : ℝ) - s₀) * thm1569SliceExt R.flow c₀ s₀ (interior_subset h₀)
                (fun p => (c₀.metric s₀).inner p
                  (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow
                    (Module.finrank ℝ E) x₀ (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p)
                  (gradientFun (c₀.metric s₀) v p)) z))

variable (E) in
/-- **Child (init-Dh): `τ₀ ∂_h u''^∞_h|_{s₀} → τ₀ (⟨∇f, ∇v⟩ - Δv)` at the initial slice.** Setting
of `Thm1569LimitDefectInitStatement`. At every `z ∈ ℛ_{s₀}`,
`read(τ₀ Dh)(w) → τ₀ (⟨∇f, ∇v⟩ - Δv)_{g_{s₀}}(z)` as `w → z` through `ℛ_{(s₀, ·)}`.

*Why true.* For `x` at a time in `(s₀, 0)`, (K-W-D) (`thm1569TransportedValueDeriv`) gives
`Dh(x) = ∫ ((∇f·∇v - R v) K(x; c₀(·, s₀)) + v ∂_σ K(x; c₀(·, σ))|_{s₀}) dg_{s₀}`; with
`∂_σ K = -Δ_y K + R K` (`□* K = 0`) and Green's identity
(`integral_mul_sliceLaplacian_kernel_right`), `Dh(x) = ∫ (∇f·∇v - Δv) K(x; c₀(·, s₀)) dg_{s₀}`.
This depends only on `x`. The kernel is an approximate identity at `ℛ_{s₀}` from the future
(Duhamel as in (init-A)), and `∇f·∇v - Δv` is continuous with compact support. *Model check:*
static `ℝⁿ`: `e^{tΔ} φ → φ`. Est. 60 (identity) + 100 (approximate identity). -/
def Thm1569InitPieceDStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart =>
                thm1569ChartRead R.flow (thm1569InitPieceD R.flow x₀ c₀ s₀ Wt) w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z)
              (𝓝 (((x₀.time : ℝ) - s₀) * thm1569SliceExt R.flow c₀ s₀ (interior_subset h₀)
                (thm1569InitSource R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v)
                z))

variable (E) in
/-- **Child (Dh-id): `Dh` is the heat flow of `⟨∇f, ∇v⟩ - Δv`.** Setting of
`Thm1569LimitDefectInitStatement`. For `w ∈ ℛ` at a time in `(s₀, 𝔱(x₀))`,
`read(τ₀ Dh)(w) = τ₀ ∫ (⟨∇f, ∇v⟩ - Δv)(p) K(w; c₀(p, s₀)) dg_{s₀}(p)`.

*Why true.* `w` is regular, so some regular chart contains it, and `τ₀ Dh` at a chart point
depends only on the point. Its time is an open time of the chosen chart
(`mem_openTimes_of_isRegularPoint`), so (K-W-D) (`thm1569TransportedValueDeriv`) applies:
`Dh(w) = ∫ ((∇f·∇v - R v) K(w; c₀(·, s₀)) + v ∂_σ K(w; c₀(·, σ))|_{s₀}) dg_{s₀}`. The kernel
solves the conjugate heat equation in its second variable, `∂_σ K = -Δ_y K + R K`
(`hasDerivAt_chartValue_kernel_right_eq`), and Green's second identity
(`integral_mul_sliceLaplacian_kernel_right`) moves `Δ` onto `v`. *Model check:* static `ℝⁿ`,
`R = 0`. Est. 60–80. -/
def Thm1569InitPieceDKernelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ w : R.flow.regularPart, s₀ < ((w : R.flow.SpaceTime).time : ℝ) →
            ((w : R.flow.SpaceTime).time : ℝ) < x₀.time →
            thm1569ChartRead R.flow (thm1569InitPieceD R.flow x₀ c₀ s₀ Wt) w =
              ((x₀.time : ℝ) - s₀) * ∫ p, thm1569InitSource R.flow (Module.finrank ℝ E) x₀ c₀ s₀
                  (interior_subset h₀) v p *
                R.flow.regularPartHeatKernel w (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
                ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

variable (E) in
/-- **Child (init-P): the kernel is an approximate identity at `ℛ_{s₀}` from the future.** In
the limit setting, for a continuous compactly supported `g` on the chart slice `c₀(·, s₀)`
(`s₀ < 0`, an interior chart time) and `z ∈ ℛ_{s₀}`,
`∫ g(p) K(w; c₀(p, s₀)) dg_{s₀}(p) → g(z)` (`0` if `z` is off the slice) as `w → z` through
`ℛ_{(s₀, ·)}`.

*Why true.* Near `z` take a regular chart `c` around `z` over `[s₀, s₀ + δ]` (open embedding:
`w → z` means chart coordinates converge, in particular `𝔱(w) ↓ s₀`). For `ψ` smooth with compact
support in the chart, time-independent in the chart, Duhamel gives
`∫ ψ K(w; ·, s₀) dg_{s₀} = ∫ ψ K(w; ·, t') dg_{t'} + ∫_{s₀}^{t'} ∫ Δ_{g_s} ψ K(w; ·, s) dg_s ds`
(`d/ds ∫ ψ K(w; ·, s) dg_s = -∫ Δψ K`); let `t' ↑ 𝔱(w)` (`ν_{w; t'} → δ_w`):
`|∫ ψ K(w; ·, s₀) - ψ(w)| ≤ (𝔱(w) - s₀) sup |Δψ|`. With `K ≥ 0`, `∫ K(w; ·) ≤ 1` and
`ψ = 1` near `z`, the mass of `K(w; ·, s₀) dg_{s₀}` concentrates at `z`; continuity of `g`
finishes. Off `c₀(supp g, s₀)` (compact), the same cutoff argument gives `0`.
*Model check:* static `ℝⁿ`: `e^{tΔ} g → g`. Est. 100–150. -/
def Thm1569InitApproxIdentityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < 0 →
        ∀ g : c₀.Carrier → ℝ, Continuous g → HasCompactSupport g →
        ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
          Tendsto (fun w : R.flow.regularPart => ∫ p, g p *
                R.flow.regularPartHeatKernel w (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
                ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
            (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z)
            (𝓝 (thm1569SliceExt R.flow c₀ s₀ (interior_subset h₀) g z))

/-! ## The glue -/

/-- **(L-init) over (init-A), (init-B), (init-Dh)** (J775): `D = read(τ A) - read(τ B) +
read(τ₀ Dh)` pointwise, and the three limits cancel. -/
theorem thm1569LimitDefectInit_of_children
    (hA : Thm1569InitPieceAStatement.{u} E) (hB : Thm1569InitPieceBStatement.{u} E)
    (hD : Thm1569InitPieceDStatement.{u} E) :
    Thm1569LimitDefectInitStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ hs₀ v hv hvc Wt hWt z hz
  have hA' := hA Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ hs₀ v hv hvc z hz
  have hB' := hB Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ hs₀ v hv hvc z hz
  have hD' := hD Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ hs₀ v hv hvc Wt hWt z hz
  have key := (hA'.sub hB').add hD'
  unfold thm1569InitSource at key
  rw [thm1569SliceExt_sub,
    show ∀ a b c : ℝ, a * b - a * c + a * (c - b) = 0 from fun a b c => by ring] at key
  exact key.congr fun w => (thm1569LimitDefectField_eq_pieces R.flow _ x₀ c₀ s₀ _ v Wt w).symm

/-- **(init-Dh) over (Dh-id) and (init-P)** (J775): the source `⟨∇f, ∇v⟩ - Δv` is continuous
(`thm1569PotentialSliceSmooth`, `continuous_inner_gradientFun_of_contMDiff`,
`contMDiff_laplacian_leviCivita`) and supported in `supp v`; near `z` the times are `< 𝔱(x₀)`
(`continuous_time`). -/
theorem thm1569InitPieceD_of_children (hid : Thm1569InitPieceDKernelStatement.{u} E)
    (hP : Thm1569InitApproxIdentityStatement.{u} E) : Thm1569InitPieceDStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ hs₀ v hv hvc Wt hWt z hz
  have hf0 := thm1569PotentialSliceSmooth (E := E) Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc
    c₀ s₀ h₀ hs₀
  have hg : Continuous (thm1569InitSource R.flow (Module.finrank ℝ E) x₀ c₀ s₀
      (interior_subset h₀) v) :=
    (continuous_inner_gradientFun_of_contMDiff (c₀.metric s₀) hf0 hv).sub
      (contMDiff_laplacian_leviCivita (c₀.metric s₀) hv).continuous
  have hgc : HasCompactSupport (thm1569InitSource R.flow (Module.finrank ℝ E) x₀ c₀ s₀
      (interior_subset h₀) v) := by
    refine hvc.mono' fun p hp => ?_
    by_contra hpv
    apply hp
    simp only [thm1569InitSource, sliceLaplacian,
      RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport _ hpv, map_zero,
      (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (c₀.metric s₀))
        (c₀.metric s₀) (notMem_tsupport_iff_eventuallyEq.mp hpv)).1, sub_zero]
  have hlimit := (hP Y Z hlim φ R C hZ hWS c₀ s₀ h₀ (lt_of_lt_of_eq hs₀ hx₀) _ hg hgc z
    hz).const_mul ((x₀.time : ℝ) - s₀)
  refine hlimit.congr' ?_
  have hzt : ((z : R.flow.SpaceTime).time : ℝ) < x₀.time := by rw [hz]; exact hs₀
  have hc : Continuous fun w : R.flow.regularPart => ((w : R.flow.SpaceTime).time : ℝ) :=
    (Bamler.MetricFlow.continuous_time R.flow).comp continuous_subtype_val
  have htime : ∀ᶠ w : R.flow.regularPart in
      𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z,
      ((w : R.flow.SpaceTime).time : ℝ) < x₀.time :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hc.continuousAt.tendsto.eventually (eventually_lt_nhds hzt))
  filter_upwards [htime, self_mem_nhdsWithin] with w hw1 hw0
  exact (hid Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ hs₀ v hv hvc Wt hWt w hw0
    hw1).symm

/-- **(L-init) over (init-A), (init-B), (Dh-id), (init-P)** (J775). -/
theorem thm1569LimitDefectInit_of_children'
    (hA : Thm1569InitPieceAStatement.{u} E) (hB : Thm1569InitPieceBStatement.{u} E)
    (hid : Thm1569InitPieceDKernelStatement.{u} E)
    (hP : Thm1569InitApproxIdentityStatement.{u} E) :
    Thm1569LimitDefectInitStatement.{u} E :=
  thm1569LimitDefectInit_of_children hA hB (thm1569InitPieceD_of_children hid hP)

end RicciFlow.Bamler.Structure
