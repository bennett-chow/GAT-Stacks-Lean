/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureProofFloor
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloor

/-! # (PW-P) of `Cl_x_pp_no_expansion`: the pole potential on the past region of radius `ϱ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7240–7294; Bamler II, arXiv:2008.09298v2, Section 6 (Theorems 6.45, 6.49) and
`Thm_smooth_convergence` (Theorem 9.31); Bamler I, arXiv:2008.07093v3,
`Prop_Var_location_Ric_bound`.

The target is `WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement`
(`WeakBckwdsDevNoExpansionCurvPastWideProof.lean`): `f(z, Tᵢ - a) ≤ ρ⁻¹` for the pole potential of
the limit rows at ages `a ∈ [σ, 100]` and points `z` with `d_{Tᵢ}(x'ᵢ, z) < ϱ`.

**Route: the region form of 3a-D.** The anchor density floor 3a-D
(`weakBckwdsDevAnchorDensityFloor_of_children`) runs at one fixed point and one fixed relative
time `s₀ ∈ (-1, 0)`. Here the point and the age vary over the region, so its children are
restated in region form:

* **(PW-R)** the radius floor on the region, `WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement`
  (J43; a binder here, never `CurvBall`);
* **(PW-W)** `WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement`: the `W₁` bound of the
  region points against the pole kernel at `Tᵢ - a` (row level; the region form of 3a-D's (W));
* **(LR-PF)** `LimitRowRadiusW1PotentialFloorStatement`: along any limit rows with tolerances
  `→ 0`, points at ages in `[σ, b]` with a radius floor and a `W₁` bound against the pole kernel
  eventually have a uniform potential bound (generic; the varying-age form of 3a-D's
  (P) + (U) + positivity of `v^∞` on `ℛ`).

`weakBckwdsDevNoExpansionCurvPastWidePotential_of_children` proves (PW-P) over the three.

**Relation to `CapturePotential`.** `WeakBckwdsDevNoExpansionCapturePotentialStatement`
(`WeakBckwdsDevNoExpansionCaptureProofFloor.lean`) is a special case: the limit rows' pole kernel,
pole and final time are those of the source rows (`WeakBckwdsRowHyps.limitRow` is reducible), so
(PW-P) at `ϱ = 1`, `z = x'ᵢ` and `a = Tᵢ - tᵢ ∈ [1, 2]` gives it after a sub-subsequence argument
(`weakBckwdsDevNoExpansionCapturePotential_of_widePotential`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (PW-W): the `W₁` bound of the region points against the pole kernel** (Bamler III,
lines 7270–7294; Bamler I `Prop_Var_location_Ric_bound` and the monotonicity of `d_{W₁}` under
the conjugate heat flow). For a row-maximal cone limit `L` and every radius `ϱ` there is `A₀`
such that for `A ≥ A₀`, far points `x'ᵢ`, `σ ∈ (0, 1)` and windows `D > 1` along
`L.subsequence ∘ ξ`, some `D₁` has: eventually in `j`, for the limit rows `Z j`,
`∫ d_{T-a}(z, ·) dν_{p,T; T-a} ≤ D₁` at every age `a ∈ [σ, 100]` and every `z` with
`d_{Tᵢ}(x'ᵢ, z) < ϱ` (`i = L.subsequence (ξ j)`).

*Why true (route).* The integral is `d_{W₁}(δ_z, ν_{p,T; T-a})`, and
`d_{W₁}(δ_z, ν_{p}) ≤ d_{W₁}(δ_z, ν_{z,T; T-a}) + d_{W₁}(ν_{z,T; T-a}, ν_{p,T; T-a})`. The second
term is `≤ d_T(z, p) ≤ ϱ + R` (`IsEvolvingHeatKernel.wassersteinOne_two_poles_mono`, the far
points have `d_T(p, x') ≤ R`). The first is `≤ C(n)` by the location bound of the kernel under a
curvature bound on `B_T(z, 10) × [T - 100, T]` (`kernel_worldline_wasserstein_le_on`), and that
curvature bound holds on `B_T(x', ϱ + 10) × [T - 101, T]` for `A ≥ A₀(ϱ)` by the source's
pseudolocality at an early slice (the route of (PW-R), "after possibly increasing `A'`").
So `D₁ = R + ϱ + C(n)`.

*Refute note.* Static flat rows: the integral is `∫ |z - w| dν ≤ |z - p| + C(n)√a`. `D₁` may
depend on `R`, `ϱ`, `σ` but not on `j`. The kernel is read at `T - a ∈ [T - 100, T - σ]`,
inside the kernel slab once `Dᵢ > 100`; without the curvature control up to `T` near `z` the
kernel of `z` may drift, which is why the far condition enters. -/
def WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement (E : Type uE) [NormedAddCommGroup E]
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
    ∃ D₁ : ℝ, ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < ϱ →
        ∫⁻ w, riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD j).T - a)) z w
          ∂conjugateKernelMeasure (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
            (weakBckwdsDevSlabRows h L hξ hD j).K (weakBckwdsDevSlabRows h L hξ hD j).T
            (weakBckwdsDevSlabRows h L hξ hD j).p ((weakBckwdsDevSlabRows h L hξ hD j).T - a) ≤
          ENNReal.ofReal D₁

variable (E) in
/-- **Child (LR-PF): a potential floor from a radius floor and a `W₁` bound, along limit rows**
(Bamler II, Theorems 6.45, 6.49, 9.31 and 9.58; the varying-age form of 3a-D's (P), (U) and the
positivity of `v^∞` on `ℛ`). Along limit rows `Z` with tolerances `→ 0`, for `σ > 0`, `b`,
`r > 0` and `D₁` there is `ρ > 0` such that eventually in `i`, every point `x` at an age
`a ∈ [σ, b]` with `r_Rm(x, T - a) ≥ r` and `∫ d_{T-a}(x, ·) dν_{p,T; T-a} ≤ D₁` has
`f(x, T - a) ≤ ρ⁻¹` (`f` the pole potential).

*Why true (route).* By contradiction: otherwise a subsequence carries bad points `(x_k, a_k)`
with `f > k`, i.e. `K(p, T; x_k, T - a_k) < (4πσ)^{-n/2} e^{-k} → 0`. Along an `𝔽`-limit
(`limitRowSubseqSlabLimit`) and a subsequence with `a_k → a ∈ [σ, b]`, the `W₁` bound and the
radius floor give a within-`C` limit `x∞ ∈ ℛ` with `𝔱x∞ = -a` (Bamler II Section 6 compactness of
conjugate heat flows at bounded `W₁`-distance, Theorem 9.58; the varying-age form of 3a-D's (P)).
The pole kernels pass to `v^∞(x∞) ≤ c` for every `c > 0` (varying-age (U), the window form
`limitRowWindowDensityPassUpper` is proved), against `v^∞ > 0` on `ℛ` at negative times
(`limitRowStarDensity_pos_of_mem_regularPart`).

*Refute note.* Not vacuous: static flat rows have `f(x, T - a) = |x - p|²/(4a) ≤ D₁'²/(4σ)`.
Without the `W₁` bound it fails (points escaping to infinity); without the radius floor the limit
can be singular, where `v^∞` may vanish. Only eventual bounds are claimed, so the slab
`[T - tolerance⁻¹, T]` contains `[T - b, T - σ]`. `ρ` depends on `Z`, `σ`, `b`, `r`, `D₁`. -/
def LimitRowRadiusW1PotentialFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (σ b r D₁ : ℝ), 0 < σ → 0 < r →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ a ∈ Icc σ b, ∀ x : (Z i).M,
      ENNReal.ofReal r ≤ curvatureRadius (Z i).S x ((Z i).T - a) →
      ∫⁻ w, riemannianEDistOf ((Z i).S.base.metric ((Z i).T - a)) x w
          ∂conjugateKernelMeasure (Z i).S.base.metric (Z i).K (Z i).T (Z i).p
            ((Z i).T - a) ≤ ENNReal.ofReal D₁ →
      kernelPotential (Z i).S.base.metric (Z i).K ((Z i).T - a) (Z i).T (Z i).p x ≤ ρ⁻¹

/-! ## The closure -/

/-- **(PW-P) over (PW-R), (PW-W) and (LR-PF).** For `ϱ`, take `A₀` the larger threshold of (PW-R)
and (PW-W) at `ϱ`. Given `σ` and `ξ`, (PW-R) gives the radius floor `ρ₁` and (PW-W) the `W₁`
bound `D₁` on the region, eventually in `j`; (LR-PF) along the limit rows
`weakBckwdsDevSlabRows` (tolerances `→ 0`) with `b = 100`, `r = ρ₁` turns them into the
potential bound. -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (hF : LimitRowRadiusW1PotentialFloorStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₂, h₂⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨max A₁ A₂, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨D₁, hfl₂⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨ρ, hρ, hfl₃⟩ :=
    hF Y (weakBckwdsDevSlabRows hrows L hξ hD) htol σ 100 ρ₁ D₁ hσ.1 hρ₁
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hfl₁, hfl₂, hfl₃] with j h1 h2 h3 a ha z hz
  exact h3 a ha z (h1 a ha z hz) (h2 a ha z hz)

/-- **CurvPast's potential child (a1-P) over (PW-R), (PW-W) and (LR-PF).** -/
theorem weakBckwdsDevNoExpansionCurvPastPotential_of_wideChildren
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (hF : LimitRowRadiusW1PotentialFloorStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastPotentialStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential
    (weakBckwdsDevNoExpansionCurvPastWidePotential_of_children hrad hW hF)

/-! ## `CapturePotential` is a special case of (PW-P) -/

/-- **`CapturePotential` from (PW-P).** Take (PW-P) at `ϱ = 1` and `σ = 1/2`. If no `G` worked,
a subsequence `ξ` (with windows `D > 1`) would carry `f(x'ᵢ, tᵢ) > j` at `i = L.subsequence (ξ j)`;
(PW-P) along `ξ` at `z = x'ᵢ` (distance `0 < 1`) and age `a = Tᵢ - tᵢ ∈ [1, 2]` bounds it by
`ρ⁻¹` eventually. The limit rows' kernel, pole and final time are the source rows' ones. -/
theorem weakBckwdsDevNoExpansionCapturePotential_of_widePotential
    (hW : WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E) :
    WeakBckwdsDevNoExpansionCapturePotentialStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, hA₀⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL 1
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  by_contra hne
  have hD1 : ∀ᶠ i in atTop, 1 < D (L.subsequence i) :=
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_gt_atTop 1)
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop, ((k : ℝ) <
      kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
        (x' (L.subsequence i))) ∧ 1 < D (L.subsequence i) := by
    intro k
    have h1 : ¬ ∀ᶠ i in atTop,
        kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
          (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
          (x' (L.subsequence i)) ≤ (k : ℝ) := fun hev => hne ⟨_, hev⟩
    rw [Filter.not_eventually] at h1
    exact (h1.mono fun i hi => not_le.mp hi).and_eventually hD1
  obtain ⟨ξ, hξ, hξP⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨ρ, -, hev⟩ := hA₀ A hA R x' hx' (1 / 2) ⟨by norm_num, by norm_num⟩ ξ hξ
    (fun j => (hξP j).2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨k, hk⟩ := exists_nat_gt ρ⁻¹
  set j := max N k with hjdef
  set i := L.subsequence (ξ j) with hidef
  have hage : (X i).time - t i ∈ Icc (1 / 2 : ℝ) 100 :=
    ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
  have hdist : weakBckwdsDevDist (X i) (X i).time (x' i) (x' i) < 1 := by
    unfold weakBckwdsDevDist
    rw [riemannianEDistOf_self]
    norm_num
  have hb := hN j (le_max_left _ _) _ hage (x' i) hdist
  have e : (X i).time - ((X i).time - t i) = t i := by ring
  have hb' : kernelPotential (X i).data.S.base.metric (X i).kernel
      ((X i).time - ((X i).time - t i)) (X i).time (X i).data.basepoint (x' i) ≤ ρ⁻¹ := hb
  rw [e] at hb'
  have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right N k
  linarith [(hξP j).1]

/-! ## (LR-PF) over a varying-age point limit and a varying-time upper pass -/

variable (E) in
/-- **Child (LR-P): point compactness from a `W₁` bound at converging ages** (Bamler II,
Theorems 6.45, 6.49 and 9.58; the varying-age form of 3a-D's (P),
`WeakBckwdsDevAnchorPointLimitStatement`). For an `𝔽`-limit `(φ, R, C)` of limit rows with
tolerances `→ 0`, ages `α k → a > 0`, row points `x k` of a subsequence `κ` with
`r_Rm(x k, T - α k) ≥ r > 0` and `∫ d_{T-α k}(x k, ·) dν_{p,T; T-α k} ≤ D₁`: along a further
subsequence `κ'` the points converge within `C`, at the relative times `-α`, to a point
`x∞ ∈ ℛ` with `𝔱x∞ = -a`.

*Why true (route).* That of (P) (see its docstring), with the fixed time `s₀` replaced by the
converging times `-α k → -a < 0`: the conjugate heat flows `ν_{x k, T - α k}` stay within `W₁`
distance `D₁` of the pole kernels, subconverge within `C` (Theorem 6.45), and the two-sided radius
floor makes the limit the kernel of a point of `ℛ` at time `-a` (Theorem 9.58); the first terms,
whose times may lie outside the slab, are dropped by `κ'`.

*Refute note.* Not vacuous (static flat rows, `x k` the poles, constant ages). For `a > 0` the
times `-α k` lie in `[-tolerance⁻¹, 0)` eventually. -/
def LimitRowRadiusW1PointLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (a r D₁ : ℝ), 0 < a → 0 < r →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ α : ℕ → ℝ, Tendsto α atTop (𝓝 a) →
    ∀ x : ∀ k, (Z (φ (κ k))).M,
      (∀ k, ENNReal.ofReal r ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T - α k)) →
      (∀ k, ∫⁻ w, riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - α k))
          (x k) w ∂conjugateKernelMeasure (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
            (Z (φ (κ k))).T (Z (φ (κ k))).p ((Z (φ (κ k))).T - α k) ≤ ENNReal.ofReal D₁) →
      ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ xinf : R.flow.SpaceTime,
        xinf ∈ R.flow.regularPart ∧ (xinf.time : ℝ) = -a ∧
        LimitRowAlongPointsConverge C (κ ∘ κ') (fun k => -α (κ' k)) (fun k => x (κ' k)) xinf

variable (E) in
/-- **Child (LR-U): upper bounds of the row pole kernels pass to `v^∞`, at converging times**
(Bamler II Theorem 9.31(c); the varying-time form of 3a-D's (U), proved at a fixed time as
`weakBckwdsDevAnchorUpperPass`). For an `𝔽`-limit `(φ, R, C)` of limit rows, row points `x k` of
a subsequence `κ` converging within `C`, at relative times `s k → s₀ < 0`, to `x∞ ∈ ℛ` with
`𝔱x∞ = s₀`: if `K(p, T; x k, T + s k) ≤ c` eventually, then `v^∞(x∞) ≤ c`.

*Why true (route).* As `weakBckwdsDevAnchorUpperPass`: move the convergence to `φ ∘ κ`
(`centredLimitPointsConverge_toSubseq`), then to the window `(s₀ - 1, 0)` of a far tail (the
times `s k` lie in it eventually), and apply `limitRowWindowDensityPassUpper`, which already
reads the kernels at the varying times `(yw k).time`.

*Refute note.* True and not vacuous; `x∞ ∈ ℛ` is needed for the pass, `s₀ < 0` keeps the
kernels off the pole time. -/
def LimitRowUpperPassAlongStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C),
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (s : ℕ → ℝ) (s₀ : ℝ) (x : ∀ k, (Z (φ (κ k))).M)
      (xinf : R.flow.SpaceTime), xinf ∈ R.flow.regularPart → (xinf.time : ℝ) = s₀ → s₀ < 0 →
      Tendsto s atTop (𝓝 s₀) → LimitRowAlongPointsConverge C κ s x xinf →
      ∀ c : ℝ, (∀ᶠ k in atTop, (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (x k)
          ((Z (φ (κ k))).T + s k) ≤ c) →
        limitRowStarDensity R hZ.2.1 xinf ≤ c

/-- **(LR-PF) over (LR-P) and (LR-U).** By contradiction: a subsequence `κ` carries points at
ages `α k ∈ [σ, b]` with the floors and `f > k + 1`; along an `𝔽`-limit and converging ages,
(LR-P) gives `x∞ ∈ ℛ` at time `-a < 0`, the kernels `K ≤ e^{-k-1} (4πσ)^{-n/2} → 0` pass by
(LR-U) to `v^∞(x∞) ≤ c` for every `c > 0`, against `v^∞ > 0` on `ℛ`. -/
theorem limitRowRadiusW1PotentialFloor_of_children
    (hP : LimitRowRadiusW1PointLimitStatement.{u} E)
    (hU : LimitRowUpperPassAlongStatement.{u} E) :
    LimitRowRadiusW1PotentialFloorStatement.{u} E := by
  intro _ Y Z hlim σ b r D₁ hσ hr
  by_contra hne
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop, ∃ a ∈ Icc σ b, ∃ x : (Z i).M,
      ENNReal.ofReal r ≤ curvatureRadius (Z i).S x ((Z i).T - a) ∧
      ∫⁻ w, riemannianEDistOf ((Z i).S.base.metric ((Z i).T - a)) x w
          ∂conjugateKernelMeasure (Z i).S.base.metric (Z i).K (Z i).T (Z i).p
            ((Z i).T - a) ≤ ENNReal.ofReal D₁ ∧
      (k : ℝ) + 1 <
        kernelPotential (Z i).S.base.metric (Z i).K ((Z i).T - a) (Z i).T (Z i).p x := by
    intro k
    have h1 : ¬ ∀ᶠ i in atTop, ∀ a ∈ Icc σ b, ∀ x : (Z i).M,
        ENNReal.ofReal r ≤ curvatureRadius (Z i).S x ((Z i).T - a) →
        ∫⁻ w, riemannianEDistOf ((Z i).S.base.metric ((Z i).T - a)) x w
            ∂conjugateKernelMeasure (Z i).S.base.metric (Z i).K (Z i).T (Z i).p
              ((Z i).T - a) ≤ ENNReal.ofReal D₁ →
        kernelPotential (Z i).S.base.metric (Z i).K ((Z i).T - a) (Z i).T (Z i).p x ≤
          ((k : ℝ) + 1)⁻¹⁻¹ :=
      fun hev => hne ⟨((k : ℝ) + 1)⁻¹, by positivity, hev⟩
    rw [Filter.not_eventually] at h1
    refine h1.mono fun i hi => ?_
    push Not at hi
    obtain ⟨a, ha, x, h1, h2, h3⟩ := hi
    rw [inv_inv] at h3
    exact ⟨a, ha, x, h1, h2, h3⟩
  obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_forall_of_frequently hfreq
  choose α hα x hxr hxw hxf using hκP
  obtain ⟨φ, hφ, R, C, hZ⟩ := limitRowSubseqSlabLimit Y Z hlim κ hκ
  obtain ⟨a, haI, μ, hμ, hαa⟩ := isCompact_Icc.tendsto_subseq (fun k => hα (φ k))
  have ha0 : 0 < a := lt_of_lt_of_le hσ haI.1
  obtain ⟨κ', hκ', xinf, hreg, htime, hconv⟩ := hP Y Z hlim (κ ∘ φ) R C hZ a r D₁ ha0 hr μ hμ
    (fun k => α (φ (μ k))) hαa (fun k => x (φ (μ k))) (fun k => hxr (φ (μ k)))
    (fun k => hxw (φ (μ k)))
  have hpos := limitRowStarDensity_pos_of_mem_regularPart R hZ.2.1 hreg
    (by rw [htime]; linarith)
  have hle : ∀ c : ℝ, 0 < c → limitRowStarDensity R hZ.2.1 xinf ≤ c := by
    intro c hc
    refine hU Y Z hlim (κ ∘ φ) R C hZ (μ ∘ κ') (hμ.comp hκ') (fun k => -α (φ (μ (κ' k))))
      (-a) (fun k => x (φ (μ (κ' k)))) xinf hreg htime (by linarith)
      ((hαa.comp hκ'.tendsto_atTop).neg) hconv c ?_
    set B : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ) with hB
    obtain ⟨N, hN⟩ := exists_nat_gt (-B - Real.log c)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hmk : k ≤ φ (μ (κ' k)) := ((hφ.comp hμ).comp hκ').id_le k
    have hf := hxf (φ (μ (κ' k)))
    have hσα : σ ≤ α (φ (μ (κ' k))) := (hα (φ (μ (κ' k)))).1
    have e1 : (Z (κ (φ (μ (κ' k))))).T + -α (φ (μ (κ' k))) =
        (Z (κ (φ (μ (κ' k))))).T - α (φ (μ (κ' k))) := (sub_eq_add_neg _ _).symm
    change (Z (κ (φ (μ (κ' k))))).K (Z (κ (φ (μ (κ' k))))).p (Z (κ (φ (μ (κ' k))))).T
      (x (φ (μ (κ' k)))) ((Z (κ (φ (μ (κ' k))))).T + -α (φ (μ (κ' k)))) ≤ c
    rw [e1]
    unfold kernelPotential at hf
    rw [sub_sub_cancel] at hf
    rcases le_or_gt ((Z (κ (φ (μ (κ' k))))).K (Z (κ (φ (μ (κ' k))))).p
      (Z (κ (φ (μ (κ' k))))).T (x (φ (μ (κ' k))))
      ((Z (κ (φ (μ (κ' k))))).T - α (φ (μ (κ' k))))) 0 with hK0 | hK0
    · exact hK0.trans hc.le
    have hlogα : B ≤ (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (4 * Real.pi * α (φ (μ (κ' k)))) := by
      rw [hB]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hσα (by positivity))) (by positivity)
    have hNm : (N : ℝ) ≤ (φ (μ (κ' k)) : ℝ) := by exact_mod_cast hk.trans hmk
    have hlog : Real.log ((Z (κ (φ (μ (κ' k))))).K (Z (κ (φ (μ (κ' k))))).p
        (Z (κ (φ (μ (κ' k))))).T (x (φ (μ (κ' k))))
        ((Z (κ (φ (μ (κ' k))))).T - α (φ (μ (κ' k))))) < Real.log c := by
      linarith
    exact ((Real.log_lt_log_iff hK0 hc).1 hlog).le
  linarith [hle _ (half_pos hpos)]

/-- **(PW-P) over (PW-R), (PW-W), (LR-P) and (LR-U).** -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential_of_leaves
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (hP : LimitRowRadiusW1PointLimitStatement.{u} E)
    (hU : LimitRowUpperPassAlongStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWidePotential_of_children hrad hW
    (limitRowRadiusW1PotentialFloor_of_children hP hU)

end RicciFlow.Bamler.Structure
