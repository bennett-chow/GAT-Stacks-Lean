/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTranslationAsymptoticChildren

/-! # Theorem 15.60, the row transplant over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5470–5479 (`u''ⁱ_h`, `eq_uhpp_uh_K`).

The leaf `Thm1560RowDoubleWeakTransplantStatement E` (`Thm1560RowTranslationAsymptoticChildren`)
asks that the doubly tested row differences be, up to `o(1)`, differences of frozen heat-flow
pairings `Qₖ(h) - Qₖ(s₀)`. With `τ = s₁ - s₀`, `Ψ^α_{k,σ} = ψ^α_k c₁(·, σ + τ)` and
`Ψ^β_{k,σ} = ψ^β_k c₀(·, σ)`, let `eₖ,σ` be the density of the pushforward of `w dg_{s₁}` under
`Ψ^α_{k,σ}` against `g_k(Tₖ + σ + τ)` and `fₖ,σ` that of `v dg_{s₀}` under `Ψ^β_{k,σ}` against
`g_k(Tₖ + σ)`. Two pushforward identities give, with no Fubini step,
`∫ w Fₖ(h, ·) dg_{s₁} = Qₖ[eₖ,ₕ, fₖ,ₕ](h)` (`thm1560RowChartPair_integral_eq_frozenPair`); the
frozen data are `eₖ = eₖ,s₀`, `fₖ = fₖ,s₀`, so the defect is exactly
`Qₖ[eₖ,ₕ, fₖ,ₕ](h) - Qₖ[eₖ, fₖ](h)`, bounded by the heat-kernel mass.

The children:

* `RiemannianTransplantDensityStatement` (generic, part (a)): pushforward densities along an
  injective local diffeomorphism, with the Jacobian formula;
* `Thm1560RowTransplantConvergenceStatement` (rows, part (b)): the window `O`, `δ`, the
  conjugate-kernel floor, the local-diffeomorphism property of the row slices, and the
  convergence `eₖ,ₕ → eₖ` in `L¹`, `fₖ,ₕ → fₖ` uniformly, with `k`-uniform bounds;
* `EvolvingHeatKernelPairStabilityStatement` (generic, part (c)): the mass estimate
  `|∫ e₁ P f₁ - ∫ e₀ P f₀| ≤ B ‖e₁ - e₀‖₁ + ε ‖e₀‖₁` for a heat kernel. Proved here
  (`evolvingHeatKernelPairStability`).

Proved here, with no new hypothesis: `thm1560RowChartPair_integral_eq_frozenPair`,
`evolvingHeatKernelPairStability`, `thm1560RowDoubleWeakTransplant_of_children` (the leaf from
(a), (b), (c)) and `thm1560RowDoubleWeakTransplant_of_ab` (the leaf from (a), (b)).

The split differs from the docstring of the leaf in one point: the domination by
`density_lower` is a floor delivered by (b) (it fixes `δ` before `w`), and the kernel-window
inclusion uses `tolerance → 0`, not `hlt` (no point of `ℛ*` at time `s₀` is available when
`v = 0`).

Δ = 1 route: no level-2 premise, no fixed-time nullity, nothing downstream of Prop 16.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Generic transplant -/

/-- `e` is a **transplant** of `w μ` along `ψ` against `ν`: `e` is continuous and
`∫ w (G ∘ ψ) dμ = ∫ e G dν` for every continuous `G`, both sides integrable. -/
def IsMeasureTransplant {N P : Type*} [MeasurableSpace N] [MeasurableSpace P]
    [TopologicalSpace P] (μ : Measure N) (ν : Measure P) (ψ : N → P) (w : N → ℝ)
    (e : P → ℝ) : Prop :=
  Continuous e ∧ ∀ G : P → ℝ, Continuous G →
    Integrable (fun q => w q * G (ψ q)) μ ∧ Integrable (fun x => e x * G x) ν ∧
      ∫ q, w q * G (ψ q) ∂μ = ∫ x, e x * G x ∂ν

/-- The **Jacobian** of `ψ : (N, g_N) → (P, g_P)` at `q`, the ratio of volume forms
`√(det (ψ^* g_P)(bᵢ, bⱼ) / det g_N(bᵢ, bⱼ))` in the basis `b = Module.finBasis` of the model
(independent of the basis). -/
def riemannianTransplantJacobian {F E' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {N P : Type*} [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, F) ∞ N] [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]
    (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N) (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P)
    (ψ : N → P) (q : N) : ℝ :=
  Real.sqrt ((Matrix.of fun i j : Fin (Module.finrank ℝ F) =>
      gP.inner (ψ q) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ q (Module.finBasis ℝ F i))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ q (Module.finBasis ℝ F j))).det /
    (Matrix.of fun i j : Fin (Module.finrank ℝ F) =>
      gN.inner q (Module.finBasis ℝ F i) (Module.finBasis ℝ F j)).det)

/-- **Child (a), generic: transplant densities along an injective local diffeomorphism.**
Source: proof of Theorem 15.60, TeX lines 5476–5479 (the pushforward of the test measures).

Let `(N, g_N)`, `(P, g_P)` be Riemannian manifolds without boundary, `U ⊆ N` open and
`ψ : N → P` smooth and injective on `U` with bijective differential at every point of `U`. For a
continuous compactly supported `w` with `supp w ⊆ U` there is a transplant `e` of `w dvol_{g_N}`
along `ψ` against `dvol_{g_P}` (`IsMeasureTransplant`), supported in `ψ(supp w)`, smooth when
`w` is, with `e(ψ q) J(q) = w(q)` on `U` (`J = riemannianTransplantJacobian`).

*Route (≈ 300 lines).* (1) By the inverse function theorem `ψ|_U` is a local diffeomorphism,
hence open, and injective, so a diffeomorphism `U ≅ ψ(U)` onto an open set. (2) Put
`e = (w / J) ∘ (ψ|_U)⁻¹` on `ψ(U)` and `0` elsewhere; `J > 0` and `J` is smooth on `U`
(continuity of `mfderiv` and of the metric coefficients), `supp w` is compact in `U`, so `e` is
continuous (smooth if `w` is) and `supp e ⊆ ψ(supp w)` (a compact, hence closed, set).
(3) The identity is the change of variables in charts: cover `supp w` by finitely many chart
domains, split `w` by a partition of unity, and on each piece use the chart densities
`√det g` (`chartDensity_pullback_eq_abs_det_jacobian`, `riemannianVolumeMeasure` and
`integral_image_eq_integral_abs_det_fderiv_smul`); the ratio of the two chart densities after
pulling back is `J`.

*Refute pass.* Vacuity: none (`U = ∅`, `w = 0`, `e = 0`). Dimensions: a bijective differential
forces `dim N = dim P` at points of `U`, so no singular pushforward occurs; if `U = ∅` then
`w = 0`. Junk: `ψ` is only assumed smooth on `U`, but `w (G ∘ ψ)` vanishes off `supp w ⊆ U`, so
it is continuous and compactly supported; `mfderiv` is only evaluated on `U`. The Jacobian
quotient has positive denominator (Gram matrix of a basis). Verdict: true; generic. -/
def RiemannianTransplantDensityStatement.{uF, uE', uN, uP} : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (E' : Type uE') [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (P : Type uP) [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ, E') ∞ P]
    [T2Space P] [SigmaCompactSpace P]
    (gN : SmoothRiemannianMetric 𝓘(ℝ, F) N) (gP : SmoothRiemannianMetric 𝓘(ℝ, E') P)
    (ψ : N → P) (U : Set N), IsOpen U → ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ ψ U → InjOn ψ U →
    (∀ q ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') ψ q)) →
    ∀ w : N → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ U →
    ∃ e : P → ℝ, IsMeasureTransplant (riemannianVolumeMeasure 𝓘(ℝ, F) N gN)
        (riemannianVolumeMeasure 𝓘(ℝ, E') P gP) ψ w e ∧
      tsupport e ⊆ ψ '' tsupport w ∧
      (ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ w → ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ e) ∧
      ∀ q ∈ U, e (ψ q) * riemannianTransplantJacobian gN gP ψ q = w q

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (c), generic: stability of a heat-flow pairing.** Source: the last estimate of the
leaf's route (`mass`, `∫ K dg = 1`). For a heat kernel on a compact manifold, `a ≤ s < t ≤ b`,
continuous `e₁, e₀, f₁, f₀` with `|f₁| ≤ B` and `|f₁ - f₀| ≤ ε`,
`|∫ e₁ P_{s,t} f₁ dg_t - ∫ e₀ P_{s,t} f₀ dg_t| ≤ B ∫ |e₁ - e₀| dg_t + ε ∫ |e₀| dg_t`.

*Route.* `|P_{s,t} φ| ≤ sup |φ|` by positivity and `mass`; `P_{s,t}` is linear
(`integrableEarlier`); split `e₁ P f₁ - e₀ P f₀ = (e₁ - e₀) P f₁ + e₀ P (f₁ - f₀)`.

*Refute pass.* Vacuity: none. Junk: `kernelEvolution` is the kernel integral since `t ≠ s`;
all integrands are continuous on a compact manifold. Signs: `B, ε ≥ 0` are forced by the
hypotheses when `M ≠ ∅`; for `M = ∅` both sides are `0`. Verdict: true; generic; proved below. -/
def EvolvingHeatKernelPairStabilityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (a b s t : ℝ),
    IsEvolvingHeatKernel g a b K → a ≤ s → s < t → t ≤ b →
    ∀ (e₁ e₀ f₁ f₀ : M → ℝ) (B ε : ℝ), Continuous e₁ → Continuous e₀ → Continuous f₁ →
    Continuous f₀ → (∀ y, |f₁ y| ≤ B) → (∀ y, |f₁ y - f₀ y| ≤ ε) →
    |(∫ x, e₁ x * kernelEvolution g K s f₁ t x ∂sliceVolume g t) -
        ∫ x, e₀ x * kernelEvolution g K s f₀ t x ∂sliceVolume g t| ≤
      B * ∫ x, |e₁ x - e₀ x| ∂sliceVolume g t + ε * ∫ x, |e₀ x| ∂sliceVolume g t

/-! ## Row slices -/

/-- The slice of a local map at chart time `σ`, `q ↦ m(c(q, σ))` (the pole off the chart
times). -/
def thm1560RowSliceMap {Y : ℝ} (X : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (m : F.SpaceTime → X.M) (c : F.RegularChart) (σ : ℝ) (q : c.Carrier) : X.M :=
  open scoped Classical in
  if h : σ ∈ c.times then m (c.toSpaceTime (q, ⟨σ, h⟩)) else X.p

theorem thm1560RowSliceMap_of_mem {Y : ℝ} (X : LimitRow.{u} E Y) {I : Set ℝ}
    {F : MetricFlow.{u} I} (m : F.SpaceTime → X.M) (c : F.RegularChart) {σ : ℝ}
    (hσ : σ ∈ c.times) (q : c.Carrier) :
    thm1560RowSliceMap X m c σ q = m (c.toSpaceTime (q, ⟨σ, hσ⟩)) := by
  simp only [thm1560RowSliceMap, dite_eq_left hσ]

variable (E) in
/-- **Child (b), rows: the transplant window and the convergence of the transplants.** Source:
proof of Theorem 15.60, TeX lines 5470–5479. Same binders as
`Thm1560RowDoubleWeakTransplantStatement`. Write `τ = s₁ - s₀`, `Xₖ = Z (φ (κ k))`,
`Ψ^α_{k,σ} = ψ^α_k c₁(·, σ + τ)`, `Ψ^β_{k,σ} = ψ^β_k c₀(·, σ)` (`thm1560RowSliceMap`).

There are an open `O ∋ p₁` with compact closure and `δ > 0`, `s₁ + δ < 0`, such that: the times
`σ ∈ [s₀ - δ, s₀ + δ]` are chart times (`σ ∈ I'₀`, `σ + τ ∈ I'₁`); a floor
`c ≤ Kₖ(pₖ, Tₖ; Ψ^α_{k,s₀}(q), Tₖ + σ + τ)` holds for `q ∈ cl O`, `σ` in the window, large `k`;
for large `k` and `σ` in the window, `Ψ^α_{k,σ}` (on an open `U ⊇ cl O`) and `Ψ^β_{k,σ}` (on an
open `U ⊇ supp v`) are smooth, injective, with bijective differential; and for every test
function `w` in `O` and any families `eₖ,σ`, `fₖ,σ` which are, for large `k` and `σ` in the
window, the transplants (supported in the images; `fₖ,σ` smooth), there are `B, G₁ ≥ 0` with
`|eₖ,σ|, |fₖ,σ| ≤ B`, `|∇fₖ,s₀|_{g_k(Tₖ + σ)} ≤ G₁`, and for each `h` in the open window
`∫ |eₖ,s₀| dg_k(Tₖ + h + τ) ≤ B`, `∫ |eₖ,ₕ - eₖ,s₀| dg_k(Tₖ + h + τ) → 0`, `fₖ,ₕ → fₖ,s₀`
uniformly.

*Route (≈ 350 lines).* Choose `O` with `c₁(cl O, s₁) ⊆ W_α` compact, and `δ` by the tube lemma
(`regularChart_eventually_forall_toSpaceTime_mem`) with `c₁(cl O, σ + τ) ⊆ W_α`,
`c₀(supp v, σ) ⊆ W_β` and `δ ≤ η` from `density_lower` on `c₁(cl O, s₁)` (the floor).
Smoothness: `eventually_slice_smooth`; injectivity: `eventually_injOn`; bijective differential:
`c.dim = dim E` (`limitRowStarDim`, through `p₁` and a point of `supp v`) and the uniform
convergence `(Ψ_{k,σ})^* g_k → g^∞_{σ}` (`joint_metric`), positive definite. Uniqueness of
continuous transplants (open positivity of the volume) identifies `eₖ,σ`, `fₖ,σ` with
`(w / J) ∘ Ψ⁻¹`, `(v / J) ∘ Ψ⁻¹` (child (a)). Since `Ric = 0` on `ℛ_{(a,0)}`
(`Thm1560RicciFlatOn`) the chart metrics are constant in `σ`, so the Jacobians tend to `1`
uniformly in `σ` (`joint_metric`), and `time_vector` (`ψ_* ∂_t - ∂_t → 0`) makes
`Ψ_{k,s₀}⁻¹ ∘ Ψ_{k,h}` tend to the identity uniformly on `cl O`, resp. `supp v`; the uniform
continuity of `w`, `v` gives the convergences, and the `C¹` convergence gives `G₁`.

*Refute pass.* Vacuity: none (the families exist by child (a) and the third clause). Junk: the
slices are read at chart times only (second clause); off the images the transplants vanish;
`v = 0` gives `fₖ,σ = 0` and `U = ∅`. Quantifier order: `O`, `δ`, the floor before `w`; `B, G₁`
after the families but before `k`; `h` before `k` (no uniformity in `h`). The floor is at the
frozen point `Ψ^α_{k,s₀}(q) = ψ^α_k c₁(q, s₁)` at shifted times, the shape of `density_lower`.
Verdict: true; not generic. -/
def Thm1560RowTransplantConvergenceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ A.dom α →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β} →
          ∃ O : Set c₁.Carrier, IsOpen O ∧ p₁ ∈ O ∧ IsCompact (closure O) ∧
          ∃ δ : ℝ, 0 < δ ∧ s₁ + δ < 0 ∧
          (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ ∈ c₀.times ∧ σ + (s₁ - s₀) ∈ c₁.times) ∧
          (∃ cK : ℝ, 0 < cK ∧ ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ q ∈ closure O,
            cK ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
              (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ s₁ q)
              ((Z (φ (κ k))).T + σ + (s₁ - s₀))) ∧
          (∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
            (∃ U : Set c₁.Carrier, IsOpen U ∧ closure O ⊆ U ∧
              ContMDiffOn (𝓡 c₁.dim) 𝓘(ℝ, E) ∞
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) U ∧
              InjOn (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) U ∧
              ∀ q ∈ U, Function.Bijective (mfderiv (𝓡 c₁.dim) 𝓘(ℝ, E)
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) q)) ∧
            (∃ U : Set c₀.Carrier, IsOpen U ∧ tsupport v ⊆ U ∧
              ContMDiffOn (𝓡 c₀.dim) 𝓘(ℝ, E) ∞
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) U ∧
              InjOn (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) U ∧
              ∀ p ∈ U, Function.Bijective (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E)
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) p))) ∧
          ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
            tsupport w ⊆ O → ∀ e f : ∀ k, ℝ → (Z (φ (κ k))).M → ℝ,
            (∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
              IsMeasureTransplant (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁))
                (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀)))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) w (e k σ) ∧
              tsupport (e k σ) ⊆
                thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) '' tsupport w ∧
              IsMeasureTransplant (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
                (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) v (f k σ) ∧
              tsupport (f k σ) ⊆ thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ '' tsupport v ∧
              ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f k σ)) →
            ∃ B G₁ : ℝ, 0 ≤ B ∧ 0 ≤ G₁ ∧
              (∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ x,
                |e k σ x| ≤ B ∧ |f k σ x| ≤ B) ∧
              (∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ z,
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)).inner z
                  (gradientFun ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) (f k s₀) z)
                  (gradientFun ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) (f k s₀) z)
                  ≤ G₁ ^ 2) ∧
              ∀ h ∈ Ioo (s₀ - δ) (s₀ + δ),
                (∀ᶠ k in atTop, ∫ x, |e k s₀ x|
                  ∂sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + h + (s₁ - s₀))
                  ≤ B) ∧
                Tendsto (fun k => ∫ x, |e k h x - e k s₀ x|
                  ∂sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + h + (s₁ - s₀)))
                  atTop (𝓝 0) ∧
                ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y, |f k h y - f k s₀ y| ≤ ε

/-! ## Proved pieces -/

/-- **Child (c) holds: the stability of a heat-flow pairing.** -/
theorem evolvingHeatKernelPairStability : EvolvingHeatKernelPairStabilityStatement.{u} E := by
  intro _ M _ _ _ _ _ g K a b s t hK has hst htb e₁ e₀ f₁ f₀ B ε he₁ he₀ hf₁ hf₀ hB hε
  have : BorelSpace M := ⟨rfl⟩
  have hts : t ≠ s := ne_of_gt hst
  have : IsFiniteMeasureOnCompacts (sliceVolume g t) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hInt : ∀ φ : M → ℝ, Continuous φ → Integrable φ (sliceVolume g t) := fun φ hφ =>
    integrableOn_univ.mp (hφ.continuousOn.integrableOn_compact isCompact_univ)
  -- `|P φ| ≤ sup |φ|`
  have hP : ∀ φ : M → ℝ, Continuous φ → ∀ C : ℝ, (∀ y, |φ y| ≤ C) → ∀ x,
      |kernelEvolution g K s φ t x| ≤ C := by
    intro φ hφ C hC x
    rw [kernelEvolution, ite_eq_right hts]
    have hint : Integrable (fun y => K x t y s * C) (sliceVolume g s) :=
      hK.integrableEarlier s t has hst htb x (fun _ => C) continuous_const
    have hmass := hK.mass s t has hst htb x
    calc |∫ y, K x t y s * φ y ∂sliceVolume g s|
        ≤ ∫ y, K x t y s * C ∂sliceVolume g s := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
          have hpos := (hK.positive s t has hst htb x y).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
          exact mul_le_mul_of_nonneg_left (hC y) hpos
      _ = C := by rw [integral_mul_const, hmass, one_mul]
  -- continuity of `P φ`
  have hPc : ∀ φ : M → ℝ, Continuous φ → Continuous (kernelEvolution g K s φ t) := by
    intro φ hφ
    have h := (hK.smoothPositiveTimeData s ⟨has, hst.trans_le htb⟩ φ hφ).continuousOn
    exact h.comp_continuous (Continuous.prodMk_right t) fun x => ⟨⟨hst, htb⟩, mem_univ x⟩
  -- linearity
  have hlin : ∀ x, kernelEvolution g K s f₁ t x - kernelEvolution g K s f₀ t x =
      kernelEvolution g K s (fun y => f₁ y - f₀ y) t x := by
    intro x
    simp only [kernelEvolution, ite_eq_right hts]
    rw [← integral_sub (hK.integrableEarlier s t has hst htb x f₁ hf₁)
      (hK.integrableEarlier s t has hst htb x f₀ hf₀)]
    congr 1
    ext y
    ring
  have hP₁ : ∀ x, |kernelEvolution g K s f₁ t x| ≤ B := hP f₁ hf₁ B hB
  have hD : ∀ x, |kernelEvolution g K s f₁ t x - kernelEvolution g K s f₀ t x| ≤ ε := by
    intro x
    rw [hlin]
    exact hP _ (hf₁.sub hf₀) ε hε x
  have hc₁ := hPc f₁ hf₁
  have hc₀ := hPc f₀ hf₀
  have i1 : Integrable (fun x => e₁ x * kernelEvolution g K s f₁ t x) (sliceVolume g t) :=
    hInt _ (he₁.mul hc₁)
  have i0 : Integrable (fun x => e₀ x * kernelEvolution g K s f₀ t x) (sliceVolume g t) :=
    hInt _ (he₀.mul hc₀)
  have ia : Integrable (fun x => (e₁ x - e₀ x) * kernelEvolution g K s f₁ t x)
      (sliceVolume g t) := hInt _ ((he₁.sub he₀).mul hc₁)
  have ib : Integrable (fun x => e₀ x *
      (kernelEvolution g K s f₁ t x - kernelEvolution g K s f₀ t x)) (sliceVolume g t) :=
    hInt _ (he₀.mul (hc₁.sub hc₀))
  have key : (∫ x, e₁ x * kernelEvolution g K s f₁ t x ∂sliceVolume g t) -
      ∫ x, e₀ x * kernelEvolution g K s f₀ t x ∂sliceVolume g t =
      (∫ x, (e₁ x - e₀ x) * kernelEvolution g K s f₁ t x ∂sliceVolume g t) +
        ∫ x, e₀ x * (kernelEvolution g K s f₁ t x - kernelEvolution g K s f₀ t x)
          ∂sliceVolume g t := by
    rw [← integral_sub i1 i0, ← integral_add ia ib]
    congr 1
    ext x
    ring
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hInt _ (he₁.sub he₀).abs).const_mul B)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hP₁ x) (abs_nonneg _)
  · rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hInt _ he₀.abs).const_mul ε)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD x) (abs_nonneg _)

/-- **The doubly tested row quantity is a frozen pairing of the transplants.** At chart times
`h ∈ I'₀`, `h + τ ∈ I'₁` inside the kernel window, if `e` is the transplant of `w μ₁` along
`Ψ^α = mα c₁(·, h + τ)` against `g(T + h + τ)` and `f` that of `v μ₀` along `Ψ^β = mβ c₀(·, h)`
against `g(T + h)`, then `q ↦ w(q) F(h, q)` is integrable and
`∫ w F(h, ·) dμ₁ = ∫ e P_{T + h, T + h + τ} f dg(T + h + τ)`. Two pushforward identities: in
`p` against the kernel, then in `q` against the heat flow; no Fubini step. -/
theorem thm1560RowChartPair_integral_eq_frozenPair {Y : ℝ} (X : LimitRow.{u} E Y)
    {I : Set ℝ} {F : MetricFlow.{u} I} (mα mβ : F.SpaceTime → X.M) (c₁ c₀ : F.RegularChart)
    (v : c₀.Carrier → ℝ) (μ₀ : Measure c₀.Carrier) (μ₁ : Measure c₁.Carrier)
    (w : c₁.Carrier → ℝ) {h τ : ℝ} (hh₀ : h ∈ c₀.times) (hh₁ : h + τ ∈ c₁.times)
    (hτ : 0 < τ) (hs : splittingStart X.T X.tolerance 1 ≤ X.T + h)
    (ht : X.T + h + τ ≤ X.T) {e f : X.M → ℝ}
    (he : IsMeasureTransplant μ₁ (sliceVolume X.S.base.metric (X.T + h + τ))
      (thm1560RowSliceMap X mα c₁ (h + τ)) w e)
    (hf : IsMeasureTransplant μ₀ (sliceVolume X.S.base.metric (X.T + h))
      (thm1560RowSliceMap X mβ c₀ h) v f) :
    Integrable (fun q => w q * thm1560RowChartPair X mα mβ c₁ c₀ v μ₀ h τ q) μ₁ ∧
      ∫ q, w q * thm1560RowChartPair X mα mβ c₁ c₀ v μ₀ h τ q ∂μ₁ =
        thm1560RowFrozenPair X e f h τ := by
  have hts : X.T + h + τ ≠ X.T + h := by linarith
  have hK := X.heatKernel
  have hlt : X.T + h < X.T + h + τ := by linarith
  -- the pair at `q` is the heat flow of `f` read at `Ψ^α(q)`
  have hpair : ∀ q, thm1560RowChartPair X mα mβ c₁ c₀ v μ₀ h τ q =
      kernelEvolution X.S.base.metric X.K (X.T + h) f (X.T + h + τ)
        (thm1560RowSliceMap X mα c₁ (h + τ) q) := by
    intro q
    set x := thm1560RowSliceMap X mα c₁ (h + τ) q with hx
    have hG : Continuous fun y => X.K x (X.T + h + τ) y (X.T + h) :=
      hK.smooth.continuousOn.comp_continuous
        (f := fun y : X.M => ((X.T + h + τ, x), (X.T + h, y))) (by fun_prop)
        (fun _ => ⟨hs, hlt, ht⟩)
    have hid : ∫ p, v p * X.K x (X.T + h + τ) (thm1560RowSliceMap X mβ c₀ h p) (X.T + h) ∂μ₀ =
        ∫ y, f y * X.K x (X.T + h + τ) y (X.T + h) ∂sliceVolume X.S.base.metric (X.T + h) :=
      ((hf.2 _ hG).2.2)
    have h1 : thm1560RowChartPair X mα mβ c₁ c₀ v μ₀ h τ q =
        ∫ p, v p * X.K x (X.T + h + τ) (thm1560RowSliceMap X mβ c₀ h p) (X.T + h) ∂μ₀ := by
      simp only [thm1560RowChartPair, c₁.chartValue_of_mem _ hh₁, c₀.chartValue_of_mem _ hh₀,
        RegularChart.toSpaceTime_time, hx, thm1560RowSliceMap, dite_eq_left hh₁,
        dite_eq_left hh₀, add_assoc]
    rw [h1, hid, kernelEvolution, ite_eq_right hts]
    congr 1
    ext y
    ring
  have hPc : Continuous (kernelEvolution X.S.base.metric X.K (X.T + h) f (X.T + h + τ)) := by
    have hcont :=
      (hK.smoothPositiveTimeData (X.T + h) ⟨hs, by linarith⟩ f hf.1).continuousOn
    exact hcont.comp_continuous (Continuous.prodMk_right (X.T + h + τ))
      fun y => ⟨⟨hlt, ht⟩, mem_univ y⟩
  have hfun : (fun q => w q * thm1560RowChartPair X mα mβ c₁ c₀ v μ₀ h τ q) = fun q =>
      w q * kernelEvolution X.S.base.metric X.K (X.T + h) f (X.T + h + τ)
        (thm1560RowSliceMap X mα c₁ (h + τ) q) :=
    funext fun q => by rw [hpair q]
  obtain ⟨hi, -, hid⟩ := he.2 _ hPc
  rw [hfun]
  exact ⟨hi, hid⟩

/-! ## The assembly -/

/-- **`Thm1560RowDoubleWeakTransplantStatement` over children (a), (b), (c).** Take `O`, `δ`,
the floor `cK` and the local-diffeomorphism property from (b). For a test function `w`, choose
the transplants `eₖ,σ`, `fₖ,σ` by (a) wherever the row slices are local diffeomorphisms; (b)
gives the bounds and convergences. The frozen data are `eₖ = eₖ,s₀`, `fₖ = fₖ,s₀`, with
`Λ = B / cK` (the support of `eₖ` lies over `cl O`, where the floor holds; elsewhere `eₖ = 0`
and the kernel is positive), `F₀ = B`. The kernel window holds for large `k` since
`tolerance → 0`. By `thm1560RowChartPair_integral_eq_frozenPair` at `h` and at `s₀` the defect
is `Qₖ[eₖ,ₕ, fₖ,ₕ](h) - Qₖ[eₖ, fₖ](h)`, which (c) bounds by
`B ‖eₖ,ₕ - eₖ‖₁ + ε ‖eₖ‖₁ → 0`. -/
theorem thm1560RowDoubleWeakTransplant_of_children
    (ha : RiemannianTransplantDensityStatement.{0, uE, u, u})
    (hb : Thm1560RowTransplantConvergenceStatement.{u} E)
    (hc : EvolvingHeatKernelPairStabilityStatement.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  obtain ⟨O, hO, hpO, -, δ, hδ, hδ1, htimes, ⟨cK, hcK, hfloor⟩, hmaps, hconv⟩ :=
    hb Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
      h01 p₁ hx₁ v hv hvc hvU
  refine ⟨O, hO, hpO, δ, hδ, hδ1, ?_⟩
  intro w hws hwc hwO
  have hτ : 0 < s₁ - s₀ := by linarith
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  -- the kernel window, from `tolerance → 0`
  have htol : Tendsto (fun k => (Z (φ (κ k))).tolerance) atTop (𝓝 0) :=
    hlim.comp (hZ.1.comp hκ).tendsto_atTop
  have hstart : ∀ᶠ k in atTop, splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1 ≤
      (Z (φ (κ k))).T + (s₀ - δ) := by
    have hpos : (0 : ℝ) < 1 / (|δ - s₀| + 1) := by positivity
    filter_upwards [htol.eventually (gt_mem_nhds hpos)] with k hk
    have ht0 : 0 < (Z (φ (κ k))).tolerance := (Z (φ (κ k))).tolerance_mem.1
    have h1 : (Z (φ (κ k))).tolerance * (|δ - s₀| + 1) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hk
    have h2 : |δ - s₀| + 1 < 1 / (Z (φ (κ k))).tolerance := by
      rw [lt_div_iff₀ ht0, mul_comm]
      exact h1
    rw [one_div] at h2
    have h3 := le_abs_self (δ - s₀)
    unfold splittingStart
    simp only [one_pow, mul_one]
    linarith
  -- the transplant families, chosen by child (a)
  let Pe : ∀ k, ℝ → ((Z (φ (κ k))).M → ℝ) → Prop := fun k σ e' =>
    IsMeasureTransplant (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁))
      (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀)))
      (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) w e' ∧
    tsupport e' ⊆
      thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) '' tsupport w
  let Pf : ∀ k, ℝ → ((Z (φ (κ k))).M → ℝ) → Prop := fun k σ f' =>
    IsMeasureTransplant (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
      (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
      (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) v f' ∧
    tsupport f' ⊆ thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ '' tsupport v ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f'
  let e : ∀ k, ℝ → (Z (φ (κ k))).M → ℝ := fun k σ => Classical.epsilon (Pe k σ)
  let f : ∀ k, ℝ → (Z (φ (κ k))).M → ℝ := fun k σ => Classical.epsilon (Pf k σ)
  have hfam : ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), Pe k σ (e k σ) ∧ Pf k σ (f k σ) := by
    filter_upwards [hmaps] with k hk σ hσ
    obtain ⟨⟨U₁, hU₁, hOU, hs₁, hi₁, hd₁⟩, ⟨U₀, hU₀, hvU₀, hs₀', hi₀, hd₀⟩⟩ := hk σ hσ
    constructor
    · refine Classical.epsilon_spec (p := Pe k σ) ?_
      obtain ⟨e', he', hsupp, -, -⟩ := ha (EuclideanSpace ℝ (Fin c₁.dim)) E c₁.Carrier
        (Z (φ (κ k))).M (c₁.metric s₁)
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀))) _ U₁ hU₁ hs₁ hi₁ hd₁
        w hws.continuous hwc ((hwO.trans subset_closure).trans hOU)
      exact ⟨e', he', hsupp⟩
    · refine Classical.epsilon_spec (p := Pf k σ) ?_
      obtain ⟨f', hf', hsupp, hsm, -⟩ := ha (EuclideanSpace ℝ (Fin c₀.dim)) E c₀.Carrier
        (Z (φ (κ k))).M (c₀.metric s₀)
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) _ U₀ hU₀ hs₀' hi₀ hd₀
        v hv.continuous hvc hvU₀
      exact ⟨f', hf', hsupp, hsm hv⟩
  obtain ⟨B, G₁, hB0, hG₁, hbd, hgrad, hcv⟩ := hconv w hws hwc hwO e f
    (hfam.mono fun k hk σ hσ => ⟨(hk σ hσ).1.1, (hk σ hσ).1.2, (hk σ hσ).2.1,
      (hk σ hσ).2.2.1, (hk σ hσ).2.2.2⟩)
  have hΛ : 0 ≤ B / cK := div_nonneg hB0 hcK.le
  refine ⟨B / cK, G₁, B, hΛ, hG₁, hB0, fun k => e k s₀, fun k => f k s₀, ?_, ?_⟩
  · filter_upwards [hfam, hbd, hgrad, hfloor, hstart] with k hk hbk hgk hfk hstk
    obtain ⟨⟨he, hesupp⟩, ⟨-, -, hfs⟩⟩ := hk s₀ hs₀
    refine ⟨he.1, hfs, hstk, ?_, hgk, fun z => (hbk s₀ hs₀ z).2⟩
    intro σ hσ x
    have hKpos : 0 ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T x
        ((Z (φ (κ k))).T + σ + (s₁ - s₀)) :=
      ((Z (φ (κ k))).heatKernel.positive _ _ (by linarith [hσ.1]) (by linarith [hσ.2])
        le_rfl _ _).le
    by_cases hx : x ∈ tsupport (e k s₀)
    · obtain ⟨q, hq, rfl⟩ := hesupp hx
      have hc := hfk σ hσ q (subset_closure (hwO hq))
      have hs : s₀ + (s₁ - s₀) = s₁ := by ring
      rw [hs]
      calc |e k s₀ (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ s₁ q)|
          ≤ B := (hbk s₀ hs₀ _).1
        _ = B / cK * cK := (div_mul_cancel₀ B hcK.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hΛ
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg hΛ hKpos
  · intro h hh
    have hhI : h ∈ Icc (s₀ - δ) (s₀ + δ) := Ioo_subset_Icc_self hh
    obtain ⟨hL1b, hL1, hsup⟩ := hcv h hh
    have hmain : Tendsto (fun k =>
        thm1560RowFrozenPair (Z (φ (κ k))) (e k h) (f k h) h (s₁ - s₀) -
          thm1560RowFrozenPair (Z (φ (κ k))) (e k s₀) (f k s₀) h (s₁ - s₀)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set η : ℝ := ε / (2 * B + 1) with hη
      have hB1 : (0 : ℝ) < 2 * B + 1 := by linarith
      have hη0 : 0 < η := div_pos hε hB1
      have h2 : (2 * B + 1) * η = ε := by
        rw [hη]
        exact mul_div_cancel₀ ε hB1.ne'
      filter_upwards [hfam, hstart, hL1b, hL1.eventually (gt_mem_nhds hη0), hsup η hη0, hbd]
        with k hk hstk hb1 hl1 hs1 hbk
      obtain ⟨⟨heh, -⟩, ⟨hfh, -⟩⟩ := hk h hhI
      obtain ⟨⟨he0, -⟩, ⟨hf0, -⟩⟩ := hk s₀ hs₀
      have hcb := hc (Z (φ (κ k))).M (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
        (splittingStart (Z (φ (κ k))).T (Z (φ (κ k))).tolerance 1) (Z (φ (κ k))).T
        ((Z (φ (κ k))).T + h) ((Z (φ (κ k))).T + h + (s₁ - s₀)) (Z (φ (κ k))).heatKernel
        (by linarith [hh.1]) (by linarith) (by linarith [hh.2])
        (e k h) (e k s₀) (f k h) (f k s₀) B η heh.1 he0.1 hfh.1 hf0.1
        (fun y => (hbk h hhI y).2) hs1
      rw [dist_zero_right, Real.norm_eq_abs]
      refine lt_of_le_of_lt hcb ?_
      have i1 : B * ∫ x, |e k h x - e k s₀ x| ∂sliceVolume (Z (φ (κ k))).S.base.metric
          ((Z (φ (κ k))).T + h + (s₁ - s₀)) ≤ B * η :=
        mul_le_mul_of_nonneg_left hl1.le hB0
      have i2 : η * ∫ x, |e k s₀ x| ∂sliceVolume (Z (φ (κ k))).S.base.metric
          ((Z (φ (κ k))).T + h + (s₁ - s₀)) ≤ η * B :=
        mul_le_mul_of_nonneg_left hb1 hη0.le
      have h3 : B * η + B * η + η = ε := by rw [← h2]; ring
      have h4 : η * B = B * η := mul_comm _ _
      linarith
    refine hmain.congr' ?_
    filter_upwards [hfam, hstart] with k hk hstk
    obtain ⟨⟨heh, -⟩, ⟨hfh, -⟩⟩ := hk h hhI
    obtain ⟨⟨he0, -⟩, ⟨hf0, -⟩⟩ := hk s₀ hs₀
    have r1 := thm1560RowChartPair_integral_eq_frozenPair (Z (φ (κ k))) (A.map α k)
      (A.map β k) c₁ c₀ v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) w (htimes h hhI).1
      (htimes h hhI).2 hτ (by linarith [hh.1]) (by linarith [hh.2]) heh hfh
    have r0 := thm1560RowChartPair_integral_eq_frozenPair (Z (φ (κ k))) (A.map α k)
      (A.map β k) c₁ c₀ v (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) w (htimes s₀ hs₀).1
      (htimes s₀ hs₀).2 hτ (by linarith) (by linarith) he0 hf0
    simp only [mul_sub]
    rw [integral_sub r1.1 r0.1, r1.2, r0.2]
    ring

/-- **`Thm1560RowDoubleWeakTransplantStatement` over children (a) and (b)**, child (c) being
proved (`evolvingHeatKernelPairStability`). -/
theorem thm1560RowDoubleWeakTransplant_of_ab
    (ha : RiemannianTransplantDensityStatement.{0, uE, u, u})
    (hb : Thm1560RowTransplantConvergenceStatement.{u} E) :
    Thm1560RowDoubleWeakTransplantStatement.{u} E :=
  thm1560RowDoubleWeakTransplant_of_children ha hb evolvingHeatKernelPairStability

end RicciFlow.Bamler.Structure
