/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantConvergenceChildren
import RicciFlow.Bamler.Structure.Thm1550RowTransplantRegularityProof

/-! # Theorem 15.60, the transplant family convergence: children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5475–5507 (the transplants `u''ⁱ_h` of the test measures and `eq_uhpp_uh_K`).

The frozen leaf `Thm1560RowTransplantFamilyConvergenceStatement E`
(`Thm1560RowTransplantConvergenceChildren`) is split into three true leaves, and proved over them
(`thm1560RowTransplantFamilyConvergence_of_children`), the assembly (F4) being done in the
closer:

* (F1) `RiemannianTransplantJacobianIdentityStatement` (generic): every continuous transplant
  along an injective local diffeomorphism satisfies `e (ψ q) · J(q) = w q` on `U`
  (`J = riemannianTransplantJacobian`), so it is `(w / J) ∘ ψ⁻¹` on the image and `0` off it
  (`thm1560RTFC_eq_transplant`);
* (F2) `Thm1560RowTransplantPinchStatement E` (rows): the row slices are eventually injective
  local diffeomorphisms near `L`, `supp v`, their Jacobians tend to `1` uniformly in the window,
  and the `v`-side frozen transplant has a `k`-uniform gradient bound `G₁`;
* (F3) `Thm1560RowTransplantDisplacementStatement E` (rows): `Ψ_{k,s₀}⁻¹ ∘ Ψ_{k,h} → id`
  uniformly on `L`, resp. `supp v`, read through the plain transplants of test functions, and
  the images `Ψ_{k,σ}(L)` have bounded volume at all window times.

(F4) The closer: by (F1) the families are `(w / J) ∘ Ψ⁻¹`; the Jacobian pinch bounds them by
`2 sup |w|`, `2 sup |v|`; the three-term splitting `(w / J_h) ∘ Ψ_h⁻¹ - w ∘ Ψ_h⁻¹`,
`w ∘ Ψ_h⁻¹ - w ∘ Ψ_{s₀}⁻¹`, `w ∘ Ψ_{s₀}⁻¹ - (w / J_{s₀}) ∘ Ψ_{s₀}⁻¹` gives the uniform
convergence, and the volume bound turns it into `L¹` convergence.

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

/-! ## (F1) The Jacobian identity of a transplant -/

/-- **(F1), generic: a transplant is `(w / J) ∘ ψ⁻¹`.** Source: proof of Theorem 15.60,
TeX lines 5476–5479. In the setting of child (a) (`RiemannianTransplantDensityStatement`), every
transplant `e` of `w dvol_{g_N}` along `ψ` against `dvol_{g_P}` (`IsMeasureTransplant`, which
includes the continuity of `e`) satisfies `e (ψ q) · J(q) = w q` for `q ∈ U`, where
`J = riemannianTransplantJacobian g_N g_P ψ`.

*Route (≈ 250 lines).* (1) Existence of the explicit transplant, as in (a′)
(`RiemannianTransplantDensityStatement'`): on the open subtype `U`, `ψ` is an injective local
diffeomorphism `f`; with `ρ = riemannianVolumeDensity (g_N|_U) (f^* g_P)`
(`pullbackMetricOfInjectiveLocalDiffeomorph`) the function `e₀ = (w / ρ) ∘ f⁻¹`, extended by `0`,
is continuous and a transplant (`riemannianVolumeMeasure_map_of_injective_local_isometry`,
`riemannianVolumeMeasure_eq_withDensity`, `riemannianVolumeMeasure_map_restrictOpen`, exactly as
in `thm1550SCV_changeOfVariables`). (2) Uniqueness: `∫ (e - e₀) G dg_P = 0` for every continuous
`G`; take `G` a bump function at a point where the continuous `e - e₀` is nonzero: the Riemannian
volume charges open sets, a contradiction; so `e = e₀`. (3) `ρ(q) = J(q)`: both are
`√(det (ψ^* g_P) / det g_N)` in the chart at `q`
(`riemannianVolumeDensity_apply_of_mem_chart_source`, `chartDensity`), the ratio of Gram
determinants being independent of the basis.

*Refute pass.* Vacuity: none (`U = ∅` gives `w = 0` and nothing to show). Junk: at
`q ∈ U \ supp w` both sides vanish (`e₀ = 0` off `ψ(supp w)`, `ψ` injective on `U`); `J > 0` on
`U` (bijective differential, positive Gram matrices); `mfderiv` is the true differential on `U`.
Dimensions: bijectivity forces `dim N = dim P`. Static flat row (`ψ` an isometry onto its image):
`J = 1`, `e = w ∘ ψ⁻¹`. Verdict: true; generic. -/
def RiemannianTransplantJacobianIdentityStatement.{uF, uE', uN, uP} : Prop :=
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
    ∀ e : P → ℝ, IsMeasureTransplant (riemannianVolumeMeasure 𝓘(ℝ, F) N gN)
        (riemannianVolumeMeasure 𝓘(ℝ, E') P gP) ψ w e →
      ∀ q ∈ U, e (ψ q) * riemannianTransplantJacobian gN gP ψ q = w q

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (F2) The pinch of the row slices -/

variable (E) in
/-- **(F2), rows: the pinch of the row slices, uniformly in the window.** Source: proof of
Theorem 15.60, TeX lines 5470–5479. The binders of `Thm1560RowTransplantFamilyConvergenceStatement`
up to the window hypotheses. Write `τ = s₁ - s₀`, `Ψ^α_{k,σ} = ψ^α_k c₁(·, σ + τ)`,
`Ψ^β_{k,σ} = ψ^β_k c₀(·, σ)` (`thm1560RowSliceMap`), `J^α_{k,σ}` the Jacobian of `Ψ^α_{k,σ}` from
`g_{s₁}` to `g_k(T_k + σ + τ)` and `J^β_{k,σ}` that of `Ψ^β_{k,σ}` from `g_{s₀}` to
`g_k(T_k + σ)` (`riemannianTransplantJacobian`). Then:
(i) for large `k` and `σ ∈ [s₀ - δ, s₀ + δ]`, `Ψ^α_{k,σ}` is smooth and injective with bijective
differential on an open `U ⊇ L`, and `Ψ^β_{k,σ}` on an open `U ⊇ supp v`;
(ii) `J^α_{k,σ} → 1` uniformly on `L` and `J^β_{k,σ} → 1` uniformly on `supp v`, uniformly in
`σ`;
(iii) there is `G₁ ≥ 0` with `|∇ ((v / J^β_{k,s₀}) ∘ (Ψ^β_{k,s₀})⁻¹)|_{g_k(T_k + σ)} ≤ G₁`
(`thm1550Transplant`, extended by `0`) for large `k`, all `σ` in the window.

*Route (≈ 350 lines).* The compacta `{c₁(q, t) : q ∈ L, |t - s₁| ≤ δ} ⊆ W_α` and
`{c₀(p, t) : p ∈ supp v, |t - s₀| ≤ δ} ⊆ W_β`, covered by finitely many chart boxes. By
`joint_metric` (the moving-slice analogue of `thm1550RowSlice_eventually_pinch`) the coordinate
metrics of `(Ψ_{k,σ})^* g_k` converge in `C¹` to those of `g^∞_{σ + τ}`, resp. `g^∞_σ`,
uniformly in `σ`; by `Ric = 0` on `ℛ_{(a,0)} ⊇ W_α ∪ W_β` (`Thm1560RicciFlatOn`,
`thm1560_metric_eq_of_ricciFlat`) these are `g_{s₁}`, resp. `g_{s₀}`. So for large `k`,
`g_{s₁} ≤ 2 Ψ^* g_k ≤ 4 g_{s₁}` on a neighbourhood: (i) follows with `eventually_slice_smooth`,
`eventually_injOn` (`W_α` open), `c.dim = dim E` and the inverse function theorem (as in
`thm1550RTR_exists_open_slice_lower`); (ii) is the continuity of the determinant; for (iii),
`|∇ (v / J)|_{g_{s₀}}` is bounded by the `C¹` convergence and `thm1550Transplant_gradient_le`
transfers the bound to `g_k(T_k + s₀)`, while `g_k(T_k + σ)` and `g_k(T_k + s₀)` are uniformly
equivalent on the image (the curvature floor `radius_lower` on the compactum, `∂_t g = -2 Ric`).

*Refute pass.* Vacuity: none (`L = ∅`, `v = 0` are trivial). Junk: `J` is only evaluated on `L`,
`supp v`; `v / J` with `J = 0` is not reached for large `k`; the slices are read at chart times
(window hypothesis). Quantifier order: `G₁` before `k`; everything uniform in `σ`. Static flat row
(`g_k(t) = g_k`, `ψ^α_k` time-independent isometries): `J = 1`, `Ψ_{k,σ} = Ψ_{k,s₀}`, (iii) is
`|∇ (v ∘ Ψ⁻¹)| = |∇ v|`. Verdict: true; not generic. -/
def Thm1560RowTransplantPinchStatement : Prop :=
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
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ), s₀ < s₁ →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        ∀ (L : Set c₁.Carrier) (δ : ℝ), IsCompact L → 0 < δ →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ ∈ c₀.times ∧ σ + (s₁ - s₀) ∈ c₁.times) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ + (s₁ - s₀) ∈ c₁.times, ∀ q ∈ L,
          c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hσ⟩) ∈ A.dom α) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ ∈ c₀.times, ∀ p ∈ tsupport v,
          c₀.toSpaceTime (p, ⟨σ, hσ⟩) ∈ A.dom β) →
          (∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
            (∃ U : Set c₁.Carrier, IsOpen U ∧ L ⊆ U ∧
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
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
            (∀ q ∈ L, |riemannianTransplantJacobian (c₁.metric s₁)
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀)))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) q - 1| ≤ ε) ∧
            ∀ p ∈ tsupport v, |riemannianTransplantJacobian (c₀.metric s₀)
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) p - 1| ≤ ε) ∧
          ∃ G₁ : ℝ, 0 ≤ G₁ ∧ ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ z,
            ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)).inner z
              (gradientFun ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀)
                  (tsupport v) fun p => v p / riemannianTransplantJacobian (c₀.metric s₀)
                    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀))
                    (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀) p) z)
              (gradientFun ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀)
                  (tsupport v) fun p => v p / riemannianTransplantJacobian (c₀.metric s₀)
                    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀))
                    (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀) p) z)
              ≤ G₁ ^ 2

/-! ## (F3) The displacement of the row slices -/

variable (E) in
/-- **(F3), rows: `Ψ_{k,s₀}⁻¹ ∘ Ψ_{k,h} → id`, and bounded image volume.** Source: proof of
Theorem 15.60, TeX lines 5470–5479. The binders of (F2). With `Ψ^α_{k,σ}`, `Ψ^β_{k,σ}` as there:
(i) for each `h ∈ (s₀ - δ, s₀ + δ)`, every continuous compactly supported `u` with `supp u ⊆ L`
and every `ε > 0`, for large `k`, `|u ∘ (Ψ^α_{k,h})⁻¹ - u ∘ (Ψ^α_{k,s₀})⁻¹| ≤ ε` everywhere
(`thm1550Transplant`, extended by `0`); (ii) likewise `v ∘ (Ψ^β_{k,h})⁻¹ → v ∘ (Ψ^β_{k,s₀})⁻¹`
uniformly; (iii) there is `V` with `vol_{g_k(T_k + σ' + τ)} Ψ^α_{k,σ}(L) ≤ V` for large `k` and
all `σ, σ'` in the window.

*Route (≈ 300 lines).* `time_vector` (`ψ_* ∂_t - ∂_t → 0` in `C⁰` on the compacta of (F2)) gives
`d_{g_k}(Ψ_{k,h}(q), Ψ_{k,s₀}(q)) ≤ o(1)` uniformly in `q ∈ L` (integrate along the chart
worldline `t ↦ c₁(q, t)`, whose image under `ψ^α_k` has spatial velocity `→ 0`; the metrics
`g_k(T_k + t)` are uniformly equivalent along it). By the pinch of (F2), `Ψ_{k,s₀}` is a
`2`-bi-Lipschitz injective local diffeomorphism from a neighbourhood `L'` of `L` onto a set
containing a `g_k`-ball of uniform radius about `Ψ_{k,s₀}(L)`; so `Ψ_{k,h}(q) = Ψ_{k,s₀}(q')`
with `q' → q` uniformly (and symmetrically). (i), (ii): the uniform continuity of `u`, `v` on the
compact `L'`; off both images both transplants vanish, and a point of one image only (near the
edge) carries a value of `u` at a point near `∂ supp u`, hence small. (iii): `vol Ψ_{k,σ}(L)` at
time `σ + τ` is `∫_L J ≤ 2 vol_{g_{s₁}}(L)` by (F2), and at time `σ' + τ` the volume forms differ
by at most `e^{2 n Λ δ}` (`∂_t dvol = -R dvol`, `|R| ≤ Λ` on the image by `radius_lower`).

*Refute pass.* Vacuity: none. Junk: the transplant through a non-injective map picks a preimage,
but the maps are injective near `L` for large `k`; `u = 0`, `L = ∅` trivial. Quantifier order:
`h`, `u`, `ε` before `k`; `V` before `k` and uniform in `σ, σ'`. Static flat row: `Ψ_{k,h} =
Ψ_{k,s₀}`, (i), (ii) hold with `0`, volumes constant in time. Verdict: true; not generic. -/
def Thm1560RowTransplantDisplacementStatement : Prop :=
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
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ), s₀ < s₁ →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        ∀ (L : Set c₁.Carrier) (δ : ℝ), IsCompact L → 0 < δ →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ ∈ c₀.times ∧ σ + (s₁ - s₀) ∈ c₁.times) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ + (s₁ - s₀) ∈ c₁.times, ∀ q ∈ L,
          c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hσ⟩) ∈ A.dom α) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ ∈ c₀.times, ∀ p ∈ tsupport v,
          c₀.toSpaceTime (p, ⟨σ, hσ⟩) ∈ A.dom β) →
          (∀ h ∈ Ioo (s₀ - δ) (s₀ + δ),
            (∀ u : c₁.Carrier → ℝ, Continuous u → HasCompactSupport u → tsupport u ⊆ L →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x,
                |thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁
                    (h + (s₁ - s₀))) (tsupport u) u x -
                  thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁
                    (s₀ + (s₁ - s₀))) (tsupport u) u x| ≤ ε) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y,
              |thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ h)
                  (tsupport v) v y -
                thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀)
                  (tsupport v) v y| ≤ ε) ∧
          ∃ V : ℝ, ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ σ' ∈ Icc (s₀ - δ) (s₀ + δ),
            sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ' + (s₁ - s₀))
              (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) '' L) ≤
              ENNReal.ofReal V

/-! ## (F4) Generic assembly lemmas -/

section Generic

variable {N P : Type*}

/-- A function with the transplant identity on `S`, vanishing off `m(S)`, is the transplant of
`u / J`. -/
theorem thm1560RTFC_eq_transplant {m : N → P} {U S : Set N} {u J : N → ℝ} {e : P → ℝ}
    (hinj : InjOn m U) (hSU : S ⊆ U) (hu0 : ∀ q ∉ S, u q = 0)
    (hsupp : ∀ x ∉ m '' S, e x = 0) (hid : ∀ q ∈ S, e (m q) * J q = u q)
    (hJ : ∀ q ∈ S, J q ≠ 0) : e = thm1550Transplant m S (fun q => u q / J q) := by
  funext x
  by_cases hx : x ∈ m '' S
  · obtain ⟨q, hq, rfl⟩ := hx
    rw [thm1550Transplant_apply_of_injOn hinj hSU
      (fun q' hq' => by simp only [hu0 q' hq', zero_div]) (hSU hq)]
    exact eq_div_of_mul_eq (hJ q hq) (hid q hq)
  · rw [hsupp x hx, thm1550Transplant_eq_zero_of_notMem hx]

/-- A transplant is bounded by a bound on `S`. -/
theorem thm1560RTFC_abs_le {m : N → P} {S : Set N} {u : N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ q ∈ S, |u q| ≤ C) (x : P) : |thm1550Transplant m S u x| ≤ C := by
  unfold thm1550Transplant
  split_ifs with h
  · exact hu _ h.choose_spec.1
  · simpa using hC

/-- Two transplants through the same map differ by at most the difference on `S`. -/
theorem thm1560RTFC_abs_sub_le {m : N → P} {S : Set N} {u u' : N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ q ∈ S, |u q - u' q| ≤ C) (x : P) :
    |thm1550Transplant m S u x - thm1550Transplant m S u' x| ≤ C := by
  unfold thm1550Transplant
  split_ifs with h
  · exact hu _ h.choose_spec.1
  · simpa using hC

/-- Division by a Jacobian within `ε ≤ 1/2` of `1`. -/
theorem thm1560RTFC_div_sub_le {a J W ε : ℝ} (ha : |a| ≤ W) (hε : ε ≤ 1 / 2)
    (hJ : |J - 1| ≤ ε) : |a / J - a| ≤ 2 * W * ε := by
  have hJ0 : 1 / 2 ≤ J := by have := (abs_le.1 hJ).1; linarith
  have hJpos : 0 < J := by linarith
  have hW : 0 ≤ W := (abs_nonneg a).trans ha
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hJ
  have he : a / J - a = a * (1 - J) / J := by
    rw [mul_sub, mul_one, sub_div, mul_div_cancel_right₀ a hJpos.ne']
  have h1 : |1 - J| ≤ ε := by rw [abs_sub_comm]; exact hJ
  rw [he, abs_div, abs_mul, abs_of_pos hJpos, div_le_iff₀ hJpos]
  have h2 : |a| * |1 - J| ≤ W * ε := mul_le_mul ha h1 (abs_nonneg _) hW
  have h3 : 0 ≤ W * ε * (2 * J - 1) := mul_nonneg (mul_nonneg hW hε0) (by linarith)
  nlinarith

/-- Division by a Jacobian within `1/2` of `1` at most doubles. -/
theorem thm1560RTFC_abs_div_le {a J W : ℝ} (ha : |a| ≤ W) (hJ : |J - 1| ≤ 1 / 2) :
    |a / J| ≤ 2 * W := by
  have hJ0 : 1 / 2 ≤ J := by have := (abs_le.1 hJ).1; linarith
  have hJpos : 0 < J := by linarith
  have hW : 0 ≤ W := (abs_nonneg a).trans ha
  rw [abs_div, abs_of_pos hJpos, div_le_iff₀ hJpos]
  nlinarith

/-- **The three-term splitting.** -/
theorem thm1560RTFC_pair_le {m₁ m₀ : N → P} {S : Set N} {u J₁ J₀ : N → ℝ} {W ε η : ℝ}
    (hW0 : 0 ≤ W) (hW : ∀ q, |u q| ≤ W) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hJ₁ : ∀ q ∈ S, |J₁ q - 1| ≤ ε) (hJ₀ : ∀ q ∈ S, |J₀ q - 1| ≤ ε)
    (hm : ∀ x, |thm1550Transplant m₁ S u x - thm1550Transplant m₀ S u x| ≤ η) (x : P) :
    |thm1550Transplant m₁ S (fun q => u q / J₁ q) x -
      thm1550Transplant m₀ S (fun q => u q / J₀ q) x| ≤ 4 * W * ε + η := by
  have hC : 0 ≤ 2 * W * ε := by positivity
  have ha := thm1560RTFC_abs_sub_le (m := m₁) (S := S) (u := fun q => u q / J₁ q) (u' := u) hC
    (fun q hq => thm1560RTFC_div_sub_le (hW q) hε (hJ₁ q hq)) x
  have hb := thm1560RTFC_abs_sub_le (m := m₀) (S := S) (u := fun q => u q / J₀ q) (u' := u) hC
    (fun q hq => thm1560RTFC_div_sub_le (hW q) hε (hJ₀ q hq)) x
  have hc := hm x
  set A := thm1550Transplant m₁ S (fun q => u q / J₁ q) x
  set B := thm1550Transplant m₁ S u x
  set C' := thm1550Transplant m₀ S u x
  set D := thm1550Transplant m₀ S (fun q => u q / J₀ q) x
  have h1 := abs_sub_le A B D
  have h2 := abs_sub_le B C' D
  rw [abs_sub_comm D C'] at hb
  linarith

/-- An integral of a bounded function vanishing off a set of bounded measure. -/
theorem thm1560RTFC_integral_le [MeasurableSpace P] (ν : Measure P) {f : P → ℝ} {S : Set P}
    {C V : ℝ} (hC : 0 ≤ C) (hV0 : 0 ≤ V) (hf : ∀ x, |f x| ≤ C) (hS : ∀ x ∉ S, f x = 0)
    (hV : ν S ≤ ENNReal.ofReal V) : ∫ x, |f x| ∂ν ≤ C * V := by
  set T := toMeasurable ν S with hTdef
  have hT : MeasurableSet T := measurableSet_toMeasurable ν S
  have hνT : ν T = ν S := measure_toMeasurable S
  have hfin : ν T ≠ ⊤ := by
    rw [hνT]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have hle : ∫ x, |f x| ∂ν ≤ ∫ x, T.indicator (fun _ => C) x ∂ν := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) ?_
      (Eventually.of_forall fun x => ?_)
    · exact (integrable_indicator_iff hT).2 (integrableOn_const hfin)
    · by_cases hx : x ∈ T
      · simp only [indicator_of_mem hx]
        exact hf x
      · have hxS : x ∉ S := fun h => hx (subset_toMeasurable ν S h)
        simp only [indicator_of_notMem hx, hS x hxS, abs_zero, le_refl]
  rw [integral_indicator_const C hT, smul_eq_mul, measureReal_def, hνT] at hle
  have hr : (ν S).toReal ≤ V := ENNReal.toReal_le_of_le_ofReal hV0 hV
  calc ∫ x, |f x| ∂ν ≤ (ν S).toReal * C := hle
    _ ≤ V * C := mul_le_mul_of_nonneg_right hr hC
    _ = C * V := mul_comm _ _

/-- The choice of the Jacobian tolerance. -/
theorem thm1560RTFC_small {W η : ℝ} (hW : 0 ≤ W) (hη : 0 < η) :
    4 * W * min (1 / 2) (η / (8 * (W + 1))) ≤ η / 2 := by
  set m := η / (8 * (W + 1)) with hmdef
  have hm : m * (8 * (W + 1)) = η := div_mul_cancel₀ η (by positivity)
  have hm0 : 0 ≤ m := by positivity
  have hmin : min (1 / 2) m ≤ m := min_le_right _ _
  have h4 : 4 * W * min (1 / 2) m ≤ 4 * W * m := mul_le_mul_of_nonneg_left hmin (by positivity)
  nlinarith

end Generic

/-! ## The closer -/

/-- **`Thm1560RowTransplantFamilyConvergenceStatement` over (F1), (F2), (F3)**, the assembly (F4)
being proved here. By (F1) and (F2)(i) the families are `(w / J) ∘ Ψ⁻¹` and `(v / J) ∘ Ψ⁻¹`
(`thm1560RTFC_eq_transplant`); with `J` within `1/2` of `1` they are bounded by `2 sup |w|`,
`2 sup |v|`; the gradient bound is (F2)(iii); the three-term splitting
(`thm1560RTFC_pair_le`) with (F2)(ii) and (F3)(i), (ii) gives the uniform convergences, and
(F3)(iii) the `L¹` bounds (`thm1560RTFC_integral_le`). -/
theorem thm1560RowTransplantFamilyConvergence_of_children
    (h1 : RiemannianTransplantJacobianIdentityStatement.{0, uE, u, u})
    (h2 : Thm1560RowTransplantPinchStatement.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement.{u} E) :
    Thm1560RowTransplantFamilyConvergenceStatement.{u} E := by
  intro _ Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ htimes hWα hWβ w hw hwc hwL e f hfam
  obtain ⟨hloc, hjac, G₁, hG₁, hgrad⟩ := h2 Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ
    hκ A hflat α β c₁ c₀ s₁ s₀ h01 v hv hvc L δ hL hδ htimes hWα hWβ
  obtain ⟨hdisp, V, hvol⟩ := h3 Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ
    hκ A hflat α β c₁ c₀ s₁ s₀ h01 v hv hvc L δ hL hδ htimes hWα hWβ
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hwc
  obtain ⟨W', hW'⟩ := hv.continuous.bounded_above_of_compact_support hvc
  set W₀ := max W 0 with hW₀def
  set W₀' := max W' 0 with hW₀'def
  set V₀ := max V 0 with hV₀def
  have hW₀ : 0 ≤ W₀ := le_max_right _ _
  have hW₀' : 0 ≤ W₀' := le_max_right _ _
  have hV₀ : 0 ≤ V₀ := le_max_right _ _
  have hwb : ∀ q, |w q| ≤ W₀ := fun q => (Real.norm_eq_abs (w q) ▸ hW q).trans (le_max_left _ _)
  have hvb : ∀ p, |v p| ≤ W₀' :=
    fun p => (Real.norm_eq_abs (v p) ▸ hW' p).trans (le_max_left _ _)
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  -- (F1): the families are the explicit transplants
  have hid : ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
      e k σ = thm1550Transplant
        (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) (tsupport w)
        (fun q => w q / riemannianTransplantJacobian (c₁.metric s₁)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀)))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) q) ∧
      f k σ = thm1550Transplant (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ)
        (tsupport v)
        (fun p => v p / riemannianTransplantJacobian (c₀.metric s₀)
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) p) := by
    filter_upwards [hfam, hloc, hjac (1 / 2) hhalf] with k hk hl hj σ hσ
    obtain ⟨heT, hesupp, hfT, hfsupp, -⟩ := hk σ hσ
    obtain ⟨⟨U₁, hU₁, hLU, hs₁, hi₁, hd₁⟩, ⟨U₀, hU₀, hvU, hs₀', hi₀, hd₀⟩⟩ := hl σ hσ
    obtain ⟨hj₁, hj₀⟩ := hj σ hσ
    constructor
    · have hI1 := h1 (EuclideanSpace ℝ (Fin c₁.dim)) E c₁.Carrier (Z (φ (κ k))).M
        (c₁.metric s₁) ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀))) _ U₁
        hU₁ hs₁ hi₁ hd₁ w hw.continuous hwc (hwL.trans hLU) (e k σ) heT
      exact thm1560RTFC_eq_transplant hi₁ (hwL.trans hLU)
        (fun q hq => image_eq_zero_of_notMem_tsupport hq)
        (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hesupp h))
        (fun q hq => hI1 q (hLU (hwL hq)))
        (fun q hq => ne_of_gt (by linarith [(abs_le.1 (hj₁ q (hwL hq))).1]))
    · have hI0 := h1 (EuclideanSpace ℝ (Fin c₀.dim)) E c₀.Carrier (Z (φ (κ k))).M
        (c₀.metric s₀) ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) _ U₀
        hU₀ hs₀' hi₀ hd₀ v hv.continuous hvc hvU (f k σ) hfT
      exact thm1560RTFC_eq_transplant hi₀ hvU
        (fun q hq => image_eq_zero_of_notMem_tsupport hq)
        (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hfsupp h))
        (fun q hq => hI0 q (hvU hq))
        (fun q hq => ne_of_gt (by linarith [(abs_le.1 (hj₀ q hq)).1]))
  set B := 2 * (W₀ + W₀') * (1 + V₀) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hBw : 2 * W₀ ≤ B := by nlinarith
  have hBv : 2 * W₀' ≤ B := by nlinarith
  have hBwV : 2 * W₀ * V₀ ≤ B := by nlinarith
  refine ⟨B, G₁, hB0, hG₁, ?_, ?_, ?_⟩
  · -- the bounds
    filter_upwards [hid, hjac (1 / 2) hhalf] with k hk hj σ hσ x
    rw [(hk σ hσ).1, (hk σ hσ).2]
    exact ⟨(thm1560RTFC_abs_le (by positivity)
        (fun q hq => thm1560RTFC_abs_div_le (hwb q) ((hj σ hσ).1 q (hwL hq))) x).trans hBw,
      (thm1560RTFC_abs_le (by positivity)
        (fun p hp => thm1560RTFC_abs_div_le (hvb p) ((hj σ hσ).2 p hp)) x).trans hBv⟩
  · -- the gradient bound
    filter_upwards [hid, hgrad] with k hk hg σ hσ z
    rw [(hk s₀ hs₀).2]
    exact hg σ hσ z
  intro h hh
  have hhI : h ∈ Icc (s₀ - δ) (s₀ + δ) := Ioo_subset_Icc_self hh
  obtain ⟨hdα, hdβ⟩ := hdisp h hh
  refine ⟨?_, ?_, ?_⟩
  · -- the `L¹` bound
    filter_upwards [hid, hjac (1 / 2) hhalf, hvol] with k hk hj hv'
    rw [(hk s₀ hs₀).1]
    refine (thm1560RTFC_integral_le _ (by positivity) hV₀
      (thm1560RTFC_abs_le (by positivity)
        (fun q hq => thm1560RTFC_abs_div_le (hwb q) ((hj s₀ hs₀).1 q (hwL hq))))
      (fun x hx => thm1550Transplant_eq_zero_of_notMem fun h' => hx (image_mono hwL h'))
      ?_).trans hBwV
    exact (hv' s₀ hs₀ h hhI).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · -- the `L¹` convergence
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := ε / (2 * V₀ + 1) with hηdef
    have hη : 0 < η := by positivity
    have hηε : η * (2 * V₀ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    have hη2 : 0 < η / 2 := by positivity
    set ε' := min (1 / 2) ((η / 2) / (8 * (W₀ + 1))) with hε'def
    have hε'0 : 0 < ε' := lt_min hhalf (by positivity)
    filter_upwards [hid, hjac ε' hε'0, hdα w hw.continuous hwc hwL (η / 2) hη2, hvol]
      with k hk hj hd hv'
    rw [(hk h hhI).1, (hk s₀ hs₀).1]
    have hp := thm1560RTFC_pair_le hW₀ hwb hε'0.le (min_le_left _ _)
      (fun q hq => (hj h hhI).1 q (hwL hq)) (fun q hq => (hj s₀ hs₀).1 q (hwL hq)) hd
    have hsm := thm1560RTFC_small hW₀ hη2
    have hC : 4 * W₀ * ε' + η / 2 ≤ η := by linarith
    have hint := thm1560RTFC_integral_le
      (sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + h + (s₁ - s₀)))
      (S := thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (h + (s₁ - s₀)) '' L ∪
        thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (s₀ + (s₁ - s₀)) '' L)
      (V := V₀ + V₀) (by positivity) (by positivity) hp
      (fun x hx => by
        rw [thm1550Transplant_eq_zero_of_notMem fun h' => hx (Or.inl (image_mono hwL h')),
          thm1550Transplant_eq_zero_of_notMem fun h' => hx (Or.inr (image_mono hwL h')),
          sub_zero])
      ((measure_union_le _ _).trans (by
        rw [ENNReal.ofReal_add hV₀ hV₀]
        exact add_le_add
          ((hv' h hhI h hhI).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          ((hv' s₀ hs₀ h hhI).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))))
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    have h4 : (4 * W₀ * ε' + η / 2) * (V₀ + V₀) ≤ η * (V₀ + V₀) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    nlinarith
  · -- the uniform convergence of the `v`-side
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    set ε' := min (1 / 2) ((ε / 2) / (8 * (W₀' + 1))) with hε'def
    have hε'0 : 0 < ε' := lt_min hhalf (by positivity)
    filter_upwards [hid, hjac ε' hε'0, hdβ (ε / 2) hε2] with k hk hj hd y
    rw [(hk h hhI).2, (hk s₀ hs₀).2]
    have hp := thm1560RTFC_pair_le hW₀' hvb hε'0.le (min_le_left _ _) (hj h hhI).2
      (hj s₀ hs₀).2 hd y
    have hsm := thm1560RTFC_small hW₀' hε2
    linarith

end RicciFlow.Bamler.Structure
