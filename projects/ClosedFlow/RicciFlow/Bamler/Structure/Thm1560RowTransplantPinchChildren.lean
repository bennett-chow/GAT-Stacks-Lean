/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantFamilyConvergenceChildrenPrime

/-! # Theorem 15.60, the pinch of the row slices (F2′): children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, TeX lines 5470–5479.

The frozen leaf (F2′) `Thm1560RowTransplantPinchStatement' E`
(`Thm1560RowTransplantFamilyConvergenceChildrenPrime`) is the conjunction of its three
conclusions, each frozen here as its own leaf over the same binders, and proved over them
(`thm1560RowTransplantPinch'_of_children`):

* (P1) `Thm1560RowTransplantPinchSliceStatement E`: the row slices are eventually injective
  local diffeomorphisms on open neighbourhoods of `L`, resp. `supp v`, at all window times;
* (P2) `Thm1560RowTransplantPinchJacobianStatement E`: their Jacobians tend to `1` uniformly on
  `L`, resp. `supp v`, uniformly in the window (the only child using `Ric = 0`);
* (P3) `Thm1560RowTransplantPinchGradientStatement E`: the `v`-side frozen transplant has a
  `k`-uniform gradient bound at all window times.

The common input of all three is the joint smooth convergence of the coordinate metrics of
`(Ψ_{k,σ})^* g_k` on the compacta `{c₁(q, t) : q ∈ L, |t - s₁| ≤ δ}`,
`{c₀(p, t) : p ∈ supp v, |t - s₀| ≤ δ}`, which lie in the regular part at interior chart times
(the primed window binder); a shared helper for it should be extracted when the first of the
three is filled.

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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(P1), rows: the row slices are eventually injective local diffeomorphisms near `L`,
`supp v`, at all window times.** Conclusion (i) of (F2′), over the binders of (F2′).

*Route (≈ 200 lines).* The compacta `K_α = c₁(L × [s₁ - δ, s₁ + δ]) ⊆ W_α` and
`K_β = c₀(supp v × [s₀ - δ, s₀ + δ]) ⊆ W_β` (window binders; the interior binder puts them at
interior chart times), thickened to compact neighbourhoods `L' ⊇ L`, `L₀ ⊇ supp v` by the tube
lemma (`regularChart_eventually_forall_toSpaceTime_mem`, as in
`thm1560RowTransplantConvergence_of_children`). Smoothness: `A.eventually_slice_smooth`.
Injectivity: `A.eventually_injOn` and injectivity of `c.toSpaceTime`. Bijective differential:
`joint_metric` gives `C⁰` convergence of `(Ψ_{k,σ})^* g_k` to `g^∞` uniformly on the compact
`L' × window`, so the pullback is eventually positive definite there and `mfderiv` is injective;
`c.dim = finrank E` makes it bijective (as in `thm1550RTR_exists_open_slice_lower`, or the
immersion child `LimitRowLocalChartsSliceImmersionStatement` on `L'`, `L₀`).

*Refute pass.* Non-vacuity: the binders are satisfiable (static flat `T⁴` row, `L` a closed
ball, `v` a bump, `δ` small). Static flat `T⁴` row: `ψ_k` time-independent isometries onto
their images; the slices are isometric embeddings, (P1) holds with `U` any small neighbourhood.
Shrinking cylinder (no `hflat`): (P1) still holds, the pulled-back metrics converge to the
nondegenerate `g^∞_t`; `hflat` is not used. Junk: `thm1560RowSliceMap` is junk off chart times,
but the window binder keeps `σ`, `σ + τ` at chart times; `mfderiv` is the true differential on
the open `U` where the slice is smooth. Verdict: true. -/
def Thm1560RowTransplantPinchSliceStatement : Prop :=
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
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
          σ ∈ interior c₀.times ∧ σ + (s₁ - s₀) ∈ interior c₁.times) →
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
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) p)))

variable (E) in
/-- **(P2), rows: the Jacobians of the row slices tend to `1` uniformly in the window.**
Conclusion (ii) of (F2′), over the binders of (F2′).

*Route (≈ 250 lines).* By `joint_metric` the coordinate metrics of `(Ψ^α_{k,σ})^* g_k(T_k+σ+τ)`
converge in `C⁰` to those of `g^∞_{σ+τ}`, uniformly on `L × window` (compact, at interior chart
times by the primed binder); by `Ric = 0` on `ℛ_{(a,0)}` (`hflat`, `Thm1560RicciFlatOn`,
`thm1560_metric_eq_of_ricciFlat`) `g^∞_{σ+τ} = g^∞_{s₁}` on the chart. The Jacobian
`riemannianTransplantJacobian (c₁.metric s₁) g_k Ψ` is `√(det (Ψ^* g_k) / det g_{s₁})` in a chart
(`riemannianVolumeDensity_apply_of_mem_chart_source`), so it tends to `1` uniformly by uniform
continuity of `det` and `√` on a compact set of positive-definite matrices. Same for `β` on
`supp v` against `g_{s₀}`.

*Refute pass.* Non-vacuity: as for (P1). Static flat `T⁴` row: `J ≡ 1`. Shrinking cylinder
(`hflat` dropped): `g^∞_{σ+τ} = (1 - 2(σ+τ-s₁)/r²)·g_{s₁}` in the sphere directions, so the
limit Jacobian at `σ ≠ s₀` is `≠ 1`, and (P2) fails; `hflat` is load-bearing here. Junk: `J` is
only evaluated on `L`, `supp v`, where (P1) makes the slice a local diffeomorphism for large `k`;
before that the clause is under `∀ᶠ k`. Endpoints: uniformity at `σ = s₀ ± δ` uses that the
window times are interior. Verdict: true. -/
def Thm1560RowTransplantPinchJacobianStatement : Prop :=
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
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
          σ ∈ interior c₀.times ∧ σ + (s₁ - s₀) ∈ interior c₁.times) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ + (s₁ - s₀) ∈ c₁.times, ∀ q ∈ L,
          c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hσ⟩) ∈ A.dom α) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ ∈ c₀.times, ∀ p ∈ tsupport v,
          c₀.toSpaceTime (p, ⟨σ, hσ⟩) ∈ A.dom β) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
            (∀ q ∈ L, |riemannianTransplantJacobian (c₁.metric s₁)
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ + (s₁ - s₀)))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀))) q - 1| ≤ ε) ∧
            ∀ p ∈ tsupport v, |riemannianTransplantJacobian (c₀.metric s₀)
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ) p - 1| ≤ ε)

variable (E) in
/-- **(P3), rows: a `k`-uniform gradient bound for the `v`-side frozen transplant.** Conclusion
(iii) of (F2′), over the binders of (F2′).

*Route (≈ 300 lines).* At `σ = s₀`: `(v / J^β_{k,s₀}) ∘ (Ψ^β_{k,s₀})⁻¹`, extended by `0`, is
smooth for large `k` (support of `v` compact in the open `U` of (P1)); its
`g_k(T_k + s₀)`-gradient at `Ψ(p)` has the norm of `∇(v / J)` at `p` for the pullback metric
`Ψ^* g_k`, which is `≥ g_{s₀} / 2` for large `k` (`joint_metric`, `C⁰`), and
`|∇(v / J)|_{g_{s₀}}` is bounded because `J → 1` in `C¹` (`joint_metric`, `C¹`); transfer with
`thm1550Transplant_gradient_le`. Other window times: on the compact image `Ψ(supp v)` the metrics
`g_k(T_k + σ)`, `g_k(T_k + s₀)` are `e^{2Λδ}`-equivalent (`∂_t g = -2 Ric`, `|Ric| ≤ Λ` from
the `C²` convergence on the compactum of (P1)); off the image the gradient vanishes.

*Refute pass.* Non-vacuity: as for (P1). Static flat `T⁴` row: `J ≡ 1` and the bound is
`sup |∇ v|`. Shrinking cylinder: (P3) holds (metric equivalence on a compact time window), so
`hflat` is not needed here. Junk: `gradientFun` of a non-smooth function is junk, but for large
`k` the transplant is smooth; `v / J` with `J = 0` is not reached for large `k`. Quantifier
order: `G₁` before `k`. Verdict: true. -/
def Thm1560RowTransplantPinchGradientStatement : Prop :=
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
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
          σ ∈ interior c₀.times ∧ σ + (s₁ - s₀) ∈ interior c₁.times) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ + (s₁ - s₀) ∈ c₁.times, ∀ q ∈ L,
          c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hσ⟩) ∈ A.dom α) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ ∈ c₀.times, ∀ p ∈ tsupport v,
          c₀.toSpaceTime (p, ⟨σ, hσ⟩) ∈ A.dom β) →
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

/-- **(F2′) over (P1), (P2), (P3).** (F2′) is their conjunction. -/
theorem thm1560RowTransplantPinch'_of_children
    (h1 : Thm1560RowTransplantPinchSliceStatement.{u} E)
    (h2 : Thm1560RowTransplantPinchJacobianStatement.{u} E)
    (h3 : Thm1560RowTransplantPinchGradientStatement.{u} E) :
    Thm1560RowTransplantPinchStatement'.{u} E := by
  intro _ Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ htimes hWα hWβ
  exact ⟨h1 Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
      v hv hvc L δ hL hδ htimes hWα hWβ,
    h2 Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
      v hv hvc L δ hL hδ htimes hWα hWβ,
    h3 Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
      v hv hvc L δ hL hδ htimes hWα hWβ⟩

end RicciFlow.Bamler.Structure
