/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowDoubleWeakTransplantChildren

/-! # Theorem 15.60, the row transplant convergence: children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5470–5479. Two children of the frozen child (b)
`Thm1560RowTransplantConvergenceStatement E` (`Thm1560RowDoubleWeakTransplantChildren`), which is
proved over them in `Thm1560RowTransplantConvergenceProof`:

* `LimitRowLocalChartsSliceImmersionStatement E` (rows, one chart): on a compact `L` of a chart
  and a compact window of chart times with `c(L × [lo, hi]) ⊆ W_α`, the slices
  `ψ^α_k c(·, t)` have bijective differential at the points of `L`, eventually, uniformly in
  `t ∈ [lo, hi]`;
* `Thm1560RowTransplantFamilyConvergenceStatement E` (rows): the bounds and convergences of the
  transplant families of child (b), for a compact `L ⊇ supp w` and a window `δ` on which the
  chart slices stay in `W_α`, `W_β`.

The window `O`, `δ`, the chart times, the conjugate-kernel floor, and the smoothness and
injectivity of the row slices are proved in the assembly from `density_lower`,
`eventually_slice_smooth`, `eventually_injOn` and the tube lemma.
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
/-- **Child (rows, one chart): the slices are uniformly immersions.** Source: Bamler II,
Theorem 9.21 (`Thm_smooth_convergence`, local form), as used in the proof of Theorem 15.60,
TeX lines 5470–5479. For local charts `A` of maps into the rows, a chart `c`, a compact
`L ⊆ c.Carrier` and a compact window `[lo, hi] ⊆ I'` of chart times with `c(L × [lo, hi]) ⊆ W_α`:
for large `k`, for every `t ∈ [lo, hi]` and `q ∈ L`, the slice `y ↦ ψ^α_k c(y, t)` has bijective
differential at `q`.

*Route.* `c(L × [lo, hi])` is a compact of `W_α ⊆ ℛ*`; cover it by finitely many products of
chart balls `c'` of `c` and compact time intervals. By `joint_metric` the coordinate metrics of
`(ψ^α_k)^* g_k(T_k + t)` converge to those of `g^∞_t` uniformly on these compacta, and the
latter are uniformly positive definite (continuity and compactness), so for large `k`
`g^∞_t ≤ 2 (ψ^α_k c(·, t))^* g_k(T_k + t)` on `L`, uniformly in `t` (as in
`thm1550RTR_exists_open_slice_lower`, there for one `t` from `slice_metric`). Hence the
differential is injective; the slice is smooth near `q` (`eventually_slice_smooth`, `W_α` open),
so `mfderiv` is the true differential, and `c.dim = dim E` for charts meeting `ℛ*` makes it
bijective.

*Refute pass.* Vacuity: none (`L = ∅` is trivially true). Junk: `mfderiv` of a map not
differentiable at `q` is `0`, not bijective when `dim E > 0`; this is excluded since the slice is
smooth on the open preimage of `W_α`, which contains `q`. The window is closed and inside the
chart times, so `L × [lo, hi]` is compact (an open window would lose the uniformity at its
ends). Dimension: `NeZero (dim E)`, and `c.dim = dim E` at points of `ℛ*`. Verdict: true; not
generic. -/
def LimitRowLocalChartsSliceImmersionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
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
      ∀ (α : A.ι) (c : R.flow.RegularChart) (L : Set c.Carrier) (lo hi : ℝ), IsCompact L →
      Icc lo hi ⊆ c.times →
      (∀ t ∈ Icc lo hi, ∀ ht : t ∈ c.times, ∀ q ∈ L, c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α) →
      ∀ᶠ k in atTop, ∀ t ∈ Icc lo hi, ∀ ht : t ∈ c.times, ∀ q ∈ L,
        Function.Bijective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
          (fun y => A.map α k (c.toSpaceTime (y, ⟨t, ht⟩))) q)

variable (E) in
/-- **Child (rows): convergence of the transplant families.** Source: proof of Theorem 15.60,
TeX lines 5470–5479. The binders of `Thm1560RowTransplantConvergenceStatement` up to `v`; then,
for a compact `L ⊆ c₁.Carrier` and `δ > 0` such that the window `σ ∈ [s₀ - δ, s₀ + δ]` consists of
chart times (`σ ∈ I'₀`, `σ + τ ∈ I'₁`, `τ = s₁ - s₀`), `c₁(L, σ + τ) ⊆ W_α` and
`c₀(supp v, σ) ⊆ W_β`: the last clause of child (b) for every test function `w` with
`supp w ⊆ L`. That is, for any families `eₖ,σ`, `fₖ,σ` which are, for large `k` and `σ` in the
window, the transplants of `w dg_{s₁}` along `Ψ^α_{k,σ}` against `g_k(T_k + σ + τ)` and of
`v dg_{s₀}` along `Ψ^β_{k,σ}` against `g_k(T_k + σ)` (supported in the images; `fₖ,σ` smooth),
there are `B, G₁ ≥ 0` with `|eₖ,σ|, |fₖ,σ| ≤ B`, `|∇fₖ,s₀|_{g_k(T_k + σ)} ≤ G₁` and, for each `h`
in the open window, `‖eₖ,s₀‖₁ ≤ B`, `‖eₖ,ₕ - eₖ,s₀‖₁ → 0` (against `g_k(T_k + h + τ)`) and
`fₖ,ₕ → fₖ,s₀` uniformly.

*Route.* (1) Uniqueness: the Riemannian volume of `g_k(t)` is positive on open sets, so a
continuous transplant is unique (test against `G = e - e'`); hence `eₖ,σ = (w / J) ∘ Ψ⁻¹` on the
image and `0` off it, likewise `fₖ,σ` (child (a) and the immersion child). (2) Bounds: by
`joint_metric` on the compacta `c₁(L × [s₁ - δ, s₁ + δ])`, `c₀(supp v × [s₀ - δ, s₀ + δ])`,
`(Ψ_{k,σ})^* g_k → g^∞_σ` uniformly in `σ`, so the Jacobians are bounded below uniformly; the
`C¹` part bounds `|∇fₖ,s₀|`, and `time_vector` compares `g_k(T_k + σ)` with `g_k(T_k + s₀)` on the
image of `Ψ^β_{k,s₀}`. (3) Convergence: `Ric = 0` on `ℛ_{(a,0)}` (`Thm1560RicciFlatOn`,
`thm1560_metric_eq_of_ricciFlat`) makes `g^∞_σ` constant in `σ`, so the Jacobians tend to `1`
uniformly; `time_vector` (`ψ_* ∂_t - ∂_t → 0`) makes `Ψ_{k,s₀}⁻¹ ∘ Ψ_{k,h} → id` uniformly on
`supp w`, resp. `supp v`; the uniform continuity of `w`, `v` and the bounded volume of the images
give the `L¹` and uniform convergences.

*Refute pass.* Vacuity: none (the families exist by child (a) and the immersion child). Junk:
the slices are read at chart times only (hypothesis on the window); off the images the
transplants vanish. `w` is only required to be supported in `L` (no slack), but `W_α` is open
and the maps are defined on all of it, so the inverse-function arguments have room. `v = 0`
gives `f = 0`; `L = ∅` gives `e = 0`. Points of `W_α`, `W_β` lie in `ℛ* ⊆ ℛ_{(a,0)}`, where
`Ric = 0`. Quantifier order as in child (b): `B, G₁` after the families, before `k`; `h` before
`k`. Verdict: true; not generic. -/
def Thm1560RowTransplantFamilyConvergenceStatement : Prop :=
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
          ∀ w : c₁.Carrier → ℝ, ContMDiff (𝓡 c₁.dim) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
            tsupport w ⊆ L → ∀ e f : ∀ k, ℝ → (Z (φ (κ k))).M → ℝ,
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

end RicciFlow.Bamler.Structure
