/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantFamilyConvergenceChildren
import RicciFlow.Bamler.Structure.Thm1560RowTransplantConvergenceProof

/-! # Theorem 15.60, the transplant family convergence: interior-window siblings

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5470–5507.

*The endpoint issue.* The leaves (F2) `Thm1560RowTransplantPinchStatement` and (F3)
`Thm1560RowTransplantDisplacementStatement` (`Thm1560RowTransplantFamilyConvergenceChildren`) ask
for uniformity over the closed window `σ ∈ [s₀ - δ, s₀ + δ]` with only `σ ∈ c₀.times`,
`σ + τ ∈ c₁.times`; a `RegularChart` may have a closed time end, while the joint smooth
convergence (`joint_metric`) only controls interior chart times. The primed siblings here change
exactly that binder to `σ ∈ interior c₀.times ∧ σ + τ ∈ interior c₁.times`, nothing else:

* `Thm1560RowTransplantPinchStatement'` (F2′), `Thm1560RowTransplantDisplacementStatement'` (F3′);
* `Thm1560RowTransplantFamilyConvergenceStatement'`: the family statement
  `Thm1560RowTransplantFamilyConvergenceStatement` with the same binder change;
* `thm1560RowTransplantFamilyConvergence_of_children'`: the primed family statement over (F1),
  (F2′), (F3′) (the assembly (F4) of the unprimed closer, verbatim);
* `thm1560RowTransplantConvergence_of_children'`: child (b)
  `Thm1560RowTransplantConvergenceStatement` over the immersion child and the primed family
  statement. This is the `δ`-shrinking step: the window `δ ≤ ε/2` picked there lies, with a
  ball of radius `ε/2` about each of its times, in the ball of radius `ε` about `s₀` (resp. `s₁`)
  contained in the chart times, so every window time is interior.

The frozen unprimed family statement fixes `δ` in its binders and asks for the conclusion on the
whole closed window, so it cannot be reached from (F2′), (F3′) by shrinking; the shrinking is
done one level up, in child (b), where `δ` is chosen. The unprimed statements imply the primed
ones (`thm1560RowTransplantPinch'_of_unprimed` and its siblings), so nothing is lost.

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

/-! ## The primed leaves -/

variable (E) in
/-- **(F2′), rows: the pinch of the row slices on an interior window.** Exactly
`Thm1560RowTransplantPinchStatement` (see its docstring for the conclusions (i)–(iii), the route
and the refute pass), with the window binder `σ ∈ interior c₀.times ∧ σ + τ ∈ interior c₁.times`.
*Size* ≈ 450–600 lines, split in `Thm1560RowTransplantPinchChildren`. -/
def Thm1560RowTransplantPinchStatement' : Prop :=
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

variable (E) in
/-- **(F3′), rows: the displacement of the row slices on an interior window.** Exactly
`Thm1560RowTransplantDisplacementStatement` (see its docstring for (i)–(iii), the route and the
refute pass), with the window binder `σ ∈ interior c₀.times ∧ σ + τ ∈ interior c₁.times`.
*Size* ≈ 400–600 lines (the uniform covering ball about `Ψ_{s₀}(L)` is a quantitative inverse
function theorem). -/
def Thm1560RowTransplantDisplacementStatement' : Prop :=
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

variable (E) in
/-- **The family convergence on an interior window.** Exactly
`Thm1560RowTransplantFamilyConvergenceStatement`, with the window binder
`σ ∈ interior c₀.times ∧ σ + τ ∈ interior c₁.times`. -/
def Thm1560RowTransplantFamilyConvergenceStatement' : Prop :=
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

/-! ## The unprimed statements imply the primed ones -/

/-- (F2) implies (F2′): the primed binder is stronger. -/
theorem thm1560RowTransplantPinch'_of_unprimed
    (h : Thm1560RowTransplantPinchStatement.{u} E) : Thm1560RowTransplantPinchStatement'.{u} E := by
  intro _ Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ htimes
  exact h Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ fun σ hσ => ⟨interior_subset (htimes σ hσ).1,
      interior_subset (htimes σ hσ).2⟩

/-- (F3) implies (F3′): the primed binder is stronger. -/
theorem thm1560RowTransplantDisplacement'_of_unprimed
    (h : Thm1560RowTransplantDisplacementStatement.{u} E) :
    Thm1560RowTransplantDisplacementStatement'.{u} E := by
  intro _ Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ htimes
  exact h Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ fun σ hσ => ⟨interior_subset (htimes σ hσ).1,
      interior_subset (htimes σ hσ).2⟩

/-- The unprimed family statement implies the primed one. -/
theorem thm1560RowTransplantFamilyConvergence'_of_unprimed
    (h : Thm1560RowTransplantFamilyConvergenceStatement.{u} E) :
    Thm1560RowTransplantFamilyConvergenceStatement'.{u} E := by
  intro _ Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ htimes
  exact h Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ fun σ hσ => ⟨interior_subset (htimes σ hσ).1,
      interior_subset (htimes σ hσ).2⟩

/-! ## The closers -/

/-- **The primed family statement over (F1), (F2′), (F3′).** The assembly (F4) of
`thm1560RowTransplantFamilyConvergence_of_children`, verbatim: the window binder is only passed
on to (F2′), (F3′). -/
theorem thm1560RowTransplantFamilyConvergence_of_children'
    (h1 : RiemannianTransplantJacobianIdentityStatement.{0, uE, u, u})
    (h2 : Thm1560RowTransplantPinchStatement'.{u} E)
    (h3 : Thm1560RowTransplantDisplacementStatement'.{u} E) :
    Thm1560RowTransplantFamilyConvergenceStatement'.{u} E := by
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

/-- **Child (b), `Thm1560RowTransplantConvergenceStatement`, over the immersion child and the
primed family statement.** The assembly of `thm1560RowTransplantConvergence_of_children`, plus the
`δ`-shrinking step `hint₁`, `hint₀`: with `δ ≤ ε₁/2`, `δ ≤ ε₀/2`, the ball of radius `ε/2` about a
window time lies in the ball of radius `ε` about `s₁`, resp. `s₀`, inside the chart times. -/
theorem thm1560RowTransplantConvergence_of_children'
    (h1 : LimitRowLocalChartsSliceImmersionStatement.{u} E)
    (h2 : Thm1560RowTransplantFamilyConvergenceStatement'.{u} E) :
    Thm1560RowTransplantConvergenceStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h₁ h₀
    h01 p₁ hx₁ v hv hvc hvU
  have : LocallyCompactSpace c₁.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier
  have : LocallyCompactSpace c₀.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₀.dim)) c₀.Carrier
  have hs₁ : s₁ ∈ c₁.times := interior_subset h₁
  have hs₀ : s₀ ∈ c₀.times := interior_subset h₀
  have hι₁ : Continuous fun q : c₁.Carrier => c₁.toSpaceTime (q, ⟨s₁, hs₁⟩) :=
    c₁.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hι₀ : Continuous fun q : c₀.Carrier => c₀.toSpaceTime (q, ⟨s₀, hs₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  -- `s₁ < 0`, since `c₁(p₁, s₁) ∈ W_α ⊆ ℛ*`
  have hs₁neg : s₁ < 0 := by
    obtain ⟨hsw, -⟩ := A.dom_subset α hx₁
    exact hsw.2
  -- the compact neighbourhoods
  have hW₁ : IsOpen {q : c₁.Carrier | c₁.toSpaceTime (q, ⟨s₁, hs₁⟩) ∈ A.dom α} :=
    (A.dom_open α).preimage hι₁
  have hW₀ : IsOpen {p : c₀.Carrier | c₀.toSpaceTime (p, ⟨s₀, hs₀⟩) ∈ A.dom β} :=
    (A.dom_open β).preimage hι₀
  obtain ⟨L', hL'c, hpL', hL'W⟩ := exists_compact_subset hW₁ hx₁
  obtain ⟨L, hLc, hpL, hLL'⟩ := exists_compact_subset isOpen_interior hpL'
  obtain ⟨L₀, hL₀c, hvL₀, hL₀W⟩ := exists_compact_between hvc hW₀ hvU
  have hclL : closure (interior L) ⊆ L := closure_minimal interior_subset hLc.isClosed
  have hclL' : closure (interior L) ⊆ interior L' := hclL.trans hLL'
  -- the tubes
  have ht₁ := regularChart_eventually_forall_toSpaceTime_mem c₁ h₁ (A.dom_open α) hL'c
    (fun p hp => hL'W hp)
  have ht₀ := regularChart_eventually_forall_toSpaceTime_mem c₀ h₀ (A.dom_open β) hL₀c
    (fun p hp => hL₀W hp)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ t in 𝓝 s₁, t ∈ c₁.times from mem_interior_iff_mem_nhds.1 h₁).and ht₁)
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ t in 𝓝 s₀, t ∈ c₀.times from mem_interior_iff_mem_nhds.1 h₀).and ht₀)
  -- the floor
  have hK₁c : IsCompact ((fun q => c₁.toSpaceTime (q, ⟨s₁, hs₁⟩)) '' closure (interior L)) :=
    (hLc.closure_of_subset interior_subset).image hι₁
  have hK₁s : (fun q => c₁.toSpaceTime (q, ⟨s₁, hs₁⟩)) '' closure (interior L) ⊆ A.dom α := by
    rintro _ ⟨q, hq, rfl⟩
    exact hL'W (interior_subset (hclL' hq))
  obtain ⟨η, hη, cK, hcK, hfl⟩ := A.density_lower α _ hK₁c hK₁s
  -- the window
  set δ : ℝ := min (min (ε₁ / 2) (ε₀ / 2)) (min η (-s₁ / 2)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hη (by linarith))
  have hδ₁ : δ ≤ ε₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀ : δ ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ -s₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hwin₁ : ∀ t ∈ Icc (s₁ - δ) (s₁ + δ), t ∈ c₁.times ∧
      ∀ hh : t ∈ c₁.times, ∀ p ∈ L', c₁.toSpaceTime (p, ⟨t, hh⟩) ∈ A.dom α := by
    intro t ht
    apply hb₁
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hwin₀ : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), t ∈ c₀.times ∧
      ∀ hh : t ∈ c₀.times, ∀ p ∈ L₀, c₀.toSpaceTime (p, ⟨t, hh⟩) ∈ A.dom β := by
    intro t ht
    apply hb₀
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hshift : ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), σ + (s₁ - s₀) ∈ Icc (s₁ - δ) (s₁ + δ) :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hT₁ : Icc (s₁ - δ) (s₁ + δ) ⊆ c₁.times := fun t ht => (hwin₁ t ht).1
  have hT₀ : Icc (s₀ - δ) (s₀ + δ) ⊆ c₀.times := fun t ht => (hwin₀ t ht).1
  -- the `δ`-shrinking step: the closed windows lie in the open time intervals
  have hint₁ : ∀ t ∈ Icc (s₁ - δ) (s₁ + δ), t ∈ interior c₁.times := by
    intro t ht
    refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε₁ / 2, by linarith, ?_⟩)
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hd : dist y s₁ < ε₁ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact (hb₁ hd).1
  have hint₀ : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), t ∈ interior c₀.times := by
    intro t ht
    refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε₀ / 2, by linarith, ?_⟩)
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hd : dist y s₀ < ε₀ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact (hb₀ hd).1
  refine ⟨interior L, isOpen_interior, hpL, hLc.closure_of_subset interior_subset, δ, hδ,
    by linarith, fun σ hσ => ⟨hT₀ hσ, hT₁ (hshift σ hσ)⟩, ⟨cK, hcK, ?_⟩, ?_, ?_⟩
  · -- the floor, from `density_lower` at `σ - s₀`
    filter_upwards [hfl] with k hk σ hσ q hq
    have h := hk (σ - s₀) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ _ ⟨q, hq, rfl⟩
    have e : (Z (φ (κ k))).T + σ + (s₁ - s₀) =
        (Z (φ (κ k))).T + ((c₁.toSpaceTime (q, ⟨s₁, hs₁⟩)).time : ℝ) + (σ - s₀) := by
      change _ = (Z (φ (κ k))).T + s₁ + (σ - s₀)
      ring
    rw [thm1560RowSliceMap_of_mem _ _ _ hs₁, e]
    exact h
  · -- the local-diffeomorphism property
    have hi₁ := h1 Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α c₁ L' (s₁ - δ) (s₁ + δ)
      hL'c hT₁ (fun t ht hh q hq => (hwin₁ t ht).2 hh q hq)
    have hi₀ := h1 Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A β c₀ L₀ (s₀ - δ) (s₀ + δ)
      hL₀c hT₀ (fun t ht hh q hq => (hwin₀ t ht).2 hh q hq)
    filter_upwards [hi₁, hi₀, A.eventually_slice_smooth α, A.eventually_slice_smooth β,
      A.eventually_injOn α, A.eventually_injOn β] with k hb₁ hb₀ hsm₁ hsm₀ hin₁ hin₀ σ hσ
    have hσt := hshift σ hσ
    have hm₁ : σ + (s₁ - s₀) ∈ c₁.times := hT₁ hσt
    have hm₀ : σ ∈ c₀.times := hT₀ hσ
    have hf₁ : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c₁ (σ + (s₁ - s₀)) =
        fun y => A.map α k (c₁.toSpaceTime (y, ⟨σ + (s₁ - s₀), hm₁⟩)) :=
      funext (thm1560RowSliceMap_of_mem _ _ _ hm₁)
    have hf₀ : thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ σ =
        fun y => A.map β k (c₀.toSpaceTime (y, ⟨σ, hm₀⟩)) :=
      funext (thm1560RowSliceMap_of_mem _ _ _ hm₀)
    have hd₁ : ∀ q ∈ interior L', c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hm₁⟩) ∈ A.dom α :=
      fun q hq => (hwin₁ _ hσt).2 hm₁ q (interior_subset hq)
    have hd₀ : ∀ p ∈ interior L₀, c₀.toSpaceTime (p, ⟨σ, hm₀⟩) ∈ A.dom β :=
      fun p hp => (hwin₀ _ hσ).2 hm₀ p (interior_subset hp)
    rw [hf₁, hf₀]
    refine ⟨⟨interior L', isOpen_interior, hclL', (hsm₁ c₁ _ hm₁).mono hd₁, ?_,
        fun q hq => hb₁ _ hσt hm₁ q (interior_subset hq)⟩,
      ⟨interior L₀, isOpen_interior, hvL₀, (hsm₀ c₀ _ hm₀).mono hd₀, ?_,
        fun p hp => hb₀ σ hσ hm₀ p (interior_subset hp)⟩⟩
    · intro q₁ hq₁ q₂ hq₂ h12
      have hx := hin₁ _ (hd₁ q₁ hq₁) _ (hd₁ q₂ hq₂) rfl h12
      exact congrArg Prod.fst (c₁.isOpenEmbedding_toSpaceTime.injective hx)
    · intro q₁ hq₁ q₂ hq₂ h12
      have hx := hin₀ _ (hd₀ q₁ hq₁) _ (hd₀ q₂ hq₂) rfl h12
      exact congrArg Prod.fst (c₀.isOpenEmbedding_toSpaceTime.injective hx)
  · -- the convergence of the transplant families
    intro w hw hwc hwO e f hfam
    exact h2 Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
      v hv hvc L' δ hL'c hδ (fun σ hσ => ⟨hint₀ σ hσ, hint₁ _ (hshift σ hσ)⟩)
      (fun σ hσ hh q hq => (hwin₁ _ (hshift σ hσ)).2 hh q hq)
      (fun σ hσ hh p hp => (hwin₀ σ hσ).2 hh p (interior_subset (hvL₀ hp)))
      w hw hwc (hwO.trans (interior_subset.trans (hLL'.trans interior_subset))) e f hfam

end RicciFlow.Bamler.Structure
