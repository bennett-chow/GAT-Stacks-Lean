/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentMetric
public import Smoothability.LinearAlgebra.ComplexInvariantInnerProduct

/-! # Hermitian inner-product data on the original Kummer tangent fibres

The original complex scalar action is retained. This supplies algebraic positive Hermitian
forms, without installing a new norm or changing any original fibre topology.
-/

public section
noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Smoothability.Kummer

local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

/-- The genuine Hermitian inner product determined by the constructed compatible real metric. -/
@[expose, instance_reducible] def surfaceTangentHermitianCore (x : Surface) :
    InnerProductSpace.Core ℂ (TangentSpace IC x) :=
  complexInvariantInnerProductCore (surfaceTangentComplexInvariantMetric.inner x).toBilinForm
    ⟨surfaceTangentComplexInvariantMetric.symm x⟩
    (surfaceTangentComplexInvariantMetric_pos x)
    (surfaceTangentComplexInvariantMetric_invariant x)

/-- The real part is exactly the previously constructed actual metric. -/
theorem surfaceTangentHermitianCore_re (x : Surface) (v w : TangentSpace IC x) :
    ((surfaceTangentHermitianCore x).inner v w).re =
      surfaceTangentComplexInvariantMetric.inner x v w :=
  complexInvariantInnerProductCore_re _ _ _ _ v w

/-- The full form uses the original complex unit and the original compatible metric. -/
theorem surfaceTangentHermitianCore_apply (x : Surface) (v w : TangentSpace IC x) :
    (surfaceTangentHermitianCore x).inner v w =
      (surfaceTangentComplexInvariantMetric.inner x v w : ℂ) +
        Complex.I * (surfaceTangentComplexInvariantMetric.inner x (Complex.I • v) w : ℂ) :=
  complexInvariantInnerProductCore_apply _ _ _ _ v w

/-- Its Hermitian norm square is positive on every nonzero original tangent vector. -/
theorem surfaceTangentHermitianCore_pos (x : Surface) (v : TangentSpace IC x) (hv : v ≠ 0) :
    0 < ((surfaceTangentHermitianCore x).inner v v).re := by
  rw [surfaceTangentHermitianCore_re]
  exact surfaceTangentComplexInvariantMetric_pos x v hv

private theorem contMDiffOn_metric_eval {s : Set Surface}
    (v w : ∀ x : Surface, TangentSpace IC x)
    (hv : ContMDiffOn IR ((IR).prod IR) ∞ (fun x => TotalSpace.mk' (ℂ × ℂ) x (v x)) s)
    (hw : ContMDiffOn IR ((IR).prod IR) ∞ (fun x => TotalSpace.mk' (ℂ × ℂ) x (w x)) s) :
    ContMDiffOn IR 𝓘(ℝ) ∞
      (fun x => surfaceTangentComplexInvariantMetric.inner x (v x) (w x)) s := by
  have h := surfaceTangentComplexInvariantMetric.contMDiff.contMDiffOn.clm_bundle_apply₂ hv hw
  intro x hx
  have hh := h x hx
  simp only [contMDiffWithinAt_totalSpace] at hh
  exact hh.2

/-- The actual Hermitian pairings of smooth local sections depend smoothly on the base point. -/
theorem surfaceTangentHermitianCore_contMDiffOn_eval {s : Set Surface}
    (v w : ∀ x : Surface, TangentSpace IC x)
    (hv : ContMDiffOn IR ((IR).prod IR) ∞ (fun x => TotalSpace.mk' (ℂ × ℂ) x (v x)) s)
    (hw : ContMDiffOn IR ((IR).prod IR) ∞ (fun x => TotalSpace.mk' (ℂ × ℂ) x (w x)) s) :
    ContMDiffOn IR 𝓘(ℝ, ℂ) ∞
      (fun x => (surfaceTangentHermitianCore x).inner (v x) (w x)) s := by
  let : ∀ x : Surface, ContinuousSMul ℝ (TangentSpace IC x) :=
    vectorBundle_fiber_continuousSMul ℝ (ℂ × ℂ) (TangentSpace IC (M := Surface))
  have hJ := (contMDiff_complexBundleI (IB := IR)
    (F := ℂ × ℂ) (E := TangentSpace IC (M := Surface))).contMDiffOn.clm_bundle_apply hv
  have h1 := Complex.ofRealCLM.contMDiff.comp_contMDiffOn (contMDiffOn_metric_eval v w hv hw)
  have h2 := Complex.ofRealCLM.contMDiff.comp_contMDiffOn
    (contMDiffOn_metric_eval (fun x => complexBundleI (F := ℂ × ℂ) x (v x)) w hJ hw)
  have h := h1.add ((Complex.I • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn h2)
  apply h.congr
  intro x _
  change (surfaceTangentHermitianCore x).inner (v x) (w x) =
    (surfaceTangentComplexInvariantMetric.inner x (v x) (w x) : ℂ) +
      Complex.I * (surfaceTangentComplexInvariantMetric.inner x
        (complexBundleI (F := ℂ × ℂ) x (v x)) (w x) : ℂ)
  rw [complexBundleI_apply, surfaceTangentHermitianCore_apply]

/-- The actual Hermitian pairing is continuous over any continuous base map. -/
theorem surfaceTangentHermitianCore_continuousOn_eval_over
    {X : Type*} [TopologicalSpace X] {s : Set X} {b : X → Surface}
    (hb : ContinuousOn b s) (v w : ∀ x, TangentSpace IC (b x))
    (hv : ContinuousOn (fun x => TotalSpace.mk' (ℂ × ℂ) (b x) (v x)) s)
    (hw : ContinuousOn (fun x => TotalSpace.mk' (ℂ × ℂ) (b x) (w x)) s) :
    ContinuousOn (fun x => (surfaceTangentHermitianCore (b x)).inner (v x) (w x)) s := by
  let : ∀ x : Surface, ContinuousSMul ℝ (TangentSpace IC x) :=
    vectorBundle_fiber_continuousSMul ℝ (ℂ × ℂ) (TangentSpace IC (M := Surface))
  have hJ := (contMDiff_complexBundleI (IB := IR) (n := ∞)
    (F := ℂ × ℂ) (E := TangentSpace IC (M := Surface))).continuous.comp_continuousOn hb
      |>.clm_bundle_apply hv
  have hg := surfaceTangentComplexInvariantMetric.contMDiff.continuous.comp_continuousOn hb
  have h1 := (Bundle.Trivial.homeomorphProd Surface ℝ).continuous.comp_continuousOn
    (hg.clm_bundle_apply₂ hv hw)
  have h2 := (Bundle.Trivial.homeomorphProd Surface ℝ).continuous.comp_continuousOn
    (hg.clm_bundle_apply₂ hJ hw)
  have he := (Complex.continuous_ofReal.comp_continuousOn h1.snd).add
    ((continuousOn_const (c := Complex.I)).mul (Complex.continuous_ofReal.comp_continuousOn h2.snd))
  apply he.congr
  intro x _
  change (surfaceTangentHermitianCore (b x)).inner (v x) (w x) =
    (surfaceTangentComplexInvariantMetric.inner (b x) (v x) (w x) : ℂ) +
      Complex.I * (surfaceTangentComplexInvariantMetric.inner (b x)
        (complexBundleI (F := ℂ × ℂ) (b x) (v x)) (w x) : ℂ)
  rw [complexBundleI_apply, surfaceTangentHermitianCore_apply]


/-- The actual Hermitian pairing of continuous local sections is continuous. -/
theorem surfaceTangentHermitianCore_continuousOn_eval {s : Set Surface}
    (v w : ∀ x : Surface, TangentSpace IC x)
    (hv : ContinuousOn (fun x => TotalSpace.mk' (ℂ × ℂ) x (v x)) s)
    (hw : ContinuousOn (fun x => TotalSpace.mk' (ℂ × ℂ) x (w x)) s) :
    ContinuousOn (fun x => (surfaceTangentHermitianCore x).inner (v x) (w x)) s :=
  surfaceTangentHermitianCore_continuousOn_eval_over continuousOn_id v w hv hw

end Smoothability.Kummer
