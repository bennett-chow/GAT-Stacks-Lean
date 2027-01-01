/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.ClosedGraphLift
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
import DifferentialGeometry.Analysis.Schauder.Holder.CompleteSpace
import DifferentialGeometry.Analysis.Schauder.Holder.Operator

/-!
# Bounded lifts of localized smooth linear families

A locally uniformly bounded linear family of smooth functions, multiplied by a compact
smooth cutoff, lifts continuously into every finite-order global Holder space. The
closed graph argument retains the exact pointwise action of the original family.
-/
noncomputable section
open Set
open scoped ContDiff NNReal ENNReal
namespace DifferentialGeometry.Analysis.Schauder
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isBoundedContDiffHolder_compact_smooth (k : ℕ)
    {f : V → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsBoundedContDiffHolderOn k 1 univ f := by
  have hjet (j : ℕ) : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by simp)
  have hb (j : ℕ) : ∃ M K : NNReal,
      (∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧ HolderWith K 1 (iteratedFDeriv ℝ j f) :=
    exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
      (hjet j) (hc.iteratedFDeriv j) le_rfl
  choose B L hB hL using hb
  have hrestrict : HolderWith (L k) 1 (univ.domRestrict (iteratedFDeriv ℝ k f)) := by
    intro x y
    exact hL k x y
  refine ⟨⟨fun x _ => hf.contDiffAt.of_le (by simp), hrestrict.memHolder⟩, ?_⟩
  apply ne_top_of_le_ne_top _ (eContDiffHolderGaugeOn_le B (L k) (fun j _ x _ => hB j x) hrestrict)
  exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.coe_ne_top⟩
end DifferentialGeometry.Analysis.Schauder

noncomputable section
open Set Filter
open scoped ContDiff Topology BoundedContinuousFunction
namespace DifferentialGeometry.Analysis.Schauder
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem localized_smooth_holder_lift (k : ℕ)
    (R : E →ₗ[ℝ] (V → ℝ)) {U : Set V} (hU : IsOpen U)
    (hR : ∀ e, ContDiffOn ℝ ∞ (R e) U)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ e x, x ∈ U → ‖R e x‖ ≤ C * ‖e‖)
    (η : V → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) :
    ∃ T : E →L[ℝ] ContDiffHolderSpace («V» := V) (F := ℝ) k 1,
      ∀ e x, T e x = η x * R e x := by
  let w : E → V → ℝ := fun e x => η x * R e x
  have hws (e : E) : ContDiff ℝ ∞ (w e) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport η
    · exact hη.contDiffAt.mul ((hR e).contDiffAt (hU.mem_nhds (hηU hx)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with z hz
      change η z * R e z = 0
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hwc (e : E) : HasCompactSupport (w e) := hηc.mul_right
  obtain ⟨B, hB⟩ := hηc.exists_bound_of_continuous hη.continuous
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hwbound (e : E) (x : V) : ‖w e x‖ ≤ (D * C) * ‖e‖ := by
    change ‖η x * R e x‖ ≤ _
    by_cases hx : x ∈ U
    · rw [norm_mul]
      calc
        ‖η x‖ * ‖R e x‖ ≤ D * (C * ‖e‖) :=
          mul_le_mul ((hB x).trans (le_max_left _ _)) (hbound e x hx) (norm_nonneg _) hD
        _ = (D * C) * ‖e‖ := by ring
    · rw [image_eq_zero_of_notMem_tsupport (fun hz => hx (hηU hz)), zero_mul, norm_zero]
      positivity
  let L : E →ₗ[ℝ] (V →ᵇ ℝ) :=
    { toFun := fun e => BoundedContinuousFunction.ofNormedAddCommGroup
        (w e) (hws e).continuous ((D * C) * ‖e‖) (hwbound e)
      map_add' := fun e f => by
        apply DFunLike.ext
        intro x
        change η x * R (e + f) x = η x * R e x + η x * R f x
        rw [map_add]
        exact mul_add _ _ _
      map_smul' := fun c e => by
        apply DFunLike.ext
        intro x
        change η x * R (c • e) x = c * (η x * R e x)
        rw [map_smul]
        change η x * (c * R e x) = c * (η x * R e x)
        ring }
  let A := contDiffHolderSpaceToBoundedContinuousFunction («V» := V) (F := ℝ) k 1
  let Bmap : E →L[ℝ] (V →ᵇ ℝ) := L.mkContinuous (D * C) (by
    intro e
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (hwbound e))
  have hA : Function.Injective A := by
    intro f g h
    apply contDiffHolderSpace_ext
    intro x
    exact congrArg (fun q : V →ᵇ ℝ => q x) h
  have hrange : Bmap.range ≤ A.range := by
    rintro _ ⟨e, rfl⟩
    refine ⟨⟨w e, isBoundedContDiffHolder_compact_smooth k (hws e) (hwc e)⟩, ?_⟩
    apply DFunLike.ext
    intro x
    rfl
  obtain ⟨T, hT, _⟩ := Bmap.exists_unique_lift_of_range_le A hA hrange
  refine ⟨T, fun e x => ?_⟩
  exact congrArg (fun q : E →L[ℝ] (V →ᵇ ℝ) => q e x) hT
end DifferentialGeometry.Analysis.Schauder
