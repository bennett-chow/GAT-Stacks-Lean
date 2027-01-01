/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedKernelLocalIsometries
import RicciFlow.VolumeDichotomy.ClosedRegularKernelProfileCutoffVariation

/-! # Signed kernel transport near each point of a prescribed earlier chart -/
noncomputable section
open Set Filter Metric TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Calculus Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A single neighborhood of the earlier point works for all the parameters
of the given later pole curve. Its chart cylinder ends strictly before the
fixed time of that curve. -/
theorem closedRegularChart_kernel_transport_near_point
    (A B : F.RegularChart) (hdim : 0 < A.dim)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : A.times) (hs : (s : ℝ) ∈ interior A.times) (d : B.times) (hsd : (s : ℝ) < d)
    (V : Opens B.Carrier) (f : A.Carrier → ℝ) (v : B.Carrier → ℝ)
    (hf : ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ f)
    (harm : ∀ U : Opens A.Carrier, ∀ y : U,
      let m := (A.metric s).restrictOpen U
      laplacian (LeviCivita m) m (f ∘ Subtype.val) y = 0)
    (H : ∀ U : Opens A.Carrier, (U : Set A.Carrier).Nonempty →
      RegularChartSignedHeatCommutation A B s.property d.property U V f v)
    (γ : ℝ → V) {J : Set ℝ} (hJ : IsOpen J)
    (hγ : IsMIntegralCurveOn γ (gradientFun ((B.metric d).restrictOpen V) (v ∘ Subtype.val)) J)
    (x : A.Carrier) :
    ∃ U : Opens A.Carrier, x ∈ U ∧
      ClosedLineKernelTransport ((A.metric s).restrictOpen U) (f ∘ Subtype.val) J
        (fun q (y : U) => F.regularPartHeatKernel (B.toSpaceTime ((γ q).val,d))
          (A.toSpaceTime (y.val,s))) := by
  classical
  obtain ⟨a,b,hab,hband⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds hs)
  obtain ⟨t₂, hst₂, h₂⟩ := exists_between (lt_min hab.2 hsd)
  obtain ⟨t₁, hst₁, h₁₂⟩ := exists_between hst₂
  have ht₂ := hband ⟨hab.1.trans hst₂, h₂.trans_le (min_le_left _ _)⟩
  let c := extChartAt (𝓡 A.dim) x
  let T := toEuclidean (E := EuclideanSpace ℝ (Fin A.dim))
  let p := T (c x)
  have target : IsOpen (T.symm ⁻¹' c.target) := (isOpen_extChartAt_target x).preimage
    T.symm.continuous
  have hx : p ∈ T.symm ⁻¹' c.target := by
    change T.symm (T (c x)) ∈ c.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target x
  obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp target p hx
  let R := min (ρ / 2) 1
  have hR : 0 < R := lt_min (half_pos hρ) one_pos
  let C : F.ChartCylinder := {
    chart := A
    dim_pos := hdim
    center := x
    ballCenter := p
    radius := R
    radius_pos := hR
    radius_le_one := min_le_right _ _
    closedBall_subset := (closedBall_subset_ball ((min_le_left _ _).trans_lt
      (half_lt_self hρ))).trans hsub
    τ₀ := s
    τ₁ := t₁
    τ₂ := t₂
    mem₀ := ⟨s.property, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
    mem₂ := ⟨interior_subset ht₂, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht₂)⟩
    lt₀₁ := hst₁
    lt₁₂ := h₁₂ }
  have near : c.source ∩ (fun z => T (c z)) ⁻¹' ball p (R/2) ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((T.continuous.continuousAt.comp (continuousAt_extChartAt x))
        (Metric.ball_mem_nhds p (half_pos hR)))
  obtain ⟨D, hD, hDo, hxD⟩ := mem_nhds_iff.mp near
  let U : Opens A.Carrier := ⟨D,hDo⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 A.dim) U.isOpen)
  let X (q : ℝ) := B.toSpaceTime ((γ q).val,d)
  let m := (A.metric s).restrictOpen U
  have sm : ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ (f ∘ (Subtype.val : U → _)) := hf.comp contMDiff_subtype_val
  have moving : ContinuousOn X J := B.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn hγ.continuousOn).prodMk continuousOn_const)
  have active : (s : ℝ) ∈ Icc C.τ₀ C.τ₁ := ⟨le_rfl,hst₁.le⟩
  have endBefore : C.τ₂ < d := h₂.trans_le (min_le_right _ _)
  have domain : (U : Set A.Carrier) ⊆ c.source := fun y hy => (hD hy).1
  have inner (y : U) : T (c y.val) ∈ closedBall p (R/2) :=
    ball_subset_closedBall ((hD y.property).2)
  have slices := closedChart_kernel_regular_slices_along_curve C hI hIl s hs U X
    (J := J) moving (fun _ : ℝ => hsd)
  exact ⟨U,hxD,slices.1,fun q _ => slices.2 q,
    closedChart_kernel_directional_along_curve C hI hIl s active U domain (half_lt_self hR) inner m
      (f ∘ Subtype.val) sm X moving (fun _ _ => endBefore),
    closedRegularChart_kernel_on_signed_gradient_curve C B hI hIl s active hs d endBefore U V
      domain (half_lt_self hR) inner (f ∘ Subtype.val) (v ∘ Subtype.val) sm (harm U)
      (H U ⟨x,hxD⟩) γ hJ hγ⟩

end RicciFlow.VolumeDichotomy
