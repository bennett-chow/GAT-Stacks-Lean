/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelLocalTranslations
import RicciFlow.VolumeDichotomy.ClosedRegularSignedHeightOnOpen

/-! # Simultaneous translations through prescribed regular points

The estimates for a moving pole are local in the earlier chart. A smaller
coordinate ball around the specified point lies in a chart cylinder whose
latest time is still strictly before the other pole.
-/
noncomputable section
open Set Filter Metric TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Calculus Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The signed curves start at the given earlier and later points; throughout
the same open parameter interval they translate both heights by that parameter
and preserve the actual two-point heat kernel. -/
def RegularChartLocalKernelTranslations (A B : F.RegularChart) (s : A.times) (d : B.times)
    (f : A.Carrier → ℝ) (g : B.Carrier → ℝ) (x : A.Carrier) (y : B.Carrier) : Prop :=
  ∃ (U : Opens A.Carrier) (V : Opens B.Carrier) (η : ℝ → U) (γ : ℝ → V) (a b : ℝ),
    0 ∈ Ioo a b ∧ (η 0).val = x ∧ (γ 0).val = y ∧
    IsMIntegralCurveOn η (gradientFun ((A.metric s).restrictOpen U) (f ∘ Subtype.val)) (Ioo a b) ∧
    IsMIntegralCurveOn γ (gradientFun ((B.metric d).restrictOpen V) (g ∘ Subtype.val)) (Ioo a b) ∧
    ∀ q ∈ Ioo a b, f (η q).val = f x + q ∧ g (γ q).val = g y + q ∧
      F.regularPartHeatKernel (B.toSpaceTime ((γ q).val,d)) (A.toSpaceTime ((η q).val,s)) =
        F.regularPartHeatKernel (B.toSpaceTime (y,d)) (A.toSpaceTime (x,s))

/-- Every ordered pair of interior points admits synchronized local kernel
translations when the same smooth heights satisfy the two slice equations
and the weak heat commutation on open neighborhoods. -/
theorem closedRegularChart_kernel_translations_at_interior_points
    (A B : F.RegularChart) (hdim : 0 < A.dim)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : A.times) (hs : (s : ℝ) ∈ interior A.times) (d : B.times) (hsd : (s : ℝ) < d)
    (f : A.Carrier → ℝ) (g : B.Carrier → ℝ)
    (hf : ContMDiff (𝓡 A.dim) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 B.dim) 𝓘(ℝ) ∞ g)
    (rigid : ∀ x : (⊤ : Opens A.Carrier),
      normGradSqFun ((A.metric s).restrictOpen ⊤) (f ∘ Subtype.val) x = 1 ∧
      hessTensorAt ((A.metric s).restrictOpen ⊤) (f ∘ Subtype.val) x = 0)
    (unit : ∀ y : (⊤ : Opens B.Carrier),
      normGradSqFun ((B.metric d).restrictOpen ⊤) (g ∘ Subtype.val) y = 1)
    (hheat : ∀ U : Opens A.Carrier, (U : Set A.Carrier).Nonempty →
      RegularChartSignedHeatCommutation A B s.property d.property U ⊤ f g)
    (x : A.Carrier) (y : B.Carrier) : RegularChartLocalKernelTranslations A B s d f g x y := by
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
  let X : U := ⟨x,hxD⟩
  let Y : (⊤ : Opens B.Carrier) := ⟨y,mem_univ _⟩
  obtain ⟨η,γ,l,r,h0,hx₀,hy₀,hη,hγ,K⟩ :=
    closedRegularChart_exists_local_kernel_translations C B hI hIl s ⟨le_rfl,hst₁.le⟩ hs d
      (h₂.trans_le (min_le_right _ _)) U ⊤ (fun z hz => (hD hz).1) (half_lt_self hR)
      (fun z => ball_subset_closedBall ((hD z.property).2)) f g (hf.comp contMDiff_subtype_val)
      (hg.comp contMDiff_subtype_val) (hheat U ⟨x,hxD⟩)
      (fun z => (closedLine_rigidity_on_chart_open (A.metric s) f hf rigid U z).2)
      (fun z => (closedLine_rigidity_on_chart_open (A.metric s) f hf rigid U z).1) unit X Y
  exact ⟨U, ⊤, η, γ, l, r, h0, congrArg Subtype.val hx₀, congrArg Subtype.val hy₀, hη, hγ, K⟩

end RicciFlow.VolumeDichotomy
