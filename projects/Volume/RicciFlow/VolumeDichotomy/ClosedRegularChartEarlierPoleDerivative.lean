/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedEarlierKernelPathContinuity
import RicciFlow.VolumeDichotomy.ClosedRegularChartKernelTransportNeighborhood

/-! # Continuity of the earlier path derivative of the ordinary kernel on a regular chart -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Along a smooth earlier path, the time derivative of the actual regular kernel
is continuous jointly in the earlier time and the parameter of any continuous later pole.
The admissible mixed-jet cylinder is found inside the prescribed earlier chart. -/
theorem closedRegularChart_continuousAt_earlier_path_derivative (A : F.RegularChart)
    (hdim : 0 < A.dim) (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (X : ℝ → F.SpaceTime) (γ : ℝ → A.Carrier) {s d : ℝ} (hs : s ∈ interior A.times)
    (before : s < (X d).time) (hX : ContinuousAt X d)
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 A.dim) 1 γ s) :
    ContinuousAt (fun q : ℝ × ℝ =>
      deriv (fun b => A.chartValue (F.regularPartHeatKernel (X q.1)) b (γ b)) q.2) (d,s) := by
  classical
  obtain ⟨a,b,hab,window⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hs)
  obtain ⟨t₀,h₀,hs₀⟩ := exists_between hab.1
  obtain ⟨t₂,h₂,hr₂⟩ := exists_between (lt_min hab.2 before)
  obtain ⟨t₁,h₁,h₁₂⟩ := exists_between h₂
  let e := extChartAt (𝓡 A.dim) (γ s)
  let T := toEuclidean (E := EuclideanSpace ℝ (Fin A.dim))
  let Y (t : ℝ) := T (e (γ t))
  have op : IsOpen (T.symm ⁻¹' e.target) :=
    (isOpen_extChartAt_target _).preimage T.symm.continuous
  have mem : Y s ∈ T.symm ⁻¹' e.target := by
    change T.symm (T (e (γ s))) ∈ e.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target _
  obtain ⟨ρ,hρ,inside⟩ := Metric.isOpen_iff.mp op (Y s) mem
  let R := min (ρ/2) 1
  have hR : 0 < R := lt_min (half_pos hρ) one_pos
  have adm (t : ℝ) (ht : t ∈ Ioo a b) : t ∈ A.openTimes :=
    ⟨interior_subset (window ht),mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
      (window ht))⟩
  let C : F.ChartCylinder := {
    chart := A
    dim_pos := hdim
    center := γ s
    ballCenter := Y s
    radius := R
    radius_pos := hR
    radius_le_one := min_le_right _ _
    closedBall_subset := (closedBall_subset_ball ((min_le_left _ _).trans_lt
      (half_lt_self hρ))).trans inside
    τ₀ := t₀
    τ₁ := t₁
    τ₂ := t₂
    mem₀ := adm _ ⟨h₀,hs₀.trans hab.2⟩
    mem₂ := adm _ ⟨hab.1.trans h₂,hr₂.trans_le (min_le_left _ _)⟩
    lt₀₁ := hs₀.trans h₁
    lt₁₂ := h₁₂ }
  have chart : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ,EuclideanSpace ℝ (Fin A.dim))) 1
      (fun t => e (γ t)) s := (contMDiffAt_extChartAt (I := 𝓡 A.dim)).comp s hγ
  have sm : ContDiffAt ℝ 1 Y s := T.contDiff.contDiffAt.comp s (contMDiffAt_iff_contDiffAt.mp chart)
  have dy : ∀ᶠ t in 𝓝 s, HasDerivAt Y (deriv Y t) t :=
    (sm.eventually (by simp)).mono fun t h => (h.differentiableAt (by simp)).hasDerivAt
  have cw : ContinuousAt (deriv Y) s :=
    (sm.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have vel := closedChart_continuousAt_earlier_kernel_path_derivative C hI past X Y (deriv Y)
    hX (hr₂.trans_le (min_le_right _ _)) (half_lt_self hR) ⟨neg_lt_neg h₁,neg_lt_neg hs₀⟩
    (mem_ball_self (half_pos hR)) dy cw
  have agree : ∀ᶠ t in 𝓝 s, ∀ p : F.SpaceTime,
      C.rep p (-t) (Y t) = A.chartValue (F.regularPartHeatKernel p) t (γ t) := by
    filter_upwards [hγ.continuousAt (extChartAt_source_mem_nhds (I := 𝓡 A.dim) (γ s))] with t ht p
    change A.reflectedKernelChart (γ s) p (-t) (T (e (γ t))) = _
    rw [A.reflectedKernelChart_apply,neg_neg,ContinuousLinearEquiv.symm_apply_apply,e.left_inv ht]
  apply vel.congr
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_eventually_nhds.mpr agree)]
    with q hq
  apply Filter.EventuallyEq.deriv_eq
  exact hq.mono (fun t eq => eq (X q.1))

end RicciFlow.VolumeDichotomy
