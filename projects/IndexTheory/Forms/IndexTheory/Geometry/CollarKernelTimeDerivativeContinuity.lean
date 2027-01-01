import IndexTheory.Geometry.CollarKernelTimeContinuity
import IndexTheory.Geometry.CollarKernelTimeMinus

/-! # Joint continuity of collar heat time derivatives -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta

private theorem continuousOn_of_lower_coordinate_bounds {X F : Type*}
    [TopologicalSpace X] [TopologicalSpace F] {D : Set X} {f : X → F} {a b : X → ℝ}
    (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (hf : ∀ A : ℝ, ContinuousOn f {x | x ∈ D ∧ -A ≤ a x ∧ -A ≤ b x}) :
    ContinuousOn f D := by
  intro x hx
  let A := max (-a x) (-b x) + 1
  have hax : -A < a x := by dsimp [A]; linarith [le_max_left (-a x) (-b x)]
  have hbx : -A < b x := by dsimp [A]; linarith [le_max_right (-a x) (-b x)]
  have hc := hf A x ⟨hx, hax.le, hbx.le⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [ha x hx (Ioi_mem_nhds hax), hb x hx (Ioi_mem_nhds hbx),
    self_mem_nhdsWithin] with y hay hby hy
  exact ⟨hy, hay.le, hby.le⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- The actual positive heat time derivative is jointly continuous on the collar,
without a prescribed bound on the normal coordinates. -/
theorem continuousOn_cylKernel4Dt_collar {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × M × M => cylKernel4Dt WY WM h oY c c.symm w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
        (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0} := by
  refine continuousOn_of_lower_coordinate_bounds
    (a := fun w : ℝ × M × M => (c.symm w.2.1).2)
    (b := fun w : ℝ × M × M => (c.symm w.2.2).2) ?_ ?_ ?_
  · exact c.symm.contMDiffOn.continuousOn.snd.comp
      (continuous_fst.comp continuous_snd).continuousOn fun w hw => hw.2.1.1
  · exact c.symm.contMDiffOn.continuousOn.snd.comp
      (continuous_snd.comp continuous_snd).continuousOn fun w hw => hw.2.1.2
  · intro A
    exact (continuousOn_cylKernel4Dt_time WY WM h oY c c.symm c.open_source c.contMDiffOn
      c.open_target c.symm.contMDiffOn (fun z hz => c.toPartialEquiv.map_target hz) ht₀ A).mono
      fun w hw => ⟨hw.1.1, hw.1.2.1, ⟨hw.1.2.2.1, hw.2.1⟩, hw.1.2.2.2, hw.2.2⟩

/-- The actual negative heat time derivative is jointly continuous on the collar,
without a prescribed bound on the normal coordinates. -/
theorem continuousOn_cylKernel4MinusDt_collar {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun w : ℝ × M × M => cylKernel4MinusDt WY WM h oY c c.symm w.1 w.2.1 w.2.2)
      {w | w.1 ∈ Icc t₀ 1 ∧ (w.2.1 ∈ c.target ∧ w.2.2 ∈ c.target) ∧
        (c.symm w.2.1).2 ≤ 0 ∧ (c.symm w.2.2).2 ≤ 0} := by
  refine continuousOn_of_lower_coordinate_bounds
    (a := fun w : ℝ × M × M => (c.symm w.2.1).2)
    (b := fun w : ℝ × M × M => (c.symm w.2.2).2) ?_ ?_ ?_
  · exact c.symm.contMDiffOn.continuousOn.snd.comp
      (continuous_fst.comp continuous_snd).continuousOn fun w hw => hw.2.1.1
  · exact c.symm.contMDiffOn.continuousOn.snd.comp
      (continuous_snd.comp continuous_snd).continuousOn fun w hw => hw.2.1.2
  · intro A
    exact (continuousOn_cylKernel4MinusDt_time WY WM h oY c c.symm c.open_source c.contMDiffOn
      c.open_target c.symm.contMDiffOn (fun z hz => c.toPartialEquiv.map_target hz) ht₀ A).mono
      fun w hw => ⟨hw.1.1, hw.1.2.1, ⟨hw.1.2.2.1, hw.2.1⟩, hw.1.2.2.2, hw.2.2⟩

end IndexTheory.Collar
