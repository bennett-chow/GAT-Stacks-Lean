/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.LocalComparison
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.MovingGerms
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Inverse

/-! Convergence of inverse parameters in one fixed smooth model test. -/
noncomputable section
open Set Metric Manifold Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {J : Type*} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {N : Type*} [MetricSpace N]
  [ChartedSpace (Coordinates n) N]
  {C : RegularChartFamily J N M g} {P : ∀ i, M i → N} {O L : Set N}
local notation "E" => Coordinates n

theorem tendsto_uniform_at_eventual_moving {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : Set X} {f : ℕ → X → Y} {F : X → Y} (h : TendstoUniformlyOn f F atTop A)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {z : ℕ → X} (hz : ∀ᶠ i in atTop, z i ∈ A)
    {x : X} (hc : ContinuousAt F x) (ht : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => f (σ i) (z i)) atTop (𝓝 (F x)) := by
  apply (hc.tendsto.comp ht).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz,hσ.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)] with i hi hh
  simpa [Real.dist_eq,abs_of_nonneg dist_nonneg,dist_comm] using hh (z i) hi

/-- Localize an arbitrary fixed smooth model test in the same original harmonic chart along
a moving sequence. Both derivatives of its inverse parameters converge. -/
theorem RegularChartFamily.IsSecondLocalComparison.inverse_parameter_jets
    (H : C.IsSecondLocalComparison P O) (ho : IsOpen O) (hLO : L ⊆ O) (j : J)
    {w : E} (hw : w ∈ C.openWindow L j) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (e : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) N (M (σ i)) ∞)
    (hwin : ∀ i, (e i).target = C.sourceWindow L (σ i)) (hP : ∀ i, ((e i).symm : M (σ i) → N) =
      P (σ i)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → N}
    {x : ℕ → V} {z : V} (hx : Tendsto x atTop (𝓝 z)) (hθ : ContMDiffAt 𝓘(ℝ, V) (𝓡 n) ∞ θ z)
    (hθi : ∀ᶠ i in atTop, ContMDiffAt 𝓘(ℝ, V) (𝓡 n) ∞ θ (x i)) (hz : C.model j w = θ z) :
    let W i := (C.chart j (σ i)).symm ∘ e i ∘ θ
    let b := (C.model j).symm ∘ θ
    ∃ A : Set E, IsCompact A ∧ A ⊆ ball 0 (C.middle j) ∧ w ∈ A ∧
      (∀ᶠ i in atTop, W i (x i) ∈ A) ∧ b z = w ∧ ContDiffAt ℝ ∞ b z ∧
      (C.model j ∘ b =ᶠ[𝓝 z] θ) ∧ Tendsto (fun i => W i (x i)) atTop (𝓝 w) ∧
      (∀ᶠ i in atTop, ContDiffAt ℝ ∞ (W i) (x i) ∧ C.chart j (σ i) ∘ W i =ᶠ[𝓝 (x i)] e i ∘ θ) ∧
      Tendsto (fun i => fderiv ℝ (W i) (x i)) atTop (𝓝 (fderiv ℝ b z)) ∧
      Tendsto (fun i => fderiv ℝ (fderiv ℝ (W i)) (x i)) atTop (𝓝 (fderiv ℝ (fderiv ℝ b) z)) := by
  intro W b
  let m := C.model j
  have hwm := C.compactWindow_subset j (C.openWindow_subset j hw)
  have hws : w ∈ m.source := C.source_eq j ▸ ball_subset_ball (C.middle_lt j).le hwm
  have htm : θ z ∈ m.target := hz ▸ m.map_source hws
  have hb : ContDiffAt ℝ ∞ b z := contMDiffAt_iff_contDiffAt.mp
    (((C.smooth_inverse j).contMDiffAt (m.open_target.mem_nhds htm)).comp z hθ)
  have hbw : b z = w := by change m.symm (θ z) = w; rw [← hz]; exact m.left_inv hws
  have hmθ : m ∘ b =ᶠ[𝓝 z] θ := by
    filter_upwards [hθ.continuousAt.preimage_mem_nhds (m.open_target.mem_nhds htm)]
      with v hv using m.right_inv hv
  obtain ⟨r,hr,_,hsub,hcap⟩ := H.toIsLocalComparison.exists_stable_disk ho j hwm
    (hLO (interior_subset hw.2)) ((C.isOpen_openWindow L j).mem_nhds hw)
  let A := closedBall w r
  have hA : IsCompact A := isCompact_closedBall ..
  have hAm : A ⊆ ball 0 (C.middle j) := hsub.trans
    ((C.openWindow_subset j).trans (C.compactWindow_subset j))
  have hAO : MapsTo m A O := fun _ hy => hLO (interior_subset (hsub hy).2)
  have hwA : w ∈ A := mem_closedBall_self hr.le
  let T i := m.symm ∘ P (σ i) ∘ C.chart j (σ i)
  have htar : m '' closedBall w (r/2) ∈ 𝓝 (θ z) :=
    hz ▸ m.image_mem_nhds hws (closedBall_mem_nhds _ (half_pos hr))
  have hθnear := (hθ.continuousAt.tendsto.comp hx).eventually htar
  have hloc : ∀ᶠ i in atTop, W i (x i) ∈ A ∧ C.chart j (σ i) (W i (x i)) = e i (θ (x i)) ∧
      e i (θ (x i)) ∈ (C.chart j (σ i)) '' ball 0 (C.radius j) ∧ θ (x i) ∈ (e i).source := by
    filter_upwards [hσ.eventually hcap,hθnear] with i hi hi'
    obtain ⟨_,⟨a,ha,rfl⟩,hθa⟩ := hi.2 hi'
    let φ := C.chart j (σ i)
    have hat : φ a ∈ (e i).target := hwin i ▸ mem_iUnion.mpr ⟨j,a,hsub ha,rfl⟩
    have hpa : (e i).symm (φ a) = θ (x i) := (congrFun (hP i) (φ a)).trans hθa
    have heq : e i (θ (x i)) = φ a := hpa ▸ (e i).right_inv hat
    have har := ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) (hAm ha)
    have hev : W i (x i) = a := by
      change φ.symm (e i (θ (x i))) = a
      rw [heq,φ.left_inv ((C.harmonic j (σ i)).chart.source_subset har)]
    exact ⟨hev ▸ ha,hev ▸ heq.symm,heq ▸ ⟨a,har,rfl⟩,hpa ▸ (e i).map_target hat⟩
  have hrepi : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (W i) (x i) ∧
      C.chart j (σ i) ∘ W i =ᶠ[𝓝 (x i)] e i ∘ θ ∧ T i ∘ W i =ᶠ[𝓝 (x i)] b := by
    filter_upwards [hloc,hθi] with i hi hθ'
    let φ := C.chart j (σ i)
    have hφ := (C.harmonic j (σ i)).chart
    have hE := ((e i).contMDiffOn_toFun.contMDiffAt ((e i).open_source.mem_nhds hi.2.2.2))
      |>.comp (x i) hθ'
    have htgt := hφ.coordinateDiffeomorph.open_target.mem_nhds hi.2.2.1
    have hW := (hφ.smooth_inverse.contMDiffAt htgt).comp (x i) hE
    have hnear : φ ∘ W i =ᶠ[𝓝 (x i)] e i ∘ θ := by
      filter_upwards [hE.continuousAt.preimage_mem_nhds htgt] with a ha
      obtain ⟨u,hu,hh⟩ := ha
      exact φ.right_inv (hh ▸ φ.map_source (hφ.source_subset hu))
    refine ⟨contMDiffAt_iff_contDiffAt.mp hW,hnear,?_⟩
    filter_upwards [hnear,hθ'.continuousAt.preimage_mem_nhds ((e i).open_source.mem_nhds hi.2.2.2)]
      with a ha hb'
    change m.symm (P (σ i) (φ (W i a))) = m.symm (θ a)
    change φ (W i a) = e i (θ a) at ha
    rw [ha]
    exact congrArg m.symm ((congrFun (hP i).symm _).trans ((e i).left_inv hb'))
  obtain ⟨hsm,_,hv,hD⟩ := H.estimates j A hA hAm hAO
  have hDD := H.second j A hA hAm hAO
  have hwv : Tendsto (fun i => W i (x i)) atTop (𝓝 w) := by
    rw [← hbw]
    apply (hb.continuousAt.tendsto.comp hx).congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hloc,hrepi,hσ.eventually (Metric.tendstoUniformlyOn_iff.mp hv ε hε)]
      with i hi hi' hvi
    have h1 := hvi (W i (x i)) hi.1
    have h2 : T i (W i (x i)) = b (x i) := hi'.2.2.eq_of_nhds
    change dist (W i (x i)) (T i (W i (x i))) < ε at h1
    rw [h2,dist_comm] at h1
    simpa [Real.dist_eq,abs_of_nonneg dist_nonneg,dist_comm] using h1
  have hTsm : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (T i) (W i (x i)) := by
    filter_upwards [hloc,hσ.eventually hsm] with i hi hsi
    have hφ := (C.harmonic j (σ i)).chart.smooth.contMDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball ((C.middle_lt j).le.trans (C.outer_le j)) (hAm hi.1)))
    have hpc := (hsi _ hi.1).1.comp (W i (x i)) hφ
    have hmi := (C.smooth_inverse j).contMDiffAt (m.open_target.mem_nhds (hsi _ hi.1).2)
    exact contMDiffAt_iff_contDiffAt.mp (hmi.comp (W i (x i)) hpc)
  have hj := tendsto_two_jets_of_inverse_germs hx hb hTsm (hrepi.mono fun _ h => h.1)
    (hrepi.mono fun _ h => h.2.2) (tendsto_uniform_at_eventual_moving hD hσ
      (hloc.mono fun _ h => h.1) continuousAt_const hwv) (tendsto_uniform_at_eventual_moving hDD hσ
      (hloc.mono fun _ h => h.1) continuousAt_const hwv)
  exact ⟨A,hA,hAm,hwA,hloc.mono fun _ h => h.1,hbw,hb,hmθ,hwv,
    hrepi.mono fun _ h => ⟨h.1,h.2.1⟩,hj⟩

end DifferentialGeometry.HarmonicRadius
