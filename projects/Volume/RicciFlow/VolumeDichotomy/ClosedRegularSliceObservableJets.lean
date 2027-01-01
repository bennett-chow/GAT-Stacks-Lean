/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceTransitionJetsNearPoint
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Differentiating smooth tests through changes of physical chart -/
noncomputable section
open Set Filter Function Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- On a ball around the specified point, every smooth target observable has
convergent source derivatives of every order. The smaller ball works for all
observables, including those supported across the boundary of the overlap. -/
theorem closedRegularSlice_observable_jets_near_point
    (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (φ : ℕ → M → N) (η : M → N)
    (sφ : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (φ k))
    (sη : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ η) (p : M)
    (joint : Tendsto (fun v : ℕ × M => φ v.1 v.2) (atTop ×ˢ 𝓝 p) (𝓝 (η p))) :
    let x := metricChartEuclideanEquiv m p (extChartAt 𝓘(ℝ, E) p p)
    let w := (extChartAt 𝓘(ℝ, E) p).symm ∘ (metricChartEuclideanEquiv m p).symm
    ∀ r : ℝ, 0 < r → MapCInfConvergenceOnCompacts (ball x r)
      (fun k => euclideanChartExpression m g (φ k) p (η p))
      (euclideanChartExpression m g η p (η p)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ f : N → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
        MapCInfConvergenceOnCompacts (ball x δ) (fun k z => f (φ k (w z)))
          (fun z => f (η (w z))) := by
  intro x w r hr jets
  let A := metricChartEuclideanEquiv m p
  let q := η p
  let B := metricChartEuclideanEquiv g q
  let c := extChartAt 𝓘(ℝ, E) p
  let b := extChartAt 𝓘(ℝ, F) q
  let Z := B.symm ⁻¹' b.target
  have oZ : IsOpen Z := (isOpen_extChartAt_target q).preimage B.symm.continuous
  have nb : b.source ∈ 𝓝 q := extChartAt_source_mem_nhds q
  obtain ⟨J,hJ,S,hS,land⟩ := Filter.mem_prod_iff.mp (joint.eventually_mem nb)
  have aw : Tendsto (fun z => A.symm z) (𝓝 x) (𝓝 (c p)) :=
    (A.symm_apply_apply (c p)) ▸ A.symm.continuousAt.tendsto
  have back : Tendsto w (𝓝 x) (𝓝 p) := by
    simpa only [extChartAt_to_inv] using
      (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, E)) (mem_extChartAt_source p)).tendsto.comp aw
  have src : c.target ∈ 𝓝 (c p) :=
    (isOpen_extChartAt_target p).mem_nhds (c.map_source (mem_extChartAt_source p))
  have near : ball x r ∩ (A.symm ⁻¹' c.target ∩ w ⁻¹' (S ∩ η ⁻¹' b.source)) ∈ 𝓝 x :=
    inter_mem (ball_mem_nhds x hr) (inter_mem (aw.eventually_mem src)
      (back.eventually_mem (inter_mem hS (sη.continuous.continuousAt.preimage_mem_nhds nb))))
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp near
  let U := ball x δ
  have inChart : MapsTo A.symm U c.target := fun _ hz => (sub hz).2.1
  have inLimit (z) (hz : z ∈ U) : η (w z) ∈ b.source := (sub hz).2.2.2
  obtain ⟨o,after⟩ := eventually_atTop.mp hJ
  have inRow (k z) (hz : z ∈ U) : φ (k+o) (w z) ∈ b.source :=
    @land (k+o,w z) ⟨after _ (Nat.le_add_left _ _),(sub hz).2.2.1⟩
  let expr (f : M → N) := euclideanChartExpression m g f p q
  have maps (f : M → N) (hf : ∀ z ∈ U, f (w z) ∈ b.source) : MapsTo (expr f) U Z := by
    intro z hz
    change B.symm (B (b (f (w z)))) ∈ b.target
    rw [B.symm_apply_apply]
    exact b.map_source (hf z hz)
  have smooth (f : M → N) (sf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
      (hf : ∀ z ∈ U, f (w z) ∈ b.source) : ContDiffOn ℝ ∞ (expr f) U := by
    exact (B.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := q)).comp
      (sf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).comp
        A.symm.contDiff.contMDiff.contMDiffOn inChart)) (fun z hz => by
          change f (w z) ∈ (chartAt F q).source
          simpa only [b,extChartAt_source] using hf z hz))).contDiffOn
  have tails : MapCInfConvergenceOnCompacts U (fun k => expr (φ (k+o))) (expr η) :=
    fun K hK hKU j => (jets.comp_subseq (strictMono_id.add_const o)) K hK
      (fun z hz => (sub (hKU hz)).1) j
  refine ⟨δ,hδ,?_⟩
  intro f sf
  let obs z := f (b.symm (B.symm z))
  have so : ContDiffOn ℝ ∞ obs Z := (sf.comp_contMDiffOn
    ((contMDiffOn_extChartAt_symm q).comp B.symm.contDiff.contMDiff.contMDiffOn
      (fun _ hz => hz : MapsTo B.symm Z b.target))).contDiffOn
  have comp := tails.comp_of_finiteDimensional isOpen_ball oZ
    (mapCInfConvergence_const (U := Z) obs) (fun k => smooth _ (sφ _) (inRow k))
    (smooth _ sη inLimit) (fun _ => so) so (maps _ inLimit) (fun k => maps _ (inRow k))
  have val (l : M → N) (z) (h : l (w z) ∈ b.source) : obs (expr l z) = f (l (w z)) := by
    change f (b.symm (B.symm (B (b (l (w z)))))) = f (l (w z))
    rw [B.symm_apply_apply,b.left_inv h]
  have tail := comp.congr isOpen_ball
    (fun k z hz => (val _ z (inRow k z hz)).symm)
    (fun z hz => (val _ z (inLimit z hz)).symm)
  intro K hK hKU order ε hε
  obtain ⟨i,hi⟩ := tail K hK hKU order ε hε
  refine ⟨i+o,fun k hk => ?_⟩
  have e : k-o+o = k := Nat.sub_add_cancel (by omega)
  simpa only [e] using hi (k-o) (by omega)

end RicciFlow.VolumeDichotomy
