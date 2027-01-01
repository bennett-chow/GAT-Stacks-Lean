/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import DifferentialGeometry.Geometry.Metric.LieDerivative.Flow

/-! # Finite metric scaling along regular shrinking characteristics -/
noncomputable section
open Set DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]

/-- If the regular characteristic flow exists on the slab, its pullback metric divided by
the age is constant. The Lie terms cancel before integrating in time. -/
theorem characteristic_pullback_metric_div_age_const
    (g : ℝ → SmoothRiemannianMetric I M) (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A T : ℝ} (past : T ≤ A) (hg : MetricFamilyLocallySmoothOn g 0 T)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (flow : ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) (Ioo 0 T ×ˢ univ))
    (ode : ∀ x t, t ∈ Ioo 0 T → HasMFDerivWithinAt 𝓘(ℝ) I (fun r => Φ r x) (Ici 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-(X t (Φ t x)))))
    (metric : ∀ t ∈ Ioo 0 T, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w)
        (lieDerivMetric (g t) (X t) x v w - (g t).inner x v w / (A-t)) t)
    (x : M) (v w : TangentSpace I x) :
    let G (r : ℝ) := (g r).inner (Φ r x) (mfderiv I I (Φ r) x v) (mfderiv I I (Φ r) x w)
    ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, G s / (A-s) = G t / (A-t) := by
  intro G
  have deriv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt G (-G t / (A-t)) t := by
    have cf := characteristic_metric_pairing_joint_contMDiffAt g hg ht (fun r y => Φ r y) x v w
      (flow.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩))
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt] at cf
    have joint : DifferentiableAt ℝ (evalFormTwoVar g Φ x v w) (t,t) :=
      cf.differentiableAt (by simp)
    have position := flow_metric_pairing_hasDerivWithinAt_of_neg_velocity (g t) X T Φ ode flow
      t ht x v w
    have time := metric t ht (Φ t x) (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w)
    have diag := deTurck_evalForm_chain_hasDerivWithinAt g Φ t ht.1.le x v w _ _
      time.hasDerivWithinAt position joint.hasFDerivAt.hasFDerivWithinAt
    apply (diag.hasDerivAt (Ici_mem_nhds ht.1)).congr_deriv
    dsimp only [G]
    ring
  have fixed (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r => G r / (A-r)) 0 t := by
    have pos := sub_pos.mpr (ht.2.trans_le past)
    have d := (deriv t ht).div ((hasDerivAt_id t).const_sub A) pos.ne'
    apply d.congr_deriv
    simp only [id_eq]
    field_simp [pos.ne']
    ring
  exact fun _ hs _ ht => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (fixed r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (fixed r hr).deriv) hs ht

end RicciFlow.VolumeDichotomy
