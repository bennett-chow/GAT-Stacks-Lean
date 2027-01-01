import Continuation.DiracRadialIntegral.ManifoldRadial
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Radial integration in a vector bundle with a varying base point. -/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace MeasureTheory

theorem contMDiffOn_radialIntegral_bundle
    {EP E F EB : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HP HB : Type*} [TopologicalSpace HP] [TopologicalSpace HB]
    {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
    {IB : ModelWithCorners ℝ EB HB}
    {P B : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    [TopologicalSpace B] [ChartedSpace HB B]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (n : ℕ∞) [IsManifold IP n P] [ContMDiffVectorBundle n F V IB]
    (k : ℕ) {b : P → B} {D : Set (P × E)} (hD : IsOpen D)
    (hstar : ∀ p ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r • p.2) ∈ D)
    {f : ∀ p, E → V (b p)}
    (hf : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : P × E => (⟨b p.1, f p.1 p.2⟩ : TotalSpace F V)) D) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : P × E => (⟨b p.1, radialIntegral k (f p.1) p.2⟩ : TotalSpace F V)) D := by
  let : ∀ x, CompleteSpace (V x) := fun x => VectorBundle.completeSpace ℝ F V x
  have hb : ContMDiffOn (IP.prod 𝓘(ℝ, E)) IB n (fun p : P × E => b p.1) D :=
    fun p hp => (Bundle.contMDiffWithinAt_totalSpace.mp (hf p hp)).1
  intro z hz
  let e := trivializationAt F V (b z.1)
  let W : Set (P × E) := D ∩ (fun p : P × E => b p.1) ⁻¹' e.baseSet
  have hW : IsOpen W := hb.continuousOn.isOpen_inter_preimage hD e.open_baseSet
  have hzW : z ∈ W := ⟨hz, mem_baseSet_trivializationAt F V (b z.1)⟩
  have hWstar : ∀ p ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r • p.2) ∈ W :=
    fun p hp r hr => ⟨hstar p hp.1 r hr, hp.2⟩
  have hcoord := (e.contMDiffOn_iff (s := W)
    (f := fun p : P × E => (⟨b p.1, f p.1 p.2⟩ : TotalSpace F V))
    (fun p hp => e.mem_source.mpr hp.2)).mp
    (hf.mono (show W ⊆ D from inter_subset_left))
  have hint := contMDiffOn_radialIntegral_joint n k hW hWstar
    (f := fun p v => (e (⟨b p, f p v⟩ : TotalSpace F V)).2) hcoord.2
  have heq : ∀ p ∈ W,
      (e (⟨b p.1, radialIntegral k (f p.1) p.2⟩ : TotalSpace F V)).2 =
        radialIntegral k (fun v => (e (⟨b p.1, f p.1 v⟩ : TotalSpace F V)).2) p.2 := by
    intro p hp
    have hcont : ContinuousOn (fun r : ℝ => f p.1 (r • p.2)) (Icc (0 : ℝ) 1) := by
      have hc : ContinuousOn
          (fun r : ℝ => (⟨b p.1, f p.1 (r • p.2)⟩ : TotalSpace F V))
          (Icc (0 : ℝ) 1) :=
        hf.continuousOn.comp (by fun_prop) (fun r hr => hstar p hp.1 r hr)
      intro r hr
      exact (FiberBundle.totalSpaceMk_isInducing F V (b p.1)).tendsto_nhds_iff.mpr (hc r hr)
    have hi : IntervalIntegrable (fun r : ℝ => r ^ k • f p.1 (r • p.2)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le zero_le_one] using! (continuousOn_id.pow k).smul hcont
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp.2]
    unfold radialIntegral
    rw [← (e.continuousLinearMapAt ℝ (b p.1)).intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [e.continuousLinearMapAt_apply_of_mem ℝ hp.2]
    exact (e.linear ℝ hp.2).map_smul (r ^ k) (f p.1 (r • p.2))
  have hout : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : P × E => (⟨b p.1, radialIntegral k (f p.1) p.2⟩ : TotalSpace F V)) W := by
    apply (e.contMDiffOn_iff (s := W)
      (f := fun p : P × E =>
        (⟨b p.1, radialIntegral k (f p.1) p.2⟩ : TotalSpace F V))
      (fun p hp => e.mem_source.mpr hp.2)).mpr
    exact ⟨hb.mono inter_subset_left, hint.congr heq⟩
  exact (hout.contMDiffAt (hW.mem_nhds hzW)).contMDiffWithinAt

end MeasureTheory
