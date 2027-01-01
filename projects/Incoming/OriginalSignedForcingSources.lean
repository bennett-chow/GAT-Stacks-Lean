/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSignedForcing
import OriginalLongitudinalGeometrySources

/-! # Weak conjugate equation on coherent completed rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Test the completed row on every proper interval. Its measure
already includes the moving physical volume. -/
def nativeWeakConjugateContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    ∀ (Y : ℝ → C^∞⟮II, M; ℝ⟯) (K : Set M),
      ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Y p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
      IsCompact K → (∀ t, tsupport (Y t) ⊆ K) →
      let F := fun t x => deriv (fun r => Y r x) t - ΔG (S.family.metric t) (Y t) x
      let A := fun t => ∫ x, F t x ∂ν t
      (∀ s b : ℝ, a ≤ s → s < b → b < T →
        IntegrableOn A (Ioc s b) ∧
        (∫ t in Ioc s b, A t) = (∫ x, Y b x ∂ν b) - ∫ x, Y s x ∂ν s) ∧
      ContinuousOn (fun t => ∫ x, Y t x ∂ν t) (Ico a T)

open DifferentialGeometry.Analysis
open private laplacian_jointContinuousOn from RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
open private compact_trial_bounds from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactTrials
open private laplace_off from RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion

/-- A compact test can cross any proper source time. The integrated
identity pins down its expectation there by continuity. -/
theorem native_weak_conjugate {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeWeakConjugateContract S := by
  intro hS a T ν P hν hslab Y K hy hk hsupp F A
  let Z := fun t => ∫ x, Y t x ∂ν t
  have hf : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
    have hd : ContinuousOn (fun p : ℝ × M => deriv (fun t => Y t p.2) p.1)
        (D.regular ×ˢ (univ : Set M)) := by
      intro p hp
      exact (Pro.MovingMass.contMDiffAt_time_deriv
        ((hy p hp).contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))).continuousAt
          |>.continuousWithinAt
    let : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)
    have hm : CovectorWeakNorm.JointSmoothOn D.regular S.family.metric (fun _ => 0) := by
      refine ⟨fun z i j =>
        hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl z i j, ?_⟩
      exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace II x →L[ℝ] ℝ)).comp
        contMDiff_snd).contMDiffOn
    exact hd.sub (laplacian_jointContinuousOn S.family.metric _ D.regular_isOpen hm Y hy)
  have H (s b : ℝ) (ha : a ≤ s) (hs : s < b) (hb : b < T) :
      IntegrableOn A (Ioc s b) ∧ (∫ t in Ioc s b, A t) = Z b - Z s := by
    obtain ⟨hg, hp⟩ := hslab s ⟨ha, hs.trans hb⟩ b ⟨hs, hb⟩
    have hr : Icc s b ⊆ D.regular := fun _ h => hg.1 ⟨h.1, h.2.trans_lt hb⟩
    have hu := (compact_trial_bounds S hS Y hy K hk hsupp s b T hb hg.1).1
    obtain ⟨C, hc⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
      (hf.mono (prod_mono hr (subset_univ K)))
    refine native_signed_forcing S hS a T s b ν P hν ha hs hb hg hp Y F (max C 0) hu
      (hf.mono (prod_mono_left hr)) ?_ (fun _ _ _ => rfl)
    intro t ht x
    by_cases hx : x ∈ K
    · exact (hc (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
    have hz : (fun r => Y r x) = fun _ => (0 : ℝ) :=
      funext fun r => image_eq_zero_of_notMem_tsupport (mt (@hsupp r x) hx)
    unfold F
    rw [hz, deriv_const, laplace_off _ _ (mt (@hsupp t x) hx), sub_zero, abs_zero]
    exact le_max_right _ _
  refine ⟨H, ?_⟩
  intro t ht
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hi : IntegrableOn A (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (H a b le_rfl (ht.1.trans_lt htb) hb).1
  have hc : ContinuousOn Z (Icc a b) := by
    refine ((intervalIntegral.continuousOn_primitive hi).add
      (continuousOn_const (c := Z a))).congr ?_
    intro r hr
    rcases hr.1.eq_or_lt with e | h
    · simp [← e]
    exact (sub_eq_iff_eq_add.mp (H a r le_rfl h (hr.2.trans_lt hb)).2.symm)
  apply (hc t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htb))
    (fun _ h => ⟨h.1.1, le_of_lt h.2⟩)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_weak_conjugate))

end DifferentialGeometry.PDE.RicciFlow
end
