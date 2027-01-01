/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJointPartials
import Mathlib.Analysis.Calculus.Deriv.Shift
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Conservative reversed testing of the physical density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact physical spacetime test is reflected at the proper anchor.
The reversed scalar equation retains both endpoints in their own measures. -/
def nativeReverseTestingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (a c : ℝ), a < c →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∀ k : ∀ t, Lp ℝ 2 (μ t),
      let ν := fun t => nativeRowMeasure (μ t) (k t)
      (∀ t ∈ Icc a c, ∀ᵐ x ∂μ t, 0 ≤ k t x) →
      (∀ (Y : ℝ → C^∞⟮I, M; ℝ⟯) (K : Set M),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => Y p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
        IsCompact K → (∀ t, tsupport (Y t) ⊆ K) →
        let F := fun t x => deriv (fun r => Y r x) t - ΔG (g t) (Y t) x
        let A := fun t => ∫ x, F t x ∂ν t
        IntegrableOn A (Ioc a c) ∧
          (∫ t in Ioc a c, A t) = (∫ x, Y c x ∂ν c) - ∫ x, Y a x ∂ν a) →
      ∀ φ : ℝ × M → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        let τ := timeMeasure (c - a)
        let R := fun r => ∫ x, k (c - r) x * (deriv (fun s => φ (s, x)) r +
          laplacian (Geometry.Connection.LeviCivita (g (c - r))) (g (c - r))
            (fun y => φ (r, y)) x) ∂μ (c - r)
        Integrable R τ ∧
          (∫ r, R r ∂τ) = (∫ x, φ (c - a, x) ∂ν a) - ∫ x, φ (0, x) ∂ν c

/-- Reflection turns the signed forcing into the negative of the conservative
residual. The row already includes the evolving volume. -/
theorem native_reverse_testing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeReverseTestingContract S := by
  intro a c ha g μ k ν hk hw φ hφ hφc τ R
  let Ψ := fun r : ℝ => fun x : M => φ (r, x)
  have hΨ (r : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (Ψ r) :=
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  let Y : ℝ → C^∞⟮I, M; ℝ⟯ := fun t => ⟨Ψ (c - t), hΨ _⟩
  have hy : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => Y p.1 p.2) :=
    hφ.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  have hs (t : ℝ) : tsupport (Y t) ⊆ Prod.snd '' tsupport φ := by
    intro x hx
    exact ⟨(c - t, x), tsupport_comp_subset_preimage φ
      (continuous_const.prodMk continuous_id) hx, rfl⟩
  let F := fun t x => deriv (fun s => Y s x) t - ΔG (g t) (Y t) x
  let A := fun t => ∫ x, F t x ∂ν t
  obtain ⟨hi, he⟩ := hw Y _ hy.contMDiffOn (hφc.image continuous_snd) hs
  have hd : 0 < c - a := sub_pos.mpr ha
  have hij : IntervalIntegrable A volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hi
  have hr : IntervalIntegrable (fun r => A (c - r)) volume 0 (c - a) := by
    simpa only [sub_self] using (hij.comp_sub_left c).symm
  have ht : Integrable (fun r => A (c - r)) τ := by
    change IntegrableOn (fun r => A (c - r)) (Icc 0 (c - a))
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp hr
  have heq : R =ᵐ[τ] fun r => -A (c - r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r h
    have ht' : c - r ∈ Icc a c := ⟨le_sub_comm.mpr h.2, sub_le_self c h.1⟩
    dsimp only [A, ν]
    rw [nativeRowMeasure, integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hk _ ht'] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    have hdx : deriv (fun s => Y s x) (c - r) = -deriv (fun s => φ (s, x)) r := by
      change deriv (fun s => φ (c - s, x)) (c - r) = _
      simpa only [sub_sub_cancel] using deriv_comp_const_sub (fun s => φ (s, x)) c (c - r)
    have hl : ΔG (g (c - r)) (Y (c - r)) x =
        laplacian (Geometry.Connection.LeviCivita (g (c - r))) (g (c - r)) (Ψ r) x := by
      dsimp only [Y]
      rw [sub_sub_cancel]
      exact (laplacian_levi_eq _ (hΨ r) x).symm
    dsimp only [F]
    rw [hdx, hl]
    dsimp only [Ψ]
    ring
  refine ⟨ht.neg.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_neg]
  change -(∫ r in Icc 0 (c - a), A (c - r)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_comp_sub_left, sub_zero, sub_sub_cancel,
    intervalIntegral.integral_of_le ha.le]
  change (∫ t in Ioc a c, A t) = (∫ x, Y c x ∂ν c) - ∫ x, Y a x ∂ν a at he
  rw [he, neg_sub]
  simp only [Y, Ψ, sub_self]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
