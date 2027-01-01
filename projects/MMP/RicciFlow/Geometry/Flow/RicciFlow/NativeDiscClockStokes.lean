/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
import RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAdapted

/-! # Compact divergence and an integrable Laplacian on an open manifold -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.ConvexLogCutoff

/-- A smooth function with compact superlevels and a lower
Laplacian bound has an integrable Laplacian of nonpositive integral.
The manifold need not be compact or complete. -/
def nativeDiscClockStokesContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ →
  ∀ (Z : C^∞⟮I, M; ℝ⟯) (K : ℝ), 0 ≤ K →
    (∀ z : ℝ, IsCompact {x | z ≤ Z x}) → (∀ x, -K ≤ ΔG g Z x) →
    Integrable (ΔG g Z) μ ∧ (∫ x, ΔG g Z x ∂μ) ≤ 0

open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
open DifferentialGeometry.Geometry.Riemannian

omit [SigmaCompactSpace M] in
private lemma compact_clock (g : SmoothRiemannianMetric I M)
    (Z : C^∞⟮I, M; ℝ⟯) (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ z : ℝ, IsCompact {x | z ≤ Z x}) (hl : ∀ x, -K ≤ ΔG g Z x) :
    ∃ W : ℕ → C^∞⟮I, M; ℝ⟯, (∀ j, HasCompactSupport (W j)) ∧
      (∀ j x, -K ≤ ΔG g (W j) x) ∧ ∀ x, ∀ᶠ j in atTop, ΔG g (W j) x = ΔG g Z x := by
  obtain ⟨hr, _, hz, _, hp, hpp, c, _, htail⟩ := rho_spec
  let U (j : ℕ) : C^∞⟮I, M; ℝ⟯ := Z + ContMDiffMap.const (j : ℝ)
  let W (j : ℕ) : C^∞⟮I, M; ℝ⟯ := ⟨fun x => rho (U j x), hr.contMDiff.comp (U j).contMDiff⟩
  have hs (j : ℕ) : HasCompactSupport (W j) := by
    refine HasCompactSupport.of_support_subset_isCompact (hk (-(j : ℝ))) ?_
    intro x hx
    change -(j : ℝ) ≤ Z x
    by_contra! h
    exact hx (hz _ (show Z x + j ≤ 0 by linarith))
  have hlow (j : ℕ) (x : M) : -K ≤ ΔG g (W j) x := by
    refine le_trans ?_ (Δ_g_comp_smooth g (U j) rho hr x).symm.le
    apply le_add_of_le_of_nonneg _ (mul_nonneg (hpp _) (metric_inner_self_nonneg _ x _))
    have hU : -K ≤ ΔG g (U j) x := by
      unfold U
      rw [Δ_g_add, Δ_g_const, add_zero]
      exact hl x
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right (hp (U j x)).2 hK])
      (mul_le_mul_of_nonneg_left hU (hp (U j x)).1)
  have ht (x : M) : ∀ᶠ j in atTop, ΔG g (W j) x = ΔG g Z x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 - Z x)
    filter_upwards [eventually_ge_atTop n] with j hj
    have h₁ : 1 < U j x := by
      change 1 < Z x + j
      linarith only [hn, show (n : ℝ) ≤ j by exact_mod_cast hj]
    let V : C^∞⟮I, M; ℝ⟯ := U j + ContMDiffMap.const (-c)
    have he : (W j : M → ℝ) =ᶠ[𝓝 x] (V : M → ℝ) := by
      filter_upwards [(U j).contMDiff.continuous.continuousAt.eventually
        (eventually_gt_nhds h₁)] with y hy
      exact (htail _ hy.le).trans (sub_eq_add_neg _ _)
    have hV : ΔG g V x = ΔG g Z x := by
      unfold V U
      rw [Δ_g_add, Δ_g_const, Δ_g_add, Δ_g_const, add_zero, add_zero]
    exact (Δ_g_congr_of_eventuallyEq g (W j).contMDiff V.contMDiff he).trans hV
  exact ⟨W, hs, hlow, ht⟩

/-- Test only the compact translates of the convex primitive.
After adding the constant lower bound, Fatou gives the sign and
integrability without a boundary integral at infinity. -/
theorem native_disc_clock_stokes (g : SmoothRiemannianMetric I M) :
    nativeDiscClockStokesContract g := by
  unfold nativeDiscClockStokesContract
  intro μ hμ Z K hK hk hl
  obtain ⟨W, hs, hlow, ht⟩ := compact_clock g Z K hK hk hl
  have hi : Integrable (fun _ : M => K) μ := integrable_const K
  let B := μ.real univ * K
  have hb (j : ℕ) : Integrable (fun x => ΔG g (W j) x + K) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ ΔG g (W j) x + K) ∧ (∫ x, ΔG g (W j) x + K ∂μ) ≤ B := by
    have hg := hasCompactSupport_grad_g g (W j) (hs j)
    have h₁ : Integrable (ΔG g (W j)) μ :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        (Δ_g_contMDiff g (W j)).continuous (hasCompactSupport_divergence_g g hg)
    have h₂ : (∫ x, ΔG g (W j) x ∂μ) = 0 :=
      integral_divergence_eq_zero_of_hasCompactSupport g (gradG g (W j)) hg
    refine ⟨h₁.add hi, ae_of_all _ fun x => by linarith only [hlow j x], ?_⟩
    rw [integral_add h₁ hi, h₂, zero_add, integral_const, smul_eq_mul]
  have hB : 0 ≤ B := mul_nonneg measureReal_nonneg hK
  obtain ⟨hint, _, hbound⟩ := mass_limit μ (fun j x => ΔG g (W j) x + K)
    (fun x => ΔG g Z x + K) (fun _ => B) hb
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((ht x).mono fun _ he =>
      congrArg (fun b => b + K) he.symm))
    (by simp)
  have hi' : Integrable (ΔG g Z) μ := by
    simpa only [Pi.sub_def, add_sub_cancel_right] using hint.sub hi
  refine ⟨hi', ?_⟩
  have hh : (∫ x, ΔG g Z x + K ∂μ) ≤ B := by
    simpa [ENNReal.toReal_ofReal hB] using hbound
  rw [integral_add hi' hi, integral_const, smul_eq_mul] at hh
  unfold B at hh
  linarith only [hh]

end DifferentialGeometry.PDE.RicciFlow
end
