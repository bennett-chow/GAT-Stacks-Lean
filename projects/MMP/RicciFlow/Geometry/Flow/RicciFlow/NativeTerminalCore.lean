/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoreSobolev
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerBumps
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelJets
import RicciFlow.Geometry.Measure.TerminalCoreSobolev
import RicciFlow.Geometry.Measure.OpenCutoffEnergyLimit
import RicciFlow.Geometry.Measure.IntrinsicCompletionAE

/-! # Terminal transfer of the uniform core inequality -/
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

private local instance (W : TopologicalSpace.Opens M) : MeasurableSpace W := borel W
private local instance (W : TopologicalSpace.Opens M) : BorelSpace W := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- No convergence of derivatives of the metrics is assumed. The terminal
test is compact on W and the proper estimates are on M. -/
def nativeTerminalCoreContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T A q : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    1 < q → nativeTerminalMetricLimit S T W h →
    (∀ᶠ t in 𝓝[<] T, let g := S.family.metric t
      let ν := riemannianVolumeMeasure II M g
      ∀ f : M → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        (∫ x, |f x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
          A * ((∫ x, normGradSqFun g f x ∂ν) + ∫ x, f x ^ 2 ∂ν)) →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let ν := riemannianVolumeMeasure II W h
    ∀ f : W → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
        A * ((∫ x, normGradSqFun h f x ∂ν) + ∫ x, f x ^ 2 ∂ν)

open DifferentialGeometry.Geometry.Measure

omit [SigmaCompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma extend_core (W : TopologicalSpace.Opens M) {f : W → ℝ}
    (hf : ContMDiff II 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ u : M → ℝ, ContMDiff II 𝓘(ℝ) ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ (W : Set M) ∧ ∀ x : W, u x = f x := by
  let u := nativeSublevelLift W f
  have he (x : W) : u x = f x := by
    simp only [u, nativeSublevelLift, dite_eq_left x.property]
  have hz (x : M) (hx : x ∉ (W : Set M)) : u x = 0 := dite_eq_right hx
  have hk := hc.image (show Continuous (Subtype.val : W → M) from continuous_subtype_val)
  have hi : tsupport u ⊆ (Subtype.val : W → M) '' tsupport f := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    have hx' : x ∈ (W : Set M) := Classical.byContradiction fun h => hx (hz x h)
    refine ⟨⟨x, hx'⟩, subset_tsupport _ ?_, rfl⟩
    exact fun h => hx ((he ⟨x, hx'⟩).trans h)
  have ht : tsupport u ⊆ (W : Set M) :=
    hi.trans (image_subset_iff.mpr fun x _ => x.property)
  refine ⟨u, ?_, hk.of_isClosed_subset (isClosed_tsupport _) hi, ht, he⟩
  intro x
  by_cases hx : x ∈ (W : Set M)
  · apply (contMDiffAt_subtype_iff (U := W) (x := ⟨x, hx⟩)).mp
    rw [funext he]
    exact hf _
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx))

private lemma restrict_core (W : TopologicalSpace.Opens M) (g : SmoothRiemannianMetric II M)
    {A q : ℝ} (hq : 1 < q)
    (h : ∀ f : M → ℝ, ContMDiff II 𝓘(ℝ) ∞ f → HasCompactSupport f →
      let ν := riemannianVolumeMeasure II M g
      (∫ x, |f x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
        A * ((∫ x, normGradSqFun g f x ∂ν) + ∫ x, f x ^ 2 ∂ν)) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let ν := riemannianVolumeMeasure II W (g.restrictOpen W)
    ∀ f : W → ℝ, ContMDiff II 𝓘(ℝ) ∞ f → HasCompactSupport f →
      (∫ x, |f x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
        A * ((∫ x, normGradSqFun (g.restrictOpen W) f x ∂ν) + ∫ x, f x ^ 2 ∂ν) := by
  intro σ ν f hf hc
  obtain ⟨u, hu, huc, ht, he⟩ := extend_core W hf hc
  have hv : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have hr (p : M → ℝ) (hz : ∀ x ∉ (W : Set M), p x = 0) :
      (∫ x : W, p x ∂ν) = ∫ x, p x ∂riemannianVolumeMeasure II M g := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← map_riemannianVolumeMeasure_restrictOpen g W, hv.integral_map]
  have hz (x : M) (hx : x ∉ (W : Set M)) : u x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx)).eq_of_nhds
  have hd (x : W) : normGradSqFun (g.restrictOpen W) (fun y : W => u y) x =
      normGradSqFun g u x := by
    have hdu := gradFun_restrictOpen g W u x
      (hu.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hdu
    rw [normGradSqFun_def, normGradSqFun_def]
    change g.inner (x : M) _ _ = _
    rw [hdu]
  have hd0 (x : M) (hx : x ∉ (W : Set M)) : normGradSqFun g u x = 0 := by
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx))]
    simp
  rw [← funext he]
  simp_rw [hd]
  rw [hr (fun x => |u x| ^ (2 * q)) (fun x hx => by
        rw [hz x hx, abs_zero, Real.zero_rpow (by linarith : 2 * q ≠ 0)]),
      hr (normGradSqFun g u) hd0, hr (fun x => u x ^ 2) (fun x hx => by simp [hz x hx])]
  exact h u hu huc

/-- Restrict the proper estimates to W and use one common sequence of proper
times. The intrinsic measure and gradient both come from the limiting metric. -/
theorem native_terminal_core {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) :
    nativeTerminalCoreContract S := by
  intro T A q W h hq hlim hproper σ
  obtain ⟨t, ht⟩ := Filter.exists_seq_tendsto (𝓝[<] T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hproper)
  let u (i : ℕ) := t (i + N)
  have hu : Tendsto u atTop (𝓝[<] T) := ht.comp (tendsto_add_atTop_nat N)
  let g (i : ℕ) := (S.family.metric (u i)).restrictOpen W
  have hconv (K : Set W) (hK : IsCompact K) : MetricCPConvergenceOn K 0 g h h := by
    intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hu.eventually (hlim K hK (ε / 2) (half_pos hε)))
    refine ⟨k, fun i hi => lt_of_le_of_lt
      (metricDerivNormSupOn_le_of_forall K 0 (g i) h h (ε / 2) (half_pos hε).le ?_)
      (half_lt_self hε)⟩
    intro a ha x hx
    obtain rfl := Nat.eq_zero_of_le_zero ha
    exact hk i hi x hx
  exact core_sobolev_of_compact_c0_limit g h h hconv (S := A) hq fun i =>
    restrict_core W (S.family.metric (u i)) hq (hN (i + N) (Nat.le_add_left _ _))

end DifferentialGeometry.PDE.RicciFlow
end
