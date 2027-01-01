/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation
import RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Hessian action on moving probability rows -/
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

/-- Both gradient endpoints and the actual squared Hessian on the proper slab. -/
def nativeRowBochnerContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  IsSolutionOn S →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
  (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
  (∀ t ∈ D.regular, ∀ x,
    HasDerivAt (fun s => k s x)
      (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t) →
  ∀ c T K B : ℝ, 0 < T → (∀ r ∈ Icc 0 T, c - r ∈ D.regular) →
    rowSlabBounds S k c T K B →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯) (C : ℝ), 0 ≤ C →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) →
    let Q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
      ⟨_, normGradSqFun_contMDiff (S.family.metric t) (u t).contMDiff⟩
    let W := fun t x => frobeniusSqGradVector (S.family.metric t)
      (fun y => gradFun (S.family.metric t) (u t) y) x
    (∀ r ∈ Icc 0 T, ∀ x, Q (c - r) x ≤ C) →
    rowDissipationIdentity S k Q W c T

open DifferentialGeometry.Analysis
open private laplacian_jointContinuousOn from RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution

private def rowQ (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨_, normGradSqFun_contMDiff g u.contMDiff⟩

private def rowH (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  frobeniusSqGradVector g (fun y => gradFun g u y) x

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma rowH_nn (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    0 ≤ rowH g u x := by
  unfold rowH frobeniusSqGradVector
  exact Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg g x _

omit [SigmaCompactSpace M] in
private lemma rowQ_bound [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    normGradSqFun g (rowQ g u) x ≤ 4 * rowQ g u x * rowH g u x := by
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have hn : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) :=
    Fintype.card_fin _
  have hv := gradFun_contMDiff_total g u.contMDiff
  rw [normGradSqFun_def, Geometry.Riemannian.inner_self_eq_sum_sq g x hc e hn,
    rowH, frobeniusSqGradVector, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let V := fun y => gradFun g u y
  let A := (LeviCivita g).toFun V x (e i)
  have hd : g.inner x (e i) (gradFun g (rowQ g u) x) = 2 * g.inner x (V x) A := by
    rw [inner_gradFun_right]
    change mfderiv I 𝓘(ℝ) (fun y => g.inner y (V y) (V y)) x (e i) = _
    rw [leibniz_inner g (V := V) (W := V) hv hv, two_mul]
    exact congrArg (fun z => z + g.inner x (V x) A) (g.symm x A (V x))
  rw [hd]
  change _ ≤ 4 * g.inner x (V x) (V x) * g.inner x A A
  linarith only [g.metric_inner_cauchy_schwarz_sq x (V x) A]

omit [SigmaCompactSpace M] in
private lemma rowQ_time [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) (t : ℝ) (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => rowQ (S.family.metric s) (u s) x)
      (ΔG (S.family.metric t) (rowQ (S.family.metric t) (u t)) x -
        2 * rowH (S.family.metric t) (u t) x) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let F := fun s y => u s y
  let U := fun s => ΔG (S.family.metric s) (u s)
  have hswap := fixedBaseOnRegularity_of_timeDerivWithin (I := I)
    (timeSet := D.regular) (regularSet := D.regular) (u := (univ : Set M))
    (F := F) (Ft := U) Subset.rfl (fun h => D.regular_isOpen.mem_nhds h)
    (fun _ h y _ => (hu.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨h, mem_univ y⟩)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s _ y _ => (u s).contMDiff.mdifferentiable (by simp) y)
    (fun s _ y _ => (Δ_g_contMDiff (S.family.metric s) (u s)).mdifferentiable (by simp) y)
    (fun s h y => (hd s h y).hasDerivWithinAt)
  have h := normGradSq_time S.family.metric F (U t) (S.ricciAt t x)
    (metricDerivAt S hS ⟨t, ht⟩ x)
    (fun v => (hswap t ht x (mem_univ x) v).hasDerivAt (D.regular_isOpen.mem_nhds ht))
  let g := S.family.metric t
  let V := gradFun g (u t) x
  let Y := gradFun g (U t) x
  change HasDerivAt _ (2 * metricRicciAt g x (vec2 V V) +
    2 * g.inner x Y V) t at h
  rw [metricRicciAt_apply_eq_ricciTensor, g.symm x Y V] at h
  have he : ΔG g (rowQ g (u t)) x = 2 * rowH g (u t) x + 2 * ricciTensor g x V V +
      2 * g.inner x V Y := bochner_pointwise_grad_normSq_of_boundaryless g (u t).contMDiff x
  rw [he, show 2 * rowH g (u t) x + 2 * ricciTensor g x V V +
    2 * g.inner x V Y - 2 * rowH g (u t) x =
      2 * ricciTensor g x V V + 2 * g.inner x V Y by ring]
  exact h

omit [SigmaCompactSpace M] in
private lemma rowW_cont {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ)
    (hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => Q s x)
      (ΔG (S.family.metric t) (Q t) x - 2 * W t x) t) :
    ContinuousOn (fun p : ℝ × M => W p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => Q s p.2) p.1)
        (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact (timeDeriv_smoothAt
      ((hq p hp).contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))
      (by simp)).contMDiffWithinAt
  have hz : CovectorWeakNorm.JointSmoothOn D.regular S.family.metric (fun _ => 0) := by
    refine ⟨fun z i j =>
      hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl z i j, ?_⟩
    exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  have hl := laplacian_jointContinuousOn S.family.metric _ D.regular_isOpen hz Q hq
  refine ((hl.sub hθ.continuousOn).div_const 2).congr ?_
  intro p hp
  simp only [Pi.sub_apply]
  rw [(hd p.1 hp.1 p.2).deriv]
  ring

/-- The positive-lag gain of gradient energy is twice the Hessian action. -/
theorem native_row_bochner {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : nativeRowBochnerContract S k := by
  unfold nativeRowBochnerContract
  intro hS hk hp hh c T K B hT hreg hs u C hC hu hd Q W hb
  by_cases he : Module.finrank ℝ E = 0
  · have hq : ∀ t x, Q t x = 0 := by
      intro t x
      have : Subsingleton (TangentSpace I x) :=
        show Subsingleton E from Module.finrank_zero_iff.mp he
      change (S.family.metric t).inner x (gradFun (S.family.metric t) (u t) x)
        (gradFun (S.family.metric t) (u t) x) = 0
      rw [Subsingleton.elim (gradFun (S.family.metric t) (u t) x) 0]
      simp
    have hw : ∀ t x, W t x = 0 := by
      intro t x
      have : IsEmpty (Fin (Module.finrank ℝ E)) := he.symm ▸ Fin.isEmpty'
      exact Finset.sum_of_isEmpty _
    simp [rowDissipationIdentity, hq, hw]
  have : NeZero (Module.finrank ℝ E) := ⟨he⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) :=
    gradSq_joint S.family.metric D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) Subset.rfl α i j) (fun t x => u t x) hu
  have ht := rowQ_time S hS u hu hd
  refine native_row_dissipation S k hS hk hp hh c T K B hT hreg hs Q W
    (4 * C) (by positivity) hq (rowW_cont S hS Q W hq ht) ht ?_
  intro r hr x
  have hz : 0 ≤ W (c - r) x := rowH_nn (S.family.metric (c - r)) (u (c - r)) x
  have h0 : 0 ≤ Q (c - r) x := metric_inner_self_nonneg (S.family.metric (c - r)) x _
  refine ⟨hz, ?_, ?_⟩
  · rw [abs_of_nonneg h0]
    linarith only [hb r hr x, hC]
  apply (rowQ_bound (S.family.metric (c - r)) (u (c - r)) x).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb r hr x) (by norm_num)) hz

end DifferentialGeometry.PDE.RicciFlow
end
