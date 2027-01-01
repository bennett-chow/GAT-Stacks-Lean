/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJetPair

/-! # The nonlinear metric source on the open set of invertible forms -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

local notation "MetricB" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "FrameB" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- Raise a fixed dual coordinate with the changing metric. -/
def nativeDiscDual (b : FrameB) (i : Fin (Module.finrank ℝ E)) (g : MetricB) : E :=
  g.inverse (b.coord i).toContinuousLinearMap

/-- Quadratic forcing in the actual first derivative. Use
symmetry of the connection to fix the two contracted slots. -/
def nativeDiscMetricSource (b : FrameB) (p : MetricB × (E →L[ℝ] MetricB)) : MetricB :=
  let J := (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E)
  let Γ := fun a => p.1.inverse.comp ((2 : ℝ)⁻¹ •
    (p.2 a - (p.2 (Complex.I • a)).comp J))
  (-2 : ℝ) • ∑ i, ((p.1.comp (Γ (b i))).flip.comp (Γ (nativeDiscDual b i p.1))).flip

/-- Only the state needs to be invertible. The first derivative
is unconstrained on the smooth coefficient domain. -/
def nativeDiscMetricSourceContract (b : FrameB) : Prop :=
  let U := {g : MetricB | g.IsInvertible}
  IsOpen U ∧ (∀ i, ContDiffOn ℝ ∞ (nativeDiscDual b i) U) ∧
  ContDiffOn ℝ ∞ (nativeDiscMetricSource b) (U ×ˢ univ) ∧
  ∀ (V : Set E) (G : E → MetricB), nativePositiveChart V G → ∀ z ∈ V,
    G z ∈ U ∧ (∀ i v, G z v (nativeDiscDual b i (G z)) = b.repr v i) ∧
    ∀ e : FrameB, Matrix.of (fun i j => G z (e i) (e j)) = 1 →
      let Γ := nativeKahlerGamma G z
      ∀ v w : E, nativeDiscMetricSource b (G z, fderiv ℝ G z) v w =
        -2 * ∑ i, G z (Γ v (e i)) (Γ w (e i))

private theorem metric_source_regular (b : FrameB)
    (p : MetricB × (E →L[ℝ] MetricB)) (hi : p.1.IsInvertible) :
    ContDiffAt ℝ ∞ (nativeDiscMetricSource b) p := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let J := (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E)
  let W := MetricB × (E →L[ℝ] MetricB)
  let Γ := fun (q : W) (a : E) => q.1.inverse.comp ((2 : ℝ)⁻¹ •
    (q.2 a - (q.2 (Complex.I • a)).comp J))
  have hinv : ContDiffAt ℝ ∞ (fun q : W => q.1.inverse) p :=
    hi.contDiffAt_map_inverse.comp p contDiffAt_fst
  have hd (a : W → E) (ha : ContDiffAt ℝ ∞ a p) :
      ContDiffAt ℝ ∞ (fun q => Γ q (a q)) p := by
    have hj : ContDiffAt ℝ ∞ (fun q => Complex.I • a q) p :=
      J.contDiff.contDiffAt.comp p ha
    exact hinv.clm_comp (ContDiffAt.const_smul (2 : ℝ)⁻¹
      ((contDiffAt_snd.clm_apply ha).sub
        ((contDiffAt_snd.clm_apply hj).clm_comp (contDiffAt_const (c := J)))))
  rw [← contDiffWithinAt_univ]
  apply contDiffWithinAt_clm_apply.mpr
  intro v
  apply contDiffWithinAt_clm_apply.mpr
  intro w
  apply ContDiffAt.contDiffWithinAt
  simp only [nativeDiscMetricSource, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  refine ContDiffAt.const_smul _ (ContDiffAt.sum fun i _ => ?_)
  have h₁ := hd (fun _ => b i) contDiffAt_const
  have h₂ := hd (fun q => nativeDiscDual b i q.1)
    (hinv.clm_apply (contDiffAt_const (c := (b.coord i).toContinuousLinearMap)))
  exact (contDiffAt_fst.clm_apply (h₁.clm_apply (contDiffAt_const (c := v)))).clm_apply
    (h₂.clm_apply (contDiffAt_const (c := w)))

/-- Move each contracted argument of the connection to its
first slot by symmetry, then use the physical trace identity. -/
theorem native_disc_metric_source (b : FrameB) : nativeDiscMetricSourceContract b := by
  unfold nativeDiscMetricSourceContract
  intro U
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  refine ⟨ContinuousLinearMap.isOpen_setOfPred_isInvertible, ?_, ?_, ?_⟩
  · intro i g hg
    have hi : g.IsInvertible := hg
    exact (hi.contDiffAt_map_inverse.clm_apply
      (contDiffAt_const (c := (b.coord i).toContinuousLinearMap))).contDiffWithinAt
  · exact fun p hp => (metric_source_regular b p hp.1).contDiffWithinAt
  intro V G h z hz
  have hc := native_kahler_connection E V G h z hz
  have hdual (i v) : G z v (nativeDiscDual b i (G z)) = b.repr v i := by
    unfold nativeDiscDual
    have hs : ∀ a d, G z a d = G z d a := h.1.2.2.1 z hz
    rw [hs v, hc.1.self_apply_inverse]
    rfl
  refine ⟨hc.1, hdual, ?_⟩
  intro e he Γ v w
  let Q : MetricB := (((G z).comp (Γ v)).flip.comp (Γ w)).flip
  have ht := native_disc_principal_trace b e (G z) _ he hdual Q
  simp only [nativeDiscMetricSource, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change -2 * (∑ i, G z (Γ (b i) v) (Γ (nativeDiscDual b i (G z)) w)) = _
  apply congrArg (fun a : ℝ => -2 * a)
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro i _
  have hsym : ∀ a d, Γ a d = Γ d a := hc.2.2.1
  rw [hsym (b i) v, hsym _ w]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
