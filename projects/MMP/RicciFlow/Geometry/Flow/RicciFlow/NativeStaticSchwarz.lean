/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionalMaximum
import RicciFlow.Analysis.Complex.SchwarzPotentialRealization
import DifferentialGeometry.Analysis.Heat.MaximumPrinciple

/-! # Static trace comparison for the identity map -/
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

open CurvedMapEnergy
variable [T2Space M]

/-- A one-sided product estimate in the fixed background metric.
No control relative to the unknown current metric is assumed. -/
def nativeRicciPair (g q : SmoothRiemannianMetric II M) (K : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace II x),
    -(K * q.inner x v v * q.inner x w w) ≤ ricciTensorBilin g x v w * q.inner x v w

/-- Static Schwarz comparison. The Laplacian uses the current
metric and energy is half the real trace of the background. -/
def nativeStaticSchwarzContract : Prop :=
  ∀ (q : SmoothRiemannianMetric II M) (K : ℝ),
    SchwarzPotential.IsKahler q → 0 ≤ K →
    ∃ P A : ℝ, 0 < P ∧ 1 ≤ A ∧
    ∀ (g : SmoothRiemannianMetric II M) (u : C^∞⟮II, M; ℝ⟯) (m : ℝ),
      SchwarzPotential.IsKahler g → nativeRicciPair g q K →
      (∀ y, m ≤ u y) →
      (∀ y, ΔG g u y ≤ 2 * (Module.finrank ℂ E : ℝ) - 2 * energy g q id y) →
      ∀ y v, q.inner y v v ≤ A * Real.exp (P * (u y - m)) * g.inner y v v

private theorem static_log_lower {S J R T d K κ : ℝ}
    (hs : 0 ≤ S) (hj : 0 ≤ J) (hk : 0 ≤ K) (hκ : 0 ≤ κ)
    (hr : -(4 * K * S ^ 2) ≤ R) (ht : T ≤ 4 * κ * S ^ 2) (hd : d ≤ S * J) :
    -(4 * (K + κ) * S) ≤ (J + R - T) / (1 + S) - d / (1 + S) ^ 2 := by
  have hp : 0 < 1 + S := by positivity
  field_simp
  linarith only [hd, hj, mul_le_mul_of_nonneg_right hr hp.le,
    mul_le_mul_of_nonneg_right ht hp.le, mul_nonneg (mul_nonneg (add_nonneg hk hκ) hs) hp.le]

private theorem static_source_lower (g q : SmoothRiemannianMetric II M) (K : ℝ)
    (h : nativeRicciPair g q K) (x : M) :
    -(4 * K * energy g q id x ^ 2) ≤ sourceRicci g q id x := by
  let a := fun i => q.inner x (frame g x i) (frame g x i)
  have he : energy g q id x = 1 / 2 * ∑ i, a i := by
    simp [energy, a, mfderiv_id]
  rw [he]
  calc
    _ = -(K * (∑ i, a i) ^ 2) := by ring
    _ = ∑ i, ∑ j, -(K * a i * a j) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_assoc, Finset.sum_neg_distrib]
    _ ≤ _ := by
      unfold sourceRicci
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, a] using
        h x (frame g x i) (frame g x j)

private theorem static_log_trace (g q : SmoothRiemannianMetric II M) (K κ : ℝ)
    (hg : SchwarzPotential.IsKahler g) (hq : SchwarzPotential.IsKahler q)
    (hk : 0 ≤ K) (hκ : TargetCurvatureBound q κ) (h : nativeRicciPair g q K) (x : M) :
    -(4 * (K + κ) * energy g q id x) ≤
      laplacian (LeviCivita g) g (fun y => Real.log (1 + energy g q id y)) x := by
  have hf := SchwarzPotential.isHolomorphicFor_canonical g q hg hq id contMDiff_id
  rw [laplacian_log_energy g q id hf.1, laplacian_energy_holomorphic g q _ _ id hf]
  exact static_log_lower (CurvedMapEnergy.energy_nonneg g q id x)
    (jetEnergy_nonneg g q id x) hk hκ.1
    (static_source_lower g q K h x) (targetCurvature_le g q id κ hκ x)
    (differentialNormSq_energy_le g q _ _ id hf x)

private theorem static_transfer {s t a b m P n : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 0 < P) (hm : m ≤ b) (hb : t ≤ P * n)
    (h : Real.log (1 + s) - P * a ≤ Real.log (1 + t) - P * b) :
    2 * s ≤ 2 * (1 + P * n) * Real.exp (P * (a - m)) := by
  have hl : Real.log (1 + s) ≤ Real.log (1 + t) + P * (a - m) := by
    linarith only [h, mul_le_mul_of_nonneg_left hm hp.le]
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)] at he
  linarith only [he, mul_le_mul_of_nonneg_right (add_le_add_right hb 1) (Real.exp_pos
    (P * (a - m))).le]

variable [CompactSpace M] [Nonempty M]

private theorem static_peak (g q : SmoothRiemannianMetric II M) (P : ℝ)
    (u : C^∞⟮II, M; ℝ⟯) :
    ∃ x : M, (∀ y, Real.log (1 + energy g q id y) - P * u y ≤
        Real.log (1 + energy g q id x) - P * u x) ∧
      laplacian (LeviCivita g) g (fun y => Real.log (1 + energy g q id y)) x ≤
        P * ΔG g u x := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hl := log_energy_contMDiff g q id contMDiff_id
  have hm : ContMDiff II 𝓘(ℝ, ℝ) ∞ (fun y => P * u y) :=
    contMDiff_const.mul u.contMDiff
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hl.sub hm).continuous.continuousOn
  have hz := Analysis.HeatEquation.laplacian_nonpos_at_max g (hl.sub hm)
    (x_max := x) (fun y => hx (mem_univ y))
  rw [← laplacian_levi_eq g (hl.sub hm),
    laplacian_sub_at_of_contMDiffAt (LeviCivita g) g (hl x) (hm x)] at hz
  have hscale := laplacian_smul_at (LeviCivita g) g P
    (Filter.Eventually.of_forall (u.contMDiff.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g (u.contMDiff x)).mdifferentiableAt (by simp))
  change laplacian (LeviCivita g) g (fun y => P * u y) x = _ at hscale
  rw [hscale, laplacian_levi_eq g u.contMDiff] at hz
  exact ⟨x, fun y => hx (mem_univ y), sub_nonpos.mp hz⟩

/-- A fixed target supplies its own curvature bound. The source
contraction is retained throughout the elliptic computation. -/
theorem native_static_schwarz : nativeStaticSchwarzContract (E := E) (M := M) := by
  intro q K hq hk
  obtain ⟨κ, hκ⟩ := exists_targetCurvatureBound q
  let P := 2 * (K + κ) + 1
  let n := (Module.finrank ℂ E : ℝ)
  have hκ0 := hκ.1
  have hp : 0 < P := by unfold P; positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨P, 2 * (1 + P * n), hp, by linarith [mul_nonneg hp.le hn], ?_⟩
  intro g u m hg hr hm hΔ
  obtain ⟨x, hx, hmax⟩ := static_peak g q P u
  have hl := (static_log_trace g q K κ hg hq hk hκ hr x).trans
    (hmax.trans (mul_le_mul_of_nonneg_left (hΔ x) hp.le))
  have hb : energy g q id x ≤ P * n := by
    unfold P n at *
    linarith only [hl]
  intro y v
  have hw := static_transfer (CurvedMapEnergy.energy_nonneg g q id y)
    (CurvedMapEnergy.energy_nonneg g q id x) hp (hm x) hb (hx y)
  have he := SchwarzPotential.pullbackValue_le_energy g q id y v
  simp only [SchwarzPotential.pullbackValue, id_eq, mfderiv_id,
    ContinuousLinearMap.id_apply] at he
  exact he.trans (mul_le_mul_of_nonneg_right hw (metric_inner_self_nonneg g y v))

end DifferentialGeometry.PDE.RicciFlow
end
