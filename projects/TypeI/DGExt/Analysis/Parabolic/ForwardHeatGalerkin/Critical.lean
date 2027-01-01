module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.UniformBound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.FiniteSpan
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Basic

/-!
# Forward Heat Galerkin: Critical Garding Bounds

Port of `ConjugateHeat/Critical/Tame.lean` and `Critical/Span.lean` to the forward heat equation
with zero potential.
-/

@[expose] public section

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Entropy.Forward

open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

set_option autoImplicit false

/-- The critical Garding bound for the forward Laplacian difference, with zero potential. -/
theorem fwd_scalar_crit_tame
    {D : RealTimeInterval} (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (T : D.RegularTime) :
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ∃ Cmid : ℕ → Real, (∀ n, 0 ≤ Cmid n) ∧
        ∀ (n : ℕ) s, s ∈ Set.Icc (0 : Real) tau →
          ∀ (F : Finset
              (Analysis.Parabolic.TensorSpectral.TensorEigenIdx
                (I := I) (M := M)
                (g_fam (T : Real)) 0 0))
            (v : TensorHs (I := I) (M := M)
              (g_fam (T : Real)) 0 0 0)
            (hv : (Function.support v.coeff).Finite),
            hv.toFinset ⊆ F →
              2 * ∑ i ∈ F,
                  tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                    (v.coeff i *
                      tensorL2Coeff (I := I) (M := M)
                        (tensorResolventL2_isCompactOperator
                          (I := I) (M := M)
                          (g_fam (T : Real)) 0 0)
                        (SmoothCcTensor.toL2
                          (scalarLapDiffCc (I := I)
                              (g_fam (T : Real))
                              (g_fam ((T : Real) - s))
                              (tensorHsSmoothRepr (I := I) (M := M) v hv) +
                            DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
                              (I := I) (M := M) (g_fam (T : Real)) 0 0
                              (fwdConjCoeff (I := I) (M := M) ((T : Real) - s))
                              (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) ≤
                ((23 : Real) / 12) *
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i
                          ((n + 1 : ℕ) : Real) * (v.coeff i) ^ 2) +
                  Cmid n *
                    (∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                        (v.coeff i) ^ 2) := by
  classical
  obtain ⟨tau, htau, htau_one, hreg, hA2⟩ :=
    cc_a2_uniform (I := I) (M := M) g_fam hG T
  choose C2 hC2_nn hC2 using hA2
  refine ⟨tau, htau, htau_one, C2, hC2_nn, ?_⟩
  intro n s hs F v hv hsub
  let U : SmoothCcTensor (g_fam (T : Real)) 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let A2 : SmoothCcTensor (g_fam (T : Real)) 0 0 :=
    scalarLapDiffCc (I := I) (g_fam (T : Real))
      (g_fam ((T : Real) - s)) U
  let L2 : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i * tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          (g_fam (T : Real)) 0 0)
        (SmoothCcTensor.toL2 A2) i)
  let Ehi : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i
      ((n + 1 : ℕ) : Real) * (v.coeff i) ^ 2
  let Elo : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i) ^ 2
  have h2 : 2 * L2 ≤ ((5 : Real) / 3) * Ehi + C2 n * Elo := by
    simpa only [L2, Ehi, Elo, A2, U] using hC2 n s hs F v hv hsub
  have hcoef : (5 : Real) / 3 ≤ (23 : Real) / 12 := by norm_num
  have hEhi_nonneg : 0 ≤ Ehi := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i _) (sq_nonneg _)
  have hmono : ((5 : Real) / 3) * Ehi ≤ ((23 : Real) / 12) * Ehi :=
    mul_le_mul_of_nonneg_right hcoef hEhi_nonneg
  have hfinal : 2 * L2 ≤ ((23 : Real) / 12) * Ehi + C2 n * Elo := by
    linarith
  have hzero :
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
        (I := I) (M := M) (g_fam (T : Real)) 0 0
        (fwdConjCoeff (I := I) (M := M) ((T : Real) - s)) U = 0 := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change (fwdConjCoeff (I := I) (M := M) ((T : Real) - s) : M → Real) x •
      U.toSection x = 0
    rw [fwdConjCoeff_apply, zero_smul]
  rw [hzero, add_zero]
  simpa only [L2, Ehi, Elo, A2, U] using hfinal

end DifferentialGeometry.RicciFlow.Entropy.Forward

end
