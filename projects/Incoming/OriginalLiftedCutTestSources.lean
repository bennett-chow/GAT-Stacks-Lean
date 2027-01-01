/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLiftedCutTest
import OriginalOpenCutSequenceSources

/-! # Capture reverse mass on the open union -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- A single compact set inside the complement of the divisor suffices
for every domain containing it and every capped reverse evolution. -/
def nativeOpenReverseCaptureContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure II M q
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure II M (g t)
    let pt := projIcc 0 T hT.le
    ∀ (U : TopologicalSpace.Opens M) (k : Lp ℝ 2 μ) (B : ℝ),
      nativeOpenLogSlab S U c T → (∀ᵐ x ∂μ, x ∈ (U : Set M)) →
      Integrable (k : M → ℝ) μ → (∫ x, k x ∂μ) = 1 → 0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ∃ C : Set M, IsCompact C ∧ C ⊆ (U : Set M) ∧
        ∀ W : TopologicalSpace.Opens M, C ⊆ (W : Set M) →
          let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
          let SW := solutionOnRestrictOpen S W
          let R := (exists_unique_scalar_open_L2_restriction q W).choose
          ∀ F : NativeSlabEvolution (c := c) SW hT,
            let Z := fun t => nativeSublevelLift W (F.scalarL2 (R k) (pt (T - t)))
            (∀ t ∈ Ico 0 T, Integrable (Z t) (m t) ∧
              (∀ᵐ x ∂m t, 0 ≤ Z t x ∧ Z t x ≤ B)) →
            ∀ s ∈ Ico 0 T, 1 - ε < ∫ x, Z s x ∂m s

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma weighted_cut_integrable {μ : Measure M} {f : M → ℝ}
    (hf : Integrable f μ) (χ : C^∞⟮II, M; ℝ⟯) (hb : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => f x * χ x) μ := by
  refine hf.abs.mono' (hf.1.mul χ.contMDiff.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2

/-- Fix the terminal test before choosing the supporting domain. The
error tends to zero independently of the starting clock on this slab. -/
theorem native_open_reverse_capture {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeOpenReverseCaptureContract S := by
  intro hS c T hT hr q μ g m pt U k B hlog hfull hi hm hB ε hε
  obtain ⟨χ, A, ha, hA, ht, hχ⟩ := native_open_cut_sequence S U c T hlog
  have hlim : Tendsto (fun n => ∫ x, k x * χ n x ∂μ) atTop (𝓝 1) := by
    rw [← hm]
    apply tendsto_integral_of_dominated_convergence (fun x => |k x|)
      (fun n => (weighted_cut_integrable hi (χ n) (hχ n).2.2.1).1) hi.abs
    · intro n
      refine ae_of_all _ fun x => ?_
      have hb := (hχ n).2.2.1 x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hb.2
    filter_upwards [hfull] with x hx
    simpa only [mul_one] using (ht x hx).const_mul (k x)
  have he := hlim.sub ((hA.const_mul B).mul_const T)
  rw [mul_zero, zero_mul, sub_zero] at he
  obtain ⟨n, hn⟩ := (he.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) hε))).exists
  change 1 - ε < (∫ x, k x * χ n x ∂μ) - B * A n * T at hn
  obtain ⟨hc, hu, hb, hd⟩ := hχ n
  refine ⟨tsupport (χ n : M → ℝ), hc, hu, ?_⟩
  intro W hw _σ SW R F Z hZ s hs
  let η : C^∞⟮II, W; ℝ⟯ := ⟨fun x => χ n x, (χ n).contMDiff.comp contMDiff_subtype_val⟩
  let V := fun t => F.scalarL2 (R k) (pt (T - t))
  have hη := (native_lifted_cut_test q W).2.2 (χ n) hc hw
  have hv := native_reverse_cut_transport SW (isSolutionOn_restrictOpen S hS W)
    c T hT hr F (R k) B (A n) η hB (ha n) hη.1
  have hν (t) (ht' : t ∈ Ioo 0 T) :
      ∀ᵐ x ∂riemannianVolumeMeasure II W ((g t).restrictOpen W), |V t x| ≤ B := by
    apply (native_lifted_cut_test (g t) W).2.1
    filter_upwards [(hZ t (Ioo_subset_Ico_self ht')).2] with x hx
    change |Z t x| ≤ B
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hD (t) (ht' : t ∈ Ioo 0 T) :
      (∫ x, |ΔG ((g t).restrictOpen W) η x|
        ∂riemannianVolumeMeasure II W ((g t).restrictOpen W)) ≤ A n :=
    ((native_lifted_cut_test (g t) W).2.2 (χ n) hc hw).2.1.symm.trans_le
      (hd t (Ioo_subset_Icc_self ht')).2.1
  have hh := hv hν hD s (Ico_subset_Icc_self hs)
  have hi' : |(∫ x, Z s x * χ n x ∂m s) - ∫ x, k x * χ n x ∂μ| ≤ B * A n * T := by
    rw [hη.2.2 k (R k) ((exists_unique_scalar_open_L2_restriction q W).choose_spec.1.1 k),
      ((native_lifted_cut_test (g s) W).2.2 (χ n) hc hw).2.2 (Z s) (V s)
        (ae_of_all _ fun x => (show Z s x = V s x from dite_eq_left x.property).symm)]
    exact hh
  apply hn.trans_le
  apply le_trans (b := ∫ x, Z s x * χ n x ∂m s)
  · linarith only [(abs_le.mp hi').1]
  refine integral_mono_ae (weighted_cut_integrable (hZ s hs).1 (χ n) hb) (hZ s hs).1 ?_
  filter_upwards [(hZ s hs).2] with x hx
  exact mul_le_of_le_one_right hx.1 (hb x).2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_open_reverse_capture))

end DifferentialGeometry.PDE.RicciFlow
end
