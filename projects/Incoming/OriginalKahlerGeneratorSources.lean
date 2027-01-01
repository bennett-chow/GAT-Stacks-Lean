/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerGenerator
import OriginalGeneratorVariationSources

/-! # The Laplacian pairing from the projected Hessian action -/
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

/-- The good clocks include the compact source and precede every choice
of reverse datum. The integrated action uses only the Hermitian projection. -/
def nativeKahlerDomainPairingContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u w),
    nativeForwardHeatPath S hT F V u → nativeForwardRepresentative S hT (c := c) u w →
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let ν := volume.restrict (Ioo 0 T)
    let L := fun r => laplacian (LeviCivita (g r)) (g r)
    let pt := projIcc 0 T hT.le
    (∀ t ∈ Icc 0 T, IsKahler (g t)) →
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => w r x) (L t (w t) x) t) →
    (∀ᵐ t ∂ν, Integrable (fun x => L t (w t) x ^ 2) (m t)) →
    Integrable (fun t => ∫ x, L t (w t) x ^ 2 ∂m t) ν →
    ∀ B : ℝ, nativeActionBound ν m
      (fun t => tensorSq (g t) (hermitianHessian (g t) (w t))) B →
    ∀ v : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v → HasCompactSupport v →
    (u (pt 0) : M → ℝ) =ᵐ[μ] v →
    let f := fun t => if t = 0 then v else w t
    let R := fun t x => 2 * tensorPair (g t) (ricciBilinear (g t)) (hessFun (g t) (w t)) x
    ∃ J : Set ℝ, 0 ∈ J ∧ (∀ᵐ t ∂ν, t ∈ J) ∧
      ∀ k : Lp ℝ 2 μ,
      let P := fun t (b : M → ℝ) => ∫ x, F.scalarL2 k (pt (T - t)) x * b x ∂m t
      ∀ s ∈ J, ∀ b ∈ J, 0 ≤ s → s < b → b < T →
        IntegrableOn (fun t => P t (R t)) (Ioo s b) ∧
        P b (L b (f b)) - P s (L s (f s)) = ∫ t in Ioo s b, P t (R t)

open DifferentialGeometry.Integral.DivergenceTheorem
open private moving_memLp square_compare from
  RicciFlow.Analysis.Sobolev.ScalarGalerkinInitialProjection
open private tensorSq_hermitianHessian_smooth from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian
local notation "II" => 𝓘(ℝ, E)

/-- The projected action supplies all the frozen majorants. A compact
source also supplies a good endpoint independently of the open-time action. -/
theorem native_kahler_domain_pairing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeKahlerDomainPairingContract S := by
  classical
  intro hS c T hT hKD F V u w hp hw q μ g m ν L pt hk hd hi hZ B hact v hv hc hu f R
  obtain ⟨C, hC, hgen⟩ := native_kahler_generator S hS c T hT hKD F hk
  obtain ⟨Y, hY, _, hcost⟩ := hact
  let H := fun t => tensorSq (g t) (hermitianHessian (g t) (f t))
  let A := fun t x => C * Real.sqrt (H t x)
  let a := fun r t x => 2 * tensorPair (g r) (ricciBilinear (g r)) (hessFun (g r) (f t)) x
  let K := Real.sqrt (F.metricConstant ^ Module.finrank ℝ E)
  let P₀ := |∫ x, H 0 x ∂m 0|
  let E₀ := fun t => |Y t| + P₀
  let G := fun t => 1 + K * C ^ 2 * E₀ t
  let J := {t : ℝ | ContMDiff II 𝓘(ℝ) ∞ (f t) ∧ (u (pt t) : M → ℝ) =ᵐ[μ] f t ∧
    (∃ z, scalarH1ToL2 q z = u (pt t)) ∧ MemLp (L t (f t)) 2 (m t) ∧
    Integrable (H t) (m t) ∧ (∫ x, H t x ∂m t) ≤ E₀ t}
  have h0 : (0 : ℝ) ∈ J := by
    have he : f 0 = v := by simp [f]
    have hm : IsFiniteMeasureOnCompacts (m 0) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g 0)
    refine ⟨he.symm ▸ hv, he.symm ▸ hu, ?_, ?_, ?_, ?_⟩
    · refine ⟨smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q v hv hc⟩, ?_⟩
      apply Lp.ext
      rw [scalarH1ToL2_smoothToTensorH1Compl]
      exact (show _ =ᵐ[μ] v from by
        simpa only [SmoothCcTensor.scalar0_ofScalar] using
          (SmoothCcTensor.memLp_scalar0 q (SmoothCcTensor.ofScalar q v hv hc) 2).coeFn_toLp).trans
        hu.symm
    · have hl : L 0 v = ΔG (g 0) ⟨v, hv⟩ := funext (laplacian_levi_eq _ hv)
      rw [he, hl]
      exact (Δ_g_contMDiff (g 0) ⟨v, hv⟩).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_divergence_g (g 0) (hasCompactSupport_grad_g (g 0) ⟨v, hv⟩ hc))
    · unfold H
      rw [he]
      apply (tensorSq_hermitianHessian_smooth (g 0) (hk 0 ⟨le_rfl, hT.le⟩)
        ⟨v, hv⟩).continuous.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact (hc : IsCompact (tsupport v))
      intro x hx
      by_contra h
      apply hx
      have hz : hessFun (g 0) (0 : M → ℝ) x = 0 := by
        simpa using congrFun (hessFun_smul (g 0) 0 (fun _ : M => (1 : ℝ))) x
      have hh : hessFun (g 0) v x = 0 :=
        (hessFun_congr (g 0) (notMem_tsupport_iff_eventuallyEq.mp h)).trans hz
      change tensorSq (g 0) (hermitianHessian (g 0) v) x = 0
      simp [tensorSq, tensorPair, hermitianHessian_apply, hh]
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hsub : ν ≤ timeMeasure T := Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have hj : ∀ᵐ t ∂ν, t ∈ J ∧ f t = w t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub hp.2.1, hi, hcost]
      with t ht hV hi' hcost'
    have he : f t = w t := ite_eq_right ht.1.ne'
    refine ⟨?_, he⟩
    have hwt := hw.2 t ht
    have hl : L t (w t) = ΔG (g t) ⟨w t, hwt.1⟩ := funext (laplacian_levi_eq _ hwt.1)
    have hcont : Continuous (L t (w t)) := hl.symm ▸ (Δ_g_contMDiff (g t) ⟨w t, hwt.1⟩).continuous
    have hm := (memLp_two_iff_integrable_sq (μ := m t) hcont.aestronglyMeasurable).2 hi'
    simp only [J, mem_ofPred_eq, H, he]
    exact ⟨hwt.1, hwt.2.1.symm, ⟨V t, hV.symm⟩, hm, hcost'.1,
      hcost'.2.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
  have hG : Integrable G ν := by
    have ht (b : ℝ) : Integrable (fun _ => b) ν := integrableOn_const measure_Ioo_lt_top.ne
    exact (ht 1).add ((hY.abs.add (ht P₀)).const_mul (K * C ^ 2))
  have hm (t : ℝ) (ht : t ∈ J) (ht' : t ∈ Ico 0 T) :
      MemLp (L t (f t)) 2 μ ∧ MemLp (A t) 2 μ ∧
        Real.sqrt (∫ x, A t x ^ 2 ∂μ) ≤ G t := by
    obtain ⟨_, _, _, hL, hH, hE⟩ := ht
    have hb := metricUniformEquivalentOn_symm (F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht'.1, by linarith [ht'.2]⟩)
    have hs : (fun x => A t x ^ 2) = fun x => C ^ 2 * H t x := by
      funext x
      unfold A
      rw [mul_pow, Real.sq_sqrt (tensorSq_nonneg _ _ _)]
    have ha : MemLp (A t) 2 (m t) := by
      have hma : AEStronglyMeasurable (A t) (m t) :=
        aestronglyMeasurable_const.mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable)
      apply (memLp_two_iff_integrable_sq hma).2
      rw [hs]
      exact hH.const_mul _
    refine ⟨moving_memLp _ _ hb hL, moving_memLp _ _ hb ha, ?_⟩
    have he : (∫ x, A t x ^ 2 ∂μ) ≤ K * C ^ 2 * E₀ t := by
      refine (square_compare _ _ hb ha).trans ?_
      rw [hs, integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
        (Real.sqrt_nonneg _)
    have hn : 0 ≤ K * C ^ 2 * E₀ t := by unfold E₀ K P₀; positivity
    unfold G
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (K * C ^ 2 * E₀ t)]⟩
  refine ⟨J, h0, hj.mono (fun _ h => h.1), ?_⟩
  intro k P s hs b hb hs' hsb hb'
  have hpair := native_domain_pairing S hS c T hT hKD F V u w hp hw hd hi hZ f a J G hj hG
    (by
      intro t ht ht'
      have h := hgen (f t) ht.1 t (Ico_subset_Icc_self ht')
      have hm' := hm t ht ht'
      exact ⟨ht.1, ht.2.1, ht.2.2.1, hm'.1, (h t ⟨le_rfl, ht'.2.le⟩).1.aestronglyMeasurable,
        A t, hm'.2.1, hm'.2.2, fun r hr => (h r hr).2⟩) k s hs b hb hs' hsb hb'
  have he : (fun t => P t (a t t)) =ᵐ[volume.restrict (Ioo s b)] fun t => P t (R t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [a, f, ite_eq_right (hs'.trans_lt ht.1).ne', R]
  exact ⟨hpair.1.congr_fun_ae he, hpair.2.trans (integral_congr_ae he)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_kahler_domain_pairing))

end DifferentialGeometry.PDE.RicciFlow
end
