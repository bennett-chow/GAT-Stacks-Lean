/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTestedPrimitive
import OriginalCompactInitialLiftSources

/-! # Strong fixed-space derivative of the physical forward heat -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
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

/-- The derivative is represented by the physical Laplacian for almost
every elapsed time. The path and both traces are those of the given solution. -/
def nativeForwardStrongDerivativeContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (c T : ℝ) (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT) (V u w),
    nativeForwardHeatPath S hT F V u → nativeForwardRepresentative S hT (c := c) u w →
    let q := S.family.metric c
    let μ := riemannianVolumeMeasure I M q
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure I M (g t)
    let ν := volume.restrict (Ioo 0 T)
    let L := fun t => laplacian (LeviCivita (g t)) (g t) (w t)
    let U := fun t => u (projIcc 0 T hT.le t)
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => w r x) (L t x) t) →
    (∀ᵐ t ∂ν, Integrable (fun x => L t x ^ 2) (m t)) →
    Integrable (fun t => ∫ x, L t x ^ 2 ∂m t) ν →
    AbsolutelyContinuousOnInterval U 0 T ∧
    ∃ d : ℝ → Lp ℝ 2 μ, MemLp d 2 (timeMeasure T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, U t = U 0 + ∫ r in (0 : ℝ)..t, d r) ∧
      ∀ᵐ t ∂ν, HasDerivAt U (d t) t ∧ (d t : M → ℝ) =ᵐ[μ] L t ∧
        (d t : M → ℝ) =ᵐ[m t] L t

open private time_facts from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardClassical
open private moving_memLp volume_bound square_compare from
  RicciFlow.Analysis.Sobolev.ScalarGalerkinInitialProjection

private lemma continuous_time_slice {X : Type*} [TopologicalSpace X]
    {T : ℝ} {f : ℝ → X → ℝ}
    (h : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo 0 T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ioo 0 T) : Continuous (f t) := by
  rw [← continuousOn_univ]
  exact h.comp (f := fun x : X => (t, x)) (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨ht, mem_univ x⟩)

/-- The primitive is taken in the fixed reference space. The derivative
there is the moving Laplacian, with no scalar-curvature correction. -/
theorem native_forward_strong_derivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardStrongDerivativeContract S := by
  classical
  intro c T hT F V u w hp hw q μ g m ν L U hd hi hZ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let K := Real.sqrt (F.metricConstant ^ Module.finrank ℝ E)
  let G := fun t => K * ∫ x, L t x ^ 2 ∂m t
  let d (t : ℝ) : Lp ℝ 2 μ := if h : MemLp (L t) 2 μ then h.toLp (L t) else 0
  have hL : ContinuousOn (fun p : ℝ × M => L p.1 p.2) (Ioo 0 T ×ˢ univ) := by
    apply (time_facts hw.1).1.congr
    exact fun p hp => (hd p.1 hp.1 p.2).deriv.symm
  have he : ∀ᵐ t ∂ν, ‖d t‖ ^ 2 ≤ G t ∧ (d t : M → ℝ) =ᵐ[μ] L t ∧
      (d t : M → ℝ) =ᵐ[m t] L t := by
    filter_upwards [hi, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    have hc := continuous_time_slice (f := L) hL t ht'
    have hr : MemLp (L t) 2 (m t) :=
      (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ht
    have hb := F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht'.1.le, by linarith [ht'.2]⟩
    have hb' := metricUniformEquivalentOn_symm hb
    have hq : MemLp (L t) 2 μ := moving_memLp (g t) q hb' hr
    have ha : (d t : M → ℝ) =ᵐ[μ] L t := by
      rw [show d t = hq.toLp (L t) by simp [d, hq]]
      exact hq.coeFn_toLp
    refine ⟨?_, ha, (Measure.absolutelyContinuous_of_le_smul
      (volume_bound q (g t) hb)).ae_eq ha⟩
    refine le_trans (le_of_eq ?_) (square_compare (g t) q hb' hr)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [Real.inner_apply, hx, sq]
  obtain ⟨v, hv, hc, _, hdense, _⟩ := (exists_dense_scalarH1CountableCore q).2
  let b := fun i => scalarH1ToL2 q
    (smoothToTensorH1Compl q 0 0 ⟨SmoothCcTensor.ofScalar q (v i) (hv i) (hc i)⟩)
  have hb (i : ℕ) : (b i : M → ℝ) =ᵐ[μ] v i := by
    unfold b
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 q (SmoothCcTensor.ofScalar q (v i) (hv i) (hc i)) 2).coeFn_toLp
  have htest (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun r => ⟪b i, U r⟫_ℝ) (∫ x, L t x * v i x ∂μ) t := by
    have hm : ContinuousOn (fun p : ℝ × M => v i p.2) (Ioo 0 T ×ˢ univ) :=
      ((hv i).continuous.comp continuous_snd).continuousOn
    have ht' := DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
      (μ := μ) (f := fun r x => w r x * v i x) (f' := fun r x => L r x * v i x)
      isOpen_Ioo (hc i)
      (fun _ x _ hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
      (hw.1.continuousOn.mul hm) (hL.mul hm)
      (fun r hr x => (hd r hr x).mul_const _) ht
    apply ht'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb i, (hw.2 r hr).2.1] with x hx hx'
    rw [Real.inner_apply, hx, hx', mul_comm]
  have htests (i : ℕ) :
      let f := fun t => ⟪b i, U t⟫_ℝ
      ContinuousOn f (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t) ∧
      ∀ᵐ t ∂ν, deriv f t = ⟪b i, d t⟫_ℝ := by
    intro f
    refine ⟨?_, fun t ht => (htest i t ht).differentiableAt, ?_⟩
    · simp only [f, real_inner_comm _ (b i)]
      exact ((hp.1 (b i)).comp (continuous_projIcc (h := hT.le))).continuousOn
    filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t he' ht
    unfold f
    rw [(htest i t ht).deriv, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he'.2.1, hb i] with x hx hx'
    rw [Real.inner_apply, hx, hx', mul_comm]
  obtain ⟨hd2, hac, heq, hder⟩ :=
    native_tested_primitive (Lp ℝ 2 μ) T hT b hdense U d G (hZ.const_mul K)
      (he.mono fun _ h => h.1) htests
  exact ⟨hac, d, hd2, heq, (hder.and he).mono fun _ h => ⟨h.1, h.2.2⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms continuous_time_slice))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_forward_strong_derivative))

end DifferentialGeometry.PDE.RicciFlow
end
