/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialMass
import OriginalRicciTruncationSources

/-! # Physical scalar mass by freezing and compact transfer -/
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
local notation "II" => 𝓘(ℝ, E)

/-- Physical scalar control without prior curvature integrability or any heat path. -/
def nativePhysicalScalarMassContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s b T B : ℝ) (φ v : ℝ → C^∞⟮II, M; ℝ⟯),
    α < s → s < b → b < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    slabLogLaplacian S s (b - s) →
    (∀ t ∈ Icc s b, ∀ x, -B ≤ S.scalar t x) →
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    (∀ t ∈ Icc s b, IsFiniteMeasure (μ t)) →
    ∀ t ∈ Icc s b,
      Integrable (S.scalar t) (μ t) ∧
      (∫ x, S.scalar t x + B ∂μ t) ≤
        ((Module.finrank ℂ E : ℝ) / (T - t) + B) * (μ t).real univ

open private mixed_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [T2Space M] [SigmaCompactSpace M] in
private lemma positive_trace (g k : SmoothRiemannianMetric II M) (hk : CanonicalKahler.Hermitian k)
    (x : M) : 0 ≤ nativeMixedTrace g k x := by
  let e := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  rw [mixed_sum g k hk x e ho]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => metric_inner_self_nonneg k x _)) zero_le_two

private lemma potential_dominates {R n q B A : ℝ} (hq : 0 < q) (hA : 0 ≤ A) :
    R + B ≤ n / q + B + 1 / (2 * q) * (0 + -1 * (2 * n - 2 * q * R - 2 * A)) := by
  field_simp
  linarith

private lemma comparison_mass {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {α t c T B : ℝ} (φ v : ℝ → Sc)
    (ht : α < t) (hc : c ∈ Ioo t T) (hB : 0 ≤ B)
    (ha : nativeAffinePotentialPath S α T φ v)
    (hl : ∀ x, -B ≤ S.scalar t x) (L : Sc) (K : ℝ)
    (hL : ∀ x, 1 ≤ L x) (hk : ∀ z : ℝ, IsCompact {x | L x ≤ z}) :
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure II M g
    IsFiniteMeasure μ →
    (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
    Integrable (fun x => S.scalar t x + B) μ ∧
      (∫ x, S.scalar t x + B ∂μ) ≤ ((Module.finrank ℂ E : ℝ) / (c - t) + B) * μ.real univ := by
  intro g μ hμ hf
  have hc' : c ∈ Ioo α T := ⟨ht.trans hc.1, hc.2⟩
  have H := (native_frozen_potential S hS α T B φ v (hc'.1.trans hc'.2) hB ha).1 c hc'
  obtain ⟨A, hA⟩ := H.1.2.2
  let u := nativeFrozenPotential (E := E) φ v c t
  let q := c - t
  have hq : 0 < q := sub_pos.mpr hc.1
  let V : Sc := (1 / (2 * q)) • (ContMDiffMap.const |A| + (-1 : ℝ) • u)
  refine native_potential_mass g hμ L V K _ (1 / (2 * q) * (|A| + |A|))
    (fun x => S.scalar t x + B) hL hk hf ?_ (by positivity) ?_
    ((metricScalar_smooth g).continuous.add continuous_const) ?_
  · change 0 ≤ (Module.finrank ℂ E : ℝ) / q + B
    positivity
  · intro x
    have hh : |u x| ≤ |A| := (hA t ⟨ht.le, hc.1.le⟩ x).trans (le_abs_self _)
    change 1 / (2 * q) * (|A| + -1 * u x) ∈ _
    exact ⟨mul_nonneg (by positivity) (by linarith [(abs_le.mp hh).2]),
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hh).1]) (by positivity)⟩
  intro x
  refine ⟨by linarith [hl x], ?_⟩
  unfold V
  rw [laplace_scale, Δ_g_add, Δ_g_const, laplace_scale]
  have hd : ΔG g u x = _ := (H.2.2 t ⟨ht, hc.1.le⟩ x).2
  rw [hd]
  exact potential_dominates hq (positive_trace g _ (ha.2.1 c hc').1 x)

/-- Freeze later than the physical clock. The cutoff disappears at each
fixed comparison time before passing to the terminal lag. -/
theorem native_physical_scalar_mass {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativePhysicalScalarMassContract S := by
  intro hS α s b T B φ v hα _ hb hB ha hlog hl μ hμ t ht
  have htT := ht.2.trans_lt hb
  obtain ⟨L, K, hL, hk, hf⟩ := hlog
  have ht' : t - s ∈ Icc 0 (b - s) := ⟨sub_nonneg.mpr ht.1, sub_le_sub ht.2 le_rfl⟩
  have h := hf (t - s) ht'
  rw [add_sub_cancel] at h
  have hc (c) (hct : c ∈ Ioo t T) :=
    comparison_mass S hS φ v (hα.trans_le ht.1) hct hB ha (hl t ht) L K hL hk (hμ t ht) h
  obtain ⟨c, htc, hcT⟩ := exists_between htT
  have : IsFiniteMeasure (μ t) := hμ t ht
  constructor
  · apply ((hc c ⟨htc, hcT⟩).1.sub (integrable_const (μ := μ t) B)).congr
    exact ae_of_all _ (fun x => add_sub_cancel_right (S.scalar t x) B)
  let n : ℝ := Module.finrank ℂ E
  have htend : Tendsto (fun r => (n / (r - t) + B) * (μ t).real univ) (𝓝[<] T)
      (𝓝 ((n / (T - t) + B) * (μ t).real univ)) :=
    (((tendsto_const_nhds.div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t)
      (sub_pos.mpr htT).ne').add_const B).mul_const _)
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsLT htT] with e he
    exact (hc e he).2)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_physical_scalar_mass))

end DifferentialGeometry.PDE.RicciFlow
end
