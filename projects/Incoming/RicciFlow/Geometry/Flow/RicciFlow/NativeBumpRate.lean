/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTrace

/-! # A one-sided rate at the terminal regular pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The bump and its Laplacian constant are external to the estimate.
The same bump can therefore be used as the source approaches T. -/
def nativeBumpBound {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (s T : ℝ) (p : M) (ν : Measure M) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ h : C^∞⟮I, M; ℝ⟯, HasCompactSupport h → (∀ x, h x ∈ Icc 0 1) →
    ∀ C : ℝ, 0 ≤ C → (∀ t ∈ Ioo s T, ∀ x, -C ≤ ΔG (S.family.metric t) h x) →
      h p - C * (T - s) ≤ ∫ x, h x ∂ν

/-- Compare on each proper slab, with a single rate C. Only the
Laplacian of the fixed trial enters this rate. -/
def nativeBumpRateContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, s < T → s ∈ D.regular → Ioo s T ⊆ D.regular →
    (∀ b ∈ Ioo s T, slabLogLaplacian S s (b - s) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x) →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯),
      (∀ b ∈ Ioo s T, nativeCompactStart S s b T h u) →
      (∀ x, h x ∈ Icc 0 1) →
      ∀ C : ℝ, 0 ≤ C → (∀ t ∈ Ioo s T, ∀ x, -C ≤ ΔG (S.family.metric t) h x) →
      ∀ (p : M) (z : ℝ), Tendsto (fun b => u b p) (𝓝[<] T) (𝓝 z) →
        h p - C * (T - s) ≤ z

open DifferentialGeometry.Geometry.Connection
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
local notation "Sc" => C^∞⟮I, M; ℝ⟯

/-- The comparison constants on proper intervals need not remain bounded
near T. Only the rate C for the fixed trial survives in the conclusion. -/
theorem native_bump_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) :
    nativeBumpRateContract S := by
  intro hS s T hs hs' hg hsl h u hu hh C hC hΔ p z ht
  have hlim : Tendsto (fun b => h p - C * (b - s)) (𝓝[<] T) (𝓝 (h p - C * (T - s))) :=
    tendsto_const_nhds.sub
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const s).const_mul C)
  apply le_of_tendsto_of_tendsto hlim ht
  filter_upwards [Ioo_mem_nhdsLT hs] with b hb
  obtain ⟨hl, K, hk, hr⟩ := hsl b hb
  obtain ⟨_, ⟨hd, he⟩, hj, h0, B, hB⟩ := hu b hb
  have hi : Ioc s b ⊆ Ioo s T := fun _ ha => ⟨ha.1, ha.2.trans_lt hb.2⟩
  let V : ℝ → Sc := fun r =>
    h + (-1 : ℝ) • u r + ContMDiffMap.const (-(C * (r - s)))
  have hc : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc s b ×ˢ (univ : Set M)) :=
    ((h.contMDiff.continuous.comp continuous_snd).continuousOn.add
      (continuousOn_const.mul hj)).add
      (continuous_const.mul (continuous_fst.sub continuous_const)).neg.continuousOn
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ (univ : Set M)) :=
    ((h.contMDiff.comp contMDiff_snd).contMDiffOn.add (contMDiffOn_const.mul hd)).add
      (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)).neg.contMDiffOn
  have hv : V b p ≤ 0 := by
    refine native_bounded_comparison S hS s b K (1 + B) (Ioo s T) hb.1 hs' hk
      isOpen_Ioo hg hi hl hr V hc hw ?_ ?_ ?_ p
    · intro x
      change h x + -1 * u s x + -(C * (s - s)) ≤ 0
      simp [h0]
    · intro t h' x
      change h x + -1 * u t x + -(C * (t - s)) ≤ 1 + B
      linarith only [(hh x).2, (abs_le.mp (hB t h' x)).1,
        mul_nonneg hC (sub_nonneg.mpr h'.1.le)]
    intro t h' x
    have hd' := (((he t (hi h') x).const_mul (-1)).const_add (h x)).add
      (((hasDerivAt_id' t).sub_const s).const_mul C).neg
    have hv' : deriv (fun a => V a x) t =
        -1 * ΔG (S.family.metric t) (u t) x + -(C * 1) := hd'.deriv
    rw [hv']
    unfold V
    rw [Δ_g_add, Δ_g_const, Δ_g_add, laplace_scale]
    linarith only [hΔ t (hi h') x]
  change h p + -1 * u b p + -(C * (b - s)) ≤ 0 at hv
  linarith only [hv]

end DifferentialGeometry.PDE.RicciFlow
end
