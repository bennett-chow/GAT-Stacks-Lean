/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogPotentialEnergy
import OriginalDistanceClipSources

/-! # The smooth frozen potential at a single physical lag -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- The scale q remains T − s throughout. The output bounds hold
for every b before the terminal time with the same constants. -/
def nativeFrozenLogEnergyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s T B : ℝ) (φ v : ℝ → Sc),
    a < s → s < T → 0 ≤ B → nativeAffinePotentialPath S a T φ v →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    let q := T - s
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    let N := (Module.finrank ℂ E : ℝ) + B * q
    IsFiniteMeasure μ → (∃ c : ℝ, 0 < c ∧ slabLogLaplacian S s c) →
    ∀ (k : Lp ℝ 2 μ) (ρ : Sc) (A : ℝ), ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → hasRowCutoffs g ρ →
    let ν := nativeRowMeasure μ k
    let F := normGradSqFun g (fun x => Real.log (ρ x))
    IsProbabilityMeasure ν → ν ≤ ENNReal.ofReal A • μ → Integrable F ν →
    q * (∫ x, F x ∂ν) ≤ N →
    ∃ U : ℝ, ∀ b ∈ Ioo s T, ∃ P : Sc,
      (∀ x, P x = 1 + (nativeFrozenPotential φ v b s x + B * (b - s) ^ 2) / q) ∧
      (∀ x, P x ∈ Icc 1 U) ∧
      (∀ x, q * ΔG g P x = 2 * (Module.finrank ℂ E : ℝ) -
        2 * (b - s) * S.scalar s x - 2 * nativeMixedTrace g (S.family.metric b) x) ∧
      (∀ x, q * ΔG g P x ≤ 2 * N) ∧
      let E₀ := normGradSqFun g (fun x => Real.log (P x))
      Integrable E₀ ν ∧ q * (∫ x, E₀ x ∂ν) ≤ 4 * N

open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private positive_trace from OriginalPotentialMassSources

private lemma corrected_nonneg {s b B : ℝ} (F : ℝ → ℝ)
    (hs : s < b) (hz : F b = 0) (hc : ContinuousOn F (Icc s b))
    (hd : ∀ r ∈ Ioo s b, HasDerivAt F (deriv F r) r ∧ deriv F r ≤ 2 * (b - r) * B) :
    0 ≤ F s + B * (b - s) ^ 2 := by
  let U (r : ℝ) := F r + B * (b - r) ^ 2
  have hu : AntitoneOn U (Icc s b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => deriv F r - 2 * (b - r) * B)
      (convex_Icc s b) (hc.add (by fun_prop)) ?_ ?_
    · rw [interior_Icc]
      intro r hr
      apply HasDerivAt.hasDerivWithinAt
      convert (hd r hr).1.add ((((hasDerivAt_id' r).const_sub b).pow 2).const_mul B) using 1
      ring
    rw [interior_Icc]
    exact fun r hr => sub_nonpos.mpr (hd r hr).2
  simpa [U, hz] using hu (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le

private lemma frozen_sign {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {a s T B : ℝ} (φ v : ℝ → Sc)
    (has : a < s) (hst : s < T) (hB : 0 ≤ B) (hp : nativeAffinePotentialPath S a T φ v)
    (hR : ∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) {b : ℝ} (hb : b ∈ Ioo s T) (x : M) :
    0 ≤ nativeFrozenPotential φ v b s x + B * (b - s) ^ 2 := by
  obtain ⟨htr, hz, hid⟩ := (native_frozen_potential S hS a T B φ v (has.trans hst) hB hp).1
    b ⟨has.trans hb.1, hb.2⟩
  refine corrected_nonneg (fun r => nativeFrozenPotential φ v b r x) hb.1 (hz x) ?_ ?_
  · have hm : MapsTo (fun r : ℝ => (r, x)) (Icc s b) (Icc a b ×ˢ (univ : Set M)) :=
      fun _ hr => ⟨⟨has.le.trans hr.1, hr.2⟩, mem_univ _⟩
    have hcont : ContinuousOn (fun r : ℝ => (r, x)) (Icc s b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have h := htr.1.comp hcont hm
    exact h
  intro r hr
  have hrt : r ∈ Ioo a T := ⟨has.trans hr.1, hr.2.trans hb.2⟩
  have ht := heat_slice_dt isOpen_Ioo htr.2.1 hrt x
  refine ⟨ht, ?_⟩
  rw [(hid r ⟨hrt.1, hr.2.le⟩ x).1]
  have hlo : -B ≤ metricScalarAt (S.family.metric r) x := hR r hrt x
  linarith only [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hr.2.le)]

/-- Bound the whole family at the fixed scale of the row at s.
The scalar lower bound is used on the interval and at its left endpoint. -/
theorem native_frozen_log_energy {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeFrozenLogEnergyContract S := by
  intro hS a s T B φ v has hst hB hφ hR q g μ N hμ hL k ρ A he hp hc ν F hν hcap hi hI
  have hq : 0 < q := sub_pos.mpr hst
  have hN : 0 ≤ N := by unfold N; positivity
  obtain ⟨c, hc', L, K, hL, hk, hf⟩ := hL
  have hf' := hf 0 (left_mem_Icc.mpr hc'.le)
  rw [add_zero] at hf'
  obtain ⟨_, _, _, hpath⟩ := native_potential_clocks S a T ⊤ (g.restrictOpen ⊤) φ v hφ
  obtain ⟨U, hU⟩ := (native_frozen_potential S hS s T B φ v hst hB
    (hpath s ⟨has.le, hst⟩)).2.1
  refine ⟨1 + U / q, ?_⟩
  intro b hb
  have hb' : b ∈ Ioo a T := ⟨has.trans hb.1, hb.2⟩
  let V := nativeFrozenPotential (E := E) φ v b s
  let P : Sc := ContMDiffMap.const 1 + (1 / q) • (V + ContMDiffMap.const (B * (b - s) ^ 2))
  have hP (x : M) : P x = 1 + (V x + B * (b - s) ^ 2) / q := by
    change 1 + 1 / q * (V x + B * (b - s) ^ 2) = _
    ring
  have hbd (x : M) : P x ∈ Icc 1 (1 + U / q) := by
    rw [hP]
    exact ⟨le_add_of_nonneg_right (div_nonneg
      (frozen_sign S hS φ v has hst hB hφ hR hb x) hq.le),
      add_le_add le_rfl (div_le_div_of_nonneg_right (hU b hb x) hq.le)⟩
  have hid (x : M) : q * ΔG g P x = 2 * (Module.finrank ℂ E : ℝ) -
      2 * (b - s) * S.scalar s x - 2 * nativeMixedTrace g (S.family.metric b) x := by
    have hd : ΔG g V x = _ := ((native_frozen_potential S hS a T B φ v
      (has.trans hst) hB hφ).1 b hb').2.2 s ⟨has, hb.1.le⟩ x |>.2
    unfold P
    refine Eq.trans ?_ hd
    rw [Δ_g_add, Δ_g_const, laplace_scale, Δ_g_add, Δ_g_const, zero_add, add_zero]
    field_simp
  have hut (x : M) : q * ΔG g P x ≤ 2 * N := by
    rw [hid]
    have ht := positive_trace g _ (hφ.2.1 b hb').1 x
    have hr := mul_le_mul_of_nonneg_left (hR s ⟨has, hst⟩ x) (sub_nonneg.mpr hb.1.le)
    have hq' : b - s ≤ q := sub_le_sub hb.2.le le_rfl
    unfold N
    linarith only [ht, hr, mul_le_mul_of_nonneg_left hq' hB]
  obtain ⟨hv, hE⟩ := native_log_potential_energy g hμ L K hL hk hf' k ρ A he hp hc
    hν hcap hi P _ q N hq hN hbd hut
  refine ⟨P, hP, hbd, hid, hut, hv, ?_⟩
  linarith only [hE, hI]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_frozen_log_energy))

end DifferentialGeometry.PDE.RicciFlow
end
