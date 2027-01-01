/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardHeatMass
import OriginalHeatBallMeanSources

/-! # Proper scalar smoothing by forward heat alone -/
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
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Only existence with the continuous initial trace is requested of the heat solver.
The constants are simultaneous over all source clocks, end clocks and tests. -/
def nativeForwardSmoothingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ α a T q C B : ℝ, α < a → a < T → 1 < q → 0 < C → 0 ≤ B →
    nativeVarianceGeometry S α T →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
    (∀ t ∈ Ioo a T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    (∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ, ∃ U, nativeContinuousHeat S s T U ∧ U s = f) →
    ∃ K : ℝ, 0 < K ∧ nativeScalarSmoothing S a T
      (fun s t => K / (t - s) ^ (q / (q - 1))) (fun s => K / (T - s) ^ (q / (q - 1)))

variable {D : RealTimeInterval}

omit [PreconnectedSpace M] in
private lemma proper_slabs (S : SolutionOn (I := II) (M := M) D)
    {α a s T B : ℝ} (ha : α < a) (hs : s ∈ Ico a T) (hB : 0 ≤ B)
    (hg : nativeVarianceGeometry S α T)
    (hb : ∀ r ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric r) x) :
    ∀ b ∈ Ioo s T, nativeForcingSlab S s b T := by
  intro b h
  have hα := ha.trans_le hs.1
  refine ⟨fun r hr => hg.1 ⟨hα.trans_le hr.1, hr.2⟩, ?_⟩
  intro v hv
  refine ⟨(hg.2 v b (hα.trans_le hv.1) hv.2 h.2).2.1, B, hB, ?_⟩
  exact fun r hr => hb _ ⟨(hs.1.trans hv.1).trans_lt hr.1, hr.2.trans_lt h.2⟩

/-- The upper bound uses no heat kernel and is uniform up to the terminal clock
with its explicit lag power. -/
theorem native_forward_smoothing (S : SolutionOn (I := II) (M := M) D) :
    nativeForwardSmoothingContract S := by
  intro hS α a T q C B ha ht hq hc hB hg hb hsupp hex
  have hg' : nativeVarianceGeometry S a T :=
    ⟨(Ioo_subset_Ioo ha.le le_rfl).trans hg.1, fun r w h => hg.2 r w (ha.trans h)⟩
  obtain ⟨K, hK, hm⟩ := native_weighted_heat_mean S hS a T q C ht hq hc hg' hsupp
  let L := K * Real.exp (B * (T - a))
  let d := q / (q - 1)
  have hL : 0 < L := mul_pos hK (Real.exp_pos _)
  refine ⟨L, hL, ?_⟩
  intro s hs μ
  have hts : 0 < T - s := sub_pos.mpr hs.2
  have hlag : ContinuousAt (fun r => L / (r - s) ^ d) T := by fun_prop (disch := positivity)
  refine ⟨hlag.tendsto.mono_left nhdsWithin_le_nhds, ?_, ?_⟩
  · intro r hr
    have := sub_pos.mpr hr.1
    change 0 ≤ L / (r - s) ^ d
    positivity
  intro f
  obtain ⟨U, hU, hf⟩ := hex s hs f
  refine ⟨U, hU, hf, ?_⟩
  intro hn
  have hsl := proper_slabs S ha hs hB hg hb
  obtain ⟨hconst, hcmp⟩ := native_continuous_heat_trace S hS s T hsl
  have hpos : ∀ r ∈ Ico s T, ∀ x, 0 ≤ U r x :=
    ((hcmp _ (hconst 0)).2.2 U hU).2 (fun x => by rw [hf]; exact hn x)
  obtain ⟨u, hu, he⟩ := hU.2.1
  have hp (r : ℝ) (hr : r ∈ Ioo s T) (x : M) : 0 ≤ u r x := by
    rw [← he r hr x]
    exact hpos r (Ioo_subset_Ico_self hr) x
  have hcap (b : ℝ) (h : b ∈ Ioo s T) : ∃ A : ℝ, ∀ r ∈ Ioo s b, ∀ x, u r x ≤ A := by
    obtain ⟨A, hh⟩ := hU.2.2 b h
    refine ⟨A, ?_⟩
    intro r hr x
    rw [← he r ⟨hr.1, hr.2.trans h.2⟩ x]
    exact (le_abs_self _).trans (hh r ⟨hr.1, hr.2.le⟩ x)
  let m := ∫ x, f x ∂μ
  have h0 : 0 ≤ m := integral_nonneg hn
  have hmass (r : ℝ) (hr : r ∈ Ioo s T) :
      (∫ x, u r x ∂riemannianVolumeMeasure II M (S.family.metric r)) ≤
        Real.exp (B * (T - a)) * m := by
    obtain ⟨hlog, hl, _⟩ := hg.2 s r (ha.trans_le hs.1) hr.1 hr.2
    obtain ⟨_, _, _, _, _, _, hV, _⟩ := hlog.2.2
    have hv := (hV s (left_mem_Icc.mpr hr.1.le)).1
    have h := native_forward_heat_mass S hS s r T B U hr.1 hr.2 hB (hsl r hr).1
      (fun z hz => hb _ ⟨hs.1.trans_lt hz.1, hz.2⟩) hl hv hU hpos
    rw [hf, show U r = ⇑(u r) from funext (he r hr)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub hr.2.le hs.1) hB)) h0)
  intro t htt x
  have h := hm s hs u _ hu (mul_nonneg (Real.exp_pos _).le h0) hcap hp hmass t htt x
  have hτ := sub_pos.mpr htt.1
  change U t x ≤ L / (t - s) ^ d * m
  rw [he t htt x, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  exact h.trans_eq (mul_assoc K _ m).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_forward_smoothing))

end DifferentialGeometry.PDE.RicciFlow
end
