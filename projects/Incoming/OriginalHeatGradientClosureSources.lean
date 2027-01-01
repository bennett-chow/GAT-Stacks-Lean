/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatGradientClosure
import OriginalBoundedComparisonSources
import OriginalScalarActionSources

/-! # The scalar estimates in the compact commutation theorem -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- No initial rate, no bounds on the heat gradient and no full Hessian action as inputs.
The Hermitian action and exceptional bounds only concern strict interior intervals. -/
def nativeCompactHeatTrialConstructionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (k : ℝ → C^∞⟮I, M; ℝ⟯) (s c K V M₀ B : ℝ), s < c → s ∈ D.regular →
    0 ≤ K → 0 ≤ V → 0 ≤ M₀ → 0 ≤ B →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    (∀ t ∈ Ioc s c, (∫ x, k t x ∂μ t) = 1) →
    (∀ t ∈ Ioo s c, ∀ x, k t x ^ 2 ≤ M₀) →
    (∀ t ∈ Ioc s c, ∀ x, -K ≤ metricScalarAt (g t) x) →
    (∀ t ∈ Ioo s c, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    slabLogLaplacian S s (c - s) →
    (∀ a T : ℝ, s < a → 0 < T → a + T < c →
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S a T L) →
    ∀ J : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x,
    (∀ x v, J x (J x v) = -v) →
    (∀ t ∈ Ioo s c, ∀ x v w, (g t).inner x (J x v) (J x w) = (g t).inner x v w) →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯) (U : Set ℝ), HasCompactSupport h →
    IsOpen U → U ⊆ D.regular → Ioc s c ⊆ U →
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s c ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ x, u s x = h x) → (∀ t ∈ Ioc s c, ∀ x, |u t x| ≤ B) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun r => u r x) (ΔG (g t) (u t) x) t) →
    (∀ b ∈ Ioo s c, ∀ a ∈ Ioo s b,
      slabAction S a (b - a) (fun t x => rowHermitianSquare (g t) (u t) x (J x))) →
    nativeCompactHeatTrial S k s c h u ∧
    ∀ t ∈ Ioc s c, ∀ x, 2 * (t - s) * normGradSqFun (g t) (u t) x + u t x ^ 2 ≤ B ^ 2

private lemma shift_log {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {s c a b : ℝ} (hl : slabLogLaplacian S s (c - s)) (ha : s ≤ a) (hb : b ≤ c) :
    slabLogLaplacian S a (b - a) := by
  obtain ⟨L, C, hp, hpr, hf⟩ := hl
  refine ⟨L, C, hp, hpr, ?_⟩
  intro r hr
  have h := hf (a + r - s) ⟨by linarith only [ha, hr.1], by linarith only [hr.2, hb]⟩
  rwa [add_sub_cancel] at h

/-- Construct the compact scalar input of the same-field commutation theorem. -/
theorem native_compact_heat_trial {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeCompactHeatTrialConstructionContract S := by
  intro hS k s c K V M₀ B hsc hs hk hv hm hb g μ hmass hM hr hV hl he
    J hj hi h u U hh ho hU hu hc hf hz hB hd hH
  obtain ⟨N, hn, hΔ, hN⟩ := native_initial_rate S hS s c K B U hsc hs hk ho hU hu
    hl hr h u hh hc hf hz hB hd
  have hsub : Ioo s c ⊆ U := Ioo_subset_Ioc_self.trans hu
  have hreg := hsub.trans hU
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo s c
      regular_subset := hreg.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h' => D.regular_mem_nhds (hreg h') }
  let S' := S.timeRestrict D'
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS' : IsSolutionOn S' :=
    isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hreg
  have hu' := hf.mono (prod_mono hsub (Subset.rfl (s := (univ : Set M))))
  have hd' := fun t (ht : t ∈ Ioo s c) => hd t (hsub ht)
  have ht (b : ℝ) (hb' : b ∈ Ioo s c) (a : ℝ) (ha : a ∈ Ioo s b)
      (r : ℝ) (h' : r ∈ Icc 0 (b - a)) : a + r ∈ Ioo s c :=
    ⟨ha.1.trans_le (le_add_of_nonneg_right h'.1), by linarith only [h'.2, hb'.2]⟩
  have hv' (b : ℝ) (hb' : b ∈ Ioo s c) (a : ℝ) (ha : a ∈ Ioo s b) :
      slabVolumeBound S' a (b - a) V :=
    fun r h' => hV _ (ht b hb' a ha r h')
  have he' (b : ℝ) (hb' : b ∈ Ioo s c) (a : ℝ) (ha : a ∈ Ioo s b) :=
    he a (b - a) ha.1 (sub_pos.mpr ha.2) (by rw [add_sub_cancel]; exact hb'.2)
  have hq (t : ℝ) (h' : t ∈ Ioo s c) (x : M) :
      2 * (t - s) * normGradSqFun (g t) (u t) x + u t x ^ 2 ≤ B ^ 2 := by
    have hI : Ioc s t ⊆ Ioo s c := fun _ ha => ⟨ha.1, ha.2.trans_lt h'.2⟩
    have hbb (r : ℝ) (ha : r ∈ Ioo s c) (y : M) : u r y ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB r (Ioo_subset_Ioc_self ha) y) 2
    refine (native_gradient_of_hermitian_action S' hS' s t (B ^ 2) h'.1 (sq_nonneg _)
      hI J hj hi u hbb hu' hd' ?_).1 t ⟨h'.1, le_rfl⟩ x
    intro b hb' a ha
    obtain ⟨L, hL⟩ := he' b (hI hb') a ha
    exact ⟨hH b (hI hb') a ha, K, V, L, hk, hv' b (hI hb') a ha, hL,
      fun r ha' => hr _ (Ioo_subset_Ioc_self (ht b (hI hb') a ha r ha'))⟩
  obtain ⟨hclose, hgrad⟩ := native_heat_gradient_closure S hS s c (B ^ 2) U
    hsc (sq_nonneg _) ho hU hu u hf hq
  refine ⟨?_, hclose⟩
  refine ⟨K, V, N, M₀, hk, hv, hn, hm, U, ho, hU, hu, hf, hd, hmass, hM,
    fun t h' => hr t (Ioo_subset_Ioc_self h'), hV, ?_, fun t h' => hΔ t (Ioo_subset_Icc_self h'),
    fun t h' => hN t (Ioo_subset_Icc_self h'), ?_, ?_⟩
  · intro d hp heq
    exact he (s + d) d (by linarith only [hp]) hp (by linarith only [heq])
  · intro a ha
    let C := B ^ 2 / (2 * (a - s))
    have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sub_nonneg.mpr ha.1.le))
    refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt hC]
    exact (hgrad a (Ioo_subset_Ioc_self ha)).2
  intro b hb' a ha
  have ha' : a ∈ Ioo s c := ⟨ha.1, ha.2.trans hb'.2⟩
  obtain ⟨L, hL⟩ := he' b hb' a ha
  have hcur := fun r (h' : r ∈ Icc 0 (b - a)) => hr _ (Ioo_subset_Ioc_self (ht b hb' a ha r h'))
  have hvol := hv' b hb' a ha
  have hqi := (native_scalar_action S' hS' a (b - a) K V B 0 (sub_pos.mpr ha.2) hk hb
    le_rfl (ht b hb' a ha) hcur hvol L hL u hu'
    (fun r h' => hB _ (Ioo_subset_Ioc_self (ht b hb' a ha r h'))) (by
      intro r h' x
      rw [(hd' _ (ht b hb' a ha r h') x).deriv]
      exact (abs_nonpos_iff.mpr (sub_eq_zero.mpr rfl)))).1
  refine ⟨shift_log S hl ha.1.le hb'.2.le, ?_⟩
  refine (native_exceptional_hessian S' hS' a (b - a) K (sub_pos.mpr ha.2) hk (ht b hb' a ha)
    hcur u J hj hi hu' hd' ?_ hqi (hH b hb' a ha) L hL).1
  simp only [add_zero]
  exact (hgrad a (Ioo_subset_Ioc_self ha')).1 (hV a ha').1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_heat_trial))

end DifferentialGeometry.PDE.RicciFlow
end
