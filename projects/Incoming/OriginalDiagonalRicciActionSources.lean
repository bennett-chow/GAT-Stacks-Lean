/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiagonalRicciAction
import OriginalExponentialCutoffSources

/-! # Physical Ricci square on the actual open locus -/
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

/-- A finite time majorant for the physical Ricci square, with spatial
integrability on almost every time slice. No heat construction is used. -/
def nativePhysicalRicciActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s b d T B V : ℝ) (φ v : ℝ → C^∞⟮II, M; ℝ⟯),
    α < s → s < b → b < d → d < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    slabLogLaplacian S s (b - s) → slabVolumeBound S s (b - s) V →
    (∀ t ∈ Ioo α d, ∀ x, -B ≤ S.scalar t x) →
    let g := fun r => S.family.metric (s + r)
    let μ := fun r => riemannianVolumeMeasure II M (g r)
    ∃ L : ℝ, nativeActionBound (timeMeasure (b - s)) μ
      (fun r x => 2 * tensorSq (g r) (ricciBilinear (g r)) x) L

private lemma real_cap_limit (F : ℝ) (h : 0 ≤ F) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) / (j + 1 + F : ℝ)) atTop (𝓝 1) := by
  have hn : Tendsto (fun j : ℕ => (j : ℝ) + 1 + F) atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one).trans
      (le_add_of_nonneg_right h)) tendsto_natCast_atTop_atTop
  have ht := ((tendsto_const_nhds (x := F)).div_atTop hn).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [] with j
  field_simp
  ring

/-- The scalar forcing, multiplier, endpoint mass and log costs are all
constructed before applying the limit on the same physical volume. -/
theorem native_physical_ricci_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativePhysicalRicciActionContract S := by
  intro hS α s b d T B V φ v hα hs hb hd hB ha hlog hv hl g μ
  obtain ⟨a, hαa, has⟩ := exists_between hα
  let m := fun t => riemannianVolumeMeasure II M (S.family.metric t)
  let N := fun j : ℕ => (j : ℝ) + 1
  let F := fun t x => S.scalar t x + B
  let β := fun j t x => N j / (N j + F t x)
  let A₂ := fun t => tensorSq (S.family.metric t) (ricciBilinear (S.family.metric t))
  let P := fun j t x => 2 * (β j t x) ^ 2 * A₂ t x
  let n : ℝ := Module.finrank ℂ E
  let Z := (n / (T - b) + B) * V
  have hj : Icc s b ⊆ Ioo a d := fun _ ht => ⟨has.trans_le ht.1, ht.2.trans_lt hb⟩
  have hr : Ico a d ⊆ D.regular :=
    fun t ht => ha.1 ⟨hαa.trans_le ht.1, ht.2.trans hd⟩
  have hlow : ∀ t ∈ Ico a d, ∀ x, -B ≤ S.scalar t x :=
    fun t ht => hl t ⟨hαa.trans_le ht.1, ht.2⟩
  have hsub : Icc s b ⊆ Ico a d := hj.trans Ioo_subset_Ico_self
  have hlow' := fun t ht => hlow t (hsub ht)
  have hvol (t) (ht : t ∈ Icc s b) : IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V := by
    have hu := hv (t - s) ⟨sub_nonneg.mpr ht.1, sub_le_sub ht.2 le_rfl⟩
    rw [add_sub_cancel] at hu
    exact hu
  obtain ⟨W, A, C, hA, hc, hw, hW⟩ :=
    native_frozen_multiplier S hS α s b T B φ v hα hs (hb.trans hd) hB ha hlow'
  have hmass := native_physical_scalar_mass S hS α s b T B φ v hα hs (hb.trans hd)
    hB ha hlog hlow' (fun t ht => (hvol t ht).1)
  have hF (t) (ht : t ∈ Icc s b) (x) : 0 ≤ F t x := by
    unfold F
    linarith [hlow' t ht x]
  refine native_diagonal_action S hS s b A C Z (Ioo a d) W P (fun t x => 2 * A₂ t x)
    hs hA hc isOpen_Ioo hj (Ioo_subset_Ico_self.trans hr) hlog
    (hw.mono (prod_mono_left (Ioo_subset_Ioo hαa.le hd.le))) ?_ ?_ ?_
  · intro t ht x
    obtain ⟨hwx, hk⟩ := hW t ht x
    refine ⟨hwx, ?_⟩
    intro χ hχ
    have hn := mul_nonneg (mul_nonneg (sq_nonneg (χ x)) (zero_le_one.trans hwx.1)) (hF t ht x)
    refine le_trans ?_ (hk χ hχ)
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left hn
  · intro j
    have hn : 0 < N j := by unfold N; positivity
    obtain ⟨U, _, hU, _, hval, hp, _⟩ :=
      native_ricci_quadratic S hS a b d B (N j) (has.trans hs) hb hB hn hr hlow
    refine ⟨U, hU.2.1, ?_⟩
    intro t ht
    have hne (x) := add_pos_of_pos_of_nonneg hn (hF t ht x)
    have hβ (x) : β j t x ≤ 1 := (div_le_one (hne x)).mpr (le_add_of_nonneg_right (hF t ht x))
    have hu (x) := hval t (hsub ht) x
    have hle (x) : U t x ≤ F t x := (hu x).1.le.trans
      (mul_le_of_le_one_left (hF t ht x) (hβ x))
    have : IsFiniteMeasure (m t) := (hvol t ht).1
    have hi : Integrable (F t) (m t) := (hmass t ht).1.add (integrable_const B)
    have hi' : Integrable (U t) (m t) := hi.mono' (U t).contMDiff.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu x).2.1.1]; exact hle x)
    refine ⟨?_, hi', (integral_mono hi' hi hle).trans ((hmass t ht).2.trans ?_),
      fun x => ⟨(hu x).2.1, mul_nonneg (by positivity) (tensorSq_nonneg _ _ _),
        hp t (hj ht) x⟩⟩
    · have hct : Continuous (F t) := (metricScalar_smooth (S.family.metric t)).continuous.add
        continuous_const
      have hcβ : Continuous (β j t) :=
        continuous_const.div (continuous_const.add hct) (fun x => (hne x).ne')
      exact (continuous_const.mul (hcβ.pow 2)).mul
        (tensorSq_ricci_smooth (S.family.metric t)).continuous
    · have hn' : 0 ≤ n := by unfold n; positivity
      have htb := sub_pos.mpr (hb.trans hd)
      exact mul_le_mul (add_le_add (div_le_div_of_nonneg_left hn' htb
        (sub_le_sub_left ht.2 T)) le_rfl) (hvol t ht).2 measureReal_nonneg (by positivity)
  intro t ht x
  simpa only [one_pow, mul_one] using
    (((real_cap_limit _ (hF t ht x)).pow 2).const_mul 2).mul_const (A₂ t x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_physical_ricci_action))

end DifferentialGeometry.PDE.RicciFlow
end
