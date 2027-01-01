/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorVariance
import OriginalBothSquaresSources

/-! # Scalar variance on logarithmic Kähler slabs -/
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
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Geometric inputs throughout interior slabs, before choosing a datum.
No row, heat action, or initial derivative is included. -/
def nativeVarianceGeometry {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (s d : ℝ) : Prop :=
  Ioo s d ⊆ D.regular ∧
  ∀ a b : ℝ, s < a → a < b → b < d →
    nativeLogGeometry S a b ∧ slabLogLaplacian S a (b - a) ∧
    (∃ L : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, exceptionalSlabBounds S a (b - a) L) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x

/-- With u the heat of the datum and v the heat of its square,
only the Jensen inequality, the heat equations and boundedness remain. -/
def nativeLogVarianceContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s d : ℝ, nativeVarianceGeometry S s d →
    ∀ u v, nativeInteriorHeat S s d u → nativeInteriorHeat S s d v →
      (∀ r ∈ Ioo s d, ∀ x, u r x ^ 2 ≤ v r x) →
      ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Ioo s d, ∀ x, |u r x| ≤ B) →
      ∀ t ∈ Ioo s d, ∀ x,
        2 * (t - s) * normGradSqFun (S.family.metric t) (u t) x ≤ v t x - u t x ^ 2

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open private ambient_action from OriginalExhaustedHeatTrialSources in
private lemma interior_coarse {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {s d : ℝ} (hG : nativeVarianceGeometry S s d)
    {u : ℝ → Sc} (hu : nativeInteriorHeat S s d u)
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ r ∈ Ioo s d, ∀ x, |u r x| ≤ B)
    {a t b : ℝ} (ha : a ∈ Ioo s t) (ht : t ∈ Ioo s b) (hd : b < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioc a t, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x ∧
      2 * (r - a) * normGradSqFun (S.family.metric r) (u r) x + u r x ^ 2 ≤ B ^ 2 := by
  have hab := ha.2.trans ht.2
  have hsub : Icc a b ⊆ Ioo s d := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hd⟩
  have ho := Ioo_subset_Icc_self.trans hsub
  have hr := ho.trans hG.1
  obtain ⟨hL, _, _, K, hk, hR⟩ := hG.2 a b ha.1 hab hd
  obtain ⟨_, _, _, V, _, _, hV, _⟩ := hL.2.2
  have hm (r) (h : r ∈ Icc a b) :
      let m := riemannianVolumeMeasure II M (S.family.metric r)
      IsFiniteMeasure m ∧ m.real univ ≤ max V 0 :=
    ⟨(hV r h).1, (hV r h).2.1.trans (le_max_left _ _)⟩
  have hf := hu.1.mono (prod_mono ho (Subset.rfl (s := (univ : Set M))))
  have he := fun r (h : r ∈ Ioo a b) => hu.2 r (ho h)
  have hA := ambient_action S hS hab (hsub.trans hG.1) hk (le_max_right V 0) hb
    hR (fun r h => hm r (Ioo_subset_Icc_self h)) (native_log_sublevels S a b hL) u
    (hu.1.continuousOn.mono (prod_mono hsub Subset.rfl)) hf
    (fun r h => hB r (ho h)) he
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo a b
      regular_subset := hr.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
  let S' := S.timeRestrict D'
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
  have hi : Ioc a t ⊆ Ioo a b := fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩
  have hbb (r) (h : r ∈ Ioo a b) (x : M) : u r x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB r (ho h) x) 2
  refine ⟨K, hk, fun r h x => ⟨hR r (hi h) x, ?_⟩⟩
  refine (native_gradient_of_hermitian_action S' hS' a t (B ^ 2) ha.2 (sq_nonneg _) hi
    (fun y => (ComplexManifold.canonicalRealTangentJ y).toLinearMap)
    (fun y => ComplexManifold.canonicalRealTangentJ_sq y)
    (fun r' h' => (hL.1 r' h').1) u hbb hf he ?_).1 r h x
  intro y hy z hz
  have hy' := hi hy
  obtain ⟨L, hl⟩ := (hG.2 z y (ha.1.trans hz.1) hz.2 (hy'.2.trans hd)).2.2.1
  have hp (w : ℝ) (hw : w ∈ Icc 0 (y - z)) : z + w ∈ Ioo a b :=
    ⟨hz.1.trans_le (le_add_of_nonneg_right hw.1), by linarith only [hw.2, hy'.2]⟩
  exact ⟨(hA y hy' z hz).1, K, max V 0, L, hk,
    fun w hw => hm _ (Ioo_subset_Icc_self (hp w hw)), hl, fun w hw => hR _ (hp w hw)⟩

/-- The proper-time reverse Poincaré estimate before row construction. -/
theorem native_log_variance {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) :
    nativeLogVarianceContract S := by
  intro hS s d hG u v hu hv hj B hb hB t ht
  refine native_interior_variance S hS s d hG.1 u v hu hv hj t ht ?_
  intro a ha
  obtain ⟨b, htb, hd⟩ := exists_between ht.2
  obtain ⟨K, hk, h⟩ := interior_coarse S hS hG hu hb hB ha ⟨ht.1, htb⟩ hd
  exact ⟨K, B ^ 2, hk, (hG.2 a t ha.1 ha.2 ht.2).2.1, h⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_log_variance))

end DifferentialGeometry.PDE.RicciFlow
end
