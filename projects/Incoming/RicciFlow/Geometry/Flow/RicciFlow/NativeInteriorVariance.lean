/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
import RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison

/-! # Reverse variance from interior heat comparison -/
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

/-- Smooth scalar heat only on the indicated open time interval.
Values at the source and beyond the interval are unused. -/
def nativeInteriorHeat {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s d : ℝ) (u : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => u p.1 p.2) (Ioo s d ×ˢ (univ : Set M)) ∧
  ∀ t ∈ Ioo s d, ∀ x,
    HasDerivAt (fun r => u r x) (ΔG (S.family.metric t) (u t) x) t

/-- Given the coarse interior bound and the initial sign at every restart,
compare with heat of the square and recover the original elapsed time. -/
def nativeInteriorVarianceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s d : ℝ, Ioo s d ⊆ D.regular →
    ∀ u v, nativeInteriorHeat S s d u → nativeInteriorHeat S s d v →
    (∀ r ∈ Ioo s d, ∀ x, u r x ^ 2 ≤ v r x) →
    ∀ t ∈ Ioo s d,
      (∀ a ∈ Ioo s t, ∃ K B : ℝ, 0 ≤ K ∧ slabLogLaplacian S a (t - a) ∧
        ∀ r ∈ Ioc a t, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x ∧
          2 * (r - a) * normGradSqFun (S.family.metric r) (u r) x + u r x ^ 2 ≤ B) →
      ∀ x, 2 * (t - s) * normGradSqFun (S.family.metric t) (u t) x ≤ v t x - u t x ^ 2

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem
open private heat_quantities laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private def varianceField (g : SmoothRiemannianMetric I M) (u v : Sc) (b : ℝ) : Sc :=
  let Q : Sc := ⟨_, normGradSqFun_contMDiff g u.contMDiff⟩
  u * u + b • Q + (-1 : ℝ) • v

omit [T2Space M] [SigmaCompactSpace M] in
private lemma variance_value (g : SmoothRiemannianMetric I M) (u v : Sc) (b : ℝ) (x : M) :
    varianceField g u v b x = u x ^ 2 + b * normGradSqFun g u x - v x := by
  change u x * u x + b * normGradSqFun g u x + -1 * v x = _
  ring

omit [SigmaCompactSpace M] in
private lemma variance_subsolution (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (u v : ℝ → Sc)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun r => u r x)
      (ΔG (S.family.metric t) (u t) x) t)
    (hv : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun r => v r x)
      (ΔG (S.family.metric t) (v t) x) t)
    {a r : ℝ} (hr : r ∈ D.regular) (ha : a < r) (x : M) :
    let g := S.family.metric
    let V := fun t => varianceField (g t) (u t) (v t) (2 * (t - a))
    deriv (fun t => V t x) r ≤ ΔG (g r) (V r) x := by
  intro g V
  let Q : ℝ → Sc := fun t => ⟨_, normGradSqFun_contMDiff (g t) (u t).contMDiff⟩
  let A := frobeniusSqGradVector (g r) (fun y => gradFun (g r) (u r) y) x
  have hn : 0 ≤ A :=
    Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg (g r) x _
  have hq : HasDerivAt (fun t => Q t x) (ΔG (g r) (Q r) x - 2 * A) r :=
    (heat_quantities S hS u hu hd r hr x).1
  have hz := (((hd r hr x).mul (hd r hr x)).add
    ((((hasDerivAt_id' r).sub_const a).const_mul 2).mul hq)).add ((hv r hr x).const_mul (-1))
  change deriv (fun t => u t x * u t x + 2 * (t - a) * Q t x + -1 * v t x) r ≤
    ΔG (g r) (u r * u r + (2 * (r - a)) • Q r + (-1 : ℝ) • v r) x
  erw [hz.deriv]
  rw [Δ_g_add, Δ_g_add, laplace_scale, laplace_scale, scalar_square]
  have he : Q r x = (g r).inner x (gradFun (g r) (u r) x) (gradFun (g r) (u r) x) := rfl
  rw [he]
  dsimp only [g]
  linarith only [mul_nonneg (sub_nonneg.mpr ha.le) hn]

private lemma variance_restart (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s d : ℝ} (hr : Ioo s d ⊆ D.regular)
    {u v : ℝ → Sc} (hu : nativeInteriorHeat S s d u) (hv : nativeInteriorHeat S s d v)
    (hj : ∀ r ∈ Ioo s d, ∀ x, u r x ^ 2 ≤ v r x)
    {a t K B : ℝ} (ht : t ∈ Ioo s d) (ha : a ∈ Ioo s t) (hk : 0 ≤ K)
    (hl : slabLogLaplacian S a (t - a))
    (hc : ∀ r ∈ Ioc a t, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x ∧
      2 * (r - a) * normGradSqFun (S.family.metric r) (u r) x + u r x ^ 2 ≤ B) (x : M) :
    2 * (t - a) * normGradSqFun (S.family.metric t) (u t) x ≤ v t x - u t x ^ 2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo s d
      regular_subset := hr.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
  let g := S.family.metric
  let V := fun r => varianceField (g r) (u r) (v r) (2 * (r - a))
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normGradSqFun (g p.1) (u p.1) p.2) (Ioo s d ×ˢ (univ : Set M)) :=
    gradSq_joint S.family.metric isOpen_Ioo
      (fun α i j => hS'.smoothMetric.chartGramMatrix_contDiffOn
        (G := S'.family) Subset.rfl α i j) (fun r y => u r y) hu.1
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s d ×ˢ (univ : Set M)) :=
    ((hu.1.mul hu.1).add ((contMDiffOn_const.mul
      (contMDiff_fst.contMDiffOn.sub (contMDiffOn_const (c := a)))).mul hq)).add
      ((contMDiffOn_const (c := (-1 : ℝ))).mul hv.1)
  have hsub : Icc a t ⊆ Ioo s d := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt ht.2⟩
  have hoc := Ioc_subset_Icc_self.trans hsub
  have hh : V t x ≤ 0 := by
    refine native_bounded_comparison S hS a t K B (Ioo s d) ha.2
      (hr (hsub (left_mem_Icc.mpr ha.2.le))) hk isOpen_Ioo hr hoc hl
      (fun r h y => (hc r h y).1) V (hs.continuousOn.mono (prod_mono hsub Subset.rfl))
      hs ?_ ?_ ?_ x
    · intro y
      rw [show V a y = _ from variance_value (g a) (u a) (v a) (2 * (a - a)) y]
      simpa only [sub_self, mul_zero, zero_mul, add_zero, sub_nonpos] using
        hj a (hsub (left_mem_Icc.mpr ha.2.le)) y
    · intro r h y
      unfold V
      rw [variance_value]
      linarith only [(hc r h y).2, (sq_nonneg _).trans (hj r (hoc h) y)]
    intro r h y
    exact variance_subsolution S' hS' u v hu.1 hu.2 hv.2 (hoc h) h.1 y
  unfold V at hh
  rw [variance_value] at hh
  linarith only [hh]

/-- Only the numerical coefficient varies in the limit as the restart
decreases to the original source time. -/
theorem native_interior_variance (S : SolutionOn (I := I) (M := M) D) :
    nativeInteriorVarianceContract S := by
  intro hS s d hr u v hu hv hj t ht hc x
  let A := {a : ℝ | 2 * (t - a) * normGradSqFun (S.family.metric t) (u t) x ≤
    v t x - u t x ^ 2}
  have ha : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hm : Ioo s t ⊆ A := by
    intro a h
    obtain ⟨K, B, hk, hl, hq⟩ := hc a h
    exact variance_restart S hS hr hu hv hj ht h hk hl hq x
  change s ∈ A
  apply closure_minimal hm ha
  rw [closure_Ioo ht.1.ne]
  exact left_mem_Icc.mpr ht.1.le

end DifferentialGeometry.PDE.RicciFlow
end
