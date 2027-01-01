/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedEllipticity
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Global directional contact on the compact complex manifold -/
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
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

open FCapacityCanonicalApproximation

open ComplexManifold

/-- A global maximum in the nonzero real directions, with
the original complex structure applied in the second slot. -/
def nativeDirectionalContact (θ Ω : DifferentialForm II M 2) (P : ℝ) (u : M → ℝ)
    (x : M) (v : TangentSpace II x) : Prop :=
  v ≠ 0 ∧ ∀ (y : M) (w : TangentSpace II y), w ≠ 0 →
    Real.exp (-P * u y) * (θ y ![w, JJ y w] / Ω y ![w, JJ y w]) ≤
    Real.exp (-P * u x) * (θ x ![v, JJ x v] / Ω x ![v, JJ x v])

/-- A finite cover by closed chart cores suffices for attainment
over every direction on the original manifold. -/
def nativeDirectionalMaximumContract : Prop :=
  ∀ (θ Ω : DifferentialForm II M 2) (P : ℝ) (u : M → ℝ), Continuous u →
    (∀ y, PosAt Ω y) → ∃ x v, nativeDirectionalContact θ Ω P u x v

open IsManifold

omit [FiniteDimensional ℂ E] in
private theorem dir_eval (x : M) (z : E) (hz : z ∈ (chartAt E x).target)
    (v : E) (η : DifferentialForm II M 2) :
    let c := chartAt E x
    let w := mfderiv II II c.symm z v
    η (c.symm z) ![w, JJ (c.symm z) w] =
      DifferentialForm.chartPullback c η z ![v, Complex.I • v] := by
  intro c w
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  have hj : JJ (c.symm z) w = mfderiv II II c.symm z (Complex.I • v) :=
    PotentialCurrent.canonicalJ_mfderiv_symm hc hz v
  rw [hj]
  change _ = η (c.symm z) (fun i => mfderiv II II c.symm z (![v, Complex.I • v] i))
  apply congrArg (η (c.symm z))
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℂ E] in
private theorem dir_continuous (x : M) (η : DifferentialForm II M 2) (p : E × E)
    (hz : p.1 ∈ (chartAt E x).target) :
    ContinuousAt (fun q : E × E =>
      DifferentialForm.chartPullback (chartAt E x) η q.1 ![q.2, Complex.I • q.2]) p := by
  let c := chartAt E x
  have hc : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have h₁ : ContinuousAt (fun q : E × E => DifferentialForm.chartPullback c η q.1) p :=
    ((DifferentialForm.contDiffOn_chartPullback c
      (contMDiffOn_symm_of_mem_maximalAtlas hc) η).continuousOn.continuousAt
        (c.open_target.mem_nhds hz)).comp continuous_fst.continuousAt
  have h₂ : Continuous (fun q : E × E => ![q.2, Complex.I • q.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_const.smul continuous_snd
  exact h₁.eval h₂.continuousAt

omit [FiniteDimensional ℂ E] in
private theorem dir_scale (y : M) (v : TangentSpace II y) (η : DifferentialForm II M 2)
    (t : ℝ) : η y ![t • v, JJ y (t • v)] = t ^ 2 * η y ![v, JJ y v] := by
  have he : ![t • v, JJ y (t • v)] = fun i => t • ![v, JJ y v] i := by
    rw [map_smul]
    funext i
    fin_cases i <;> rfl
  rw [he, (η y).map_smul_univ (fun _ => t)]
  simp [sq]

omit [FiniteDimensional ℂ E] in
private theorem dir_lift (x : M) (z : E) (hz : z ∈ (chartAt E x).target)
    (v : E) (hv : v ≠ 0) : mfderiv II II (chartAt E x).symm z v ≠ 0 := by
  have hc : (chartAt E x).MDifferentiable II II := mdifferentiable_chart x
  let T : E ≃ₗ[ℝ] E := (hc.symm.mfderiv hz).toLinearEquiv
  exact (map_ne_zero_iff T T.injective).mpr hv

omit [FiniteDimensional ℂ E] in
private theorem dir_unit (x : M) (z : E) (hz : z ∈ (chartAt E x).target)
    (w : TangentSpace II ((chartAt E x).symm z)) (hw : w ≠ 0) :
    ∃ v ∈ Metric.sphere (0 : E) 1, ∃ t : ℝ, t ≠ 0 ∧
      mfderiv II II (chartAt E x).symm z v = t • w := by
  have hc : (chartAt E x).MDifferentiable II II := mdifferentiable_chart x
  let T : E ≃ₗ[ℝ] E := (hc.symm.mfderiv hz).toLinearEquiv
  obtain ⟨u, hu⟩ := T.surjective (w : E)
  have hn : u ≠ 0 := fun h => hw (hu.symm.trans ((congrArg T h).trans (map_zero T)))
  refine ⟨‖u‖⁻¹ • u, ?_, ‖u‖⁻¹, inv_ne_zero (norm_ne_zero_iff.mpr hn), ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hn
  · change T (‖u‖⁻¹ • u) = ‖u‖⁻¹ • (w : E)
    rw [map_smul, hu]
    rfl

private theorem dir_compact_image (x : M) (θ Ω : DifferentialForm II M 2)
    (P : ℝ) (u : M → ℝ) (hu : Continuous u) (ho : ∀ y, PosAt Ω y)
    (K : Set E) (hk : IsCompact K) (hs : K ⊆ (chartAt E x).target) :
    let c := chartAt E x
    let R := fun (y : M) (w : TangentSpace II y) =>
      Real.exp (-P * u y) * (θ y ![w, JJ y w] / Ω y ![w, JJ y w])
    IsCompact ((fun p : E × E => R (c.symm p.1) (mfderiv II II c.symm p.1 p.2)) ''
      (K ×ˢ Metric.sphere (0 : E) 1)) := by
  intro c R
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  apply (hk.prod (isCompact_sphere (0 : E) 1)).image_of_continuousOn
  intro p hp
  have hz := hs hp.1
  have hv : p.2 ≠ 0 := by
    have he := hp.2
    rw [Metric.mem_sphere, dist_zero_right] at he
    exact norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let Q := fun (η : DifferentialForm II M 2) (b : E × E) =>
    DifferentialForm.chartPullback c η b.1 ![b.2, Complex.I • b.2]
  have hq : Q Ω p ≠ 0 := by
    unfold Q
    rw [← dir_eval x p.1 hz p.2 Ω]
    exact (ho _ _ (dir_lift x p.1 hz p.2 hv)).ne'
  have h₁ : ContinuousAt (fun b : E × E => u (c.symm b.1)) p :=
    hu.continuousAt.comp ((c.continuousAt_symm hz).comp continuous_fst.continuousAt)
  have h₂ : ContinuousAt (fun b : E × E =>
      Real.exp (-P * u (c.symm b.1)) * (Q θ b / Q Ω b)) p :=
    (continuousAt_const.mul h₁).rexp.mul
      ((dir_continuous x θ p hz).div (dir_continuous x Ω p hz) hq)
  apply h₂.continuousWithinAt.congr
  · intro b hb
    dsimp only [Q, R]
    rw [dir_eval x b.1 (hs hb.1) b.2 θ, dir_eval x b.1 (hs hb.1) b.2 Ω]
  · dsimp only [Q, R]
    rw [dir_eval x p.1 hz p.2 θ, dir_eval x p.1 hz p.2 Ω]

variable [Nontrivial E] [CompactSpace M] [Nonempty M]

/-- Every global value is attained over a compact chart core and a
unit vector. Conversely every value there is a genuine tangent value. -/
theorem native_directional_maximum : nativeDirectionalMaximumContract (E := E) (M := M) := by
  intro θ Ω P u hu ho
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨N, x, r, hr, hc⟩ := native_ball_atlas E M
  let c := fun i => chartAt E (x i)
  let K := fun i => Metric.closedBall (c i (x i)) (r i)
  have hs (i) : K i ⊆ (c i).target :=
    (Metric.closedBall_subset_closedBall (show r i ≤ 3 * r i by linarith [(hr i).1])).trans
      (hr i).2
  let R := fun (y : M) (w : TangentSpace II y) =>
    Real.exp (-P * u y) * (θ y ![w, JJ y w] / Ω y ![w, JJ y w])
  let F := fun i (p : E × E) =>
    R ((c i).symm p.1) (mfderiv II II (c i).symm p.1 p.2)
  let V := ⋃ i, F i '' (K i ×ˢ Metric.sphere (0 : E) 1)
  have hv : IsCompact V := isCompact_iUnion fun i =>
    dir_compact_image (x i) θ Ω P u hu ho (K i) (isCompact_closedBall _ _) (hs i)
  have hm (y : M) (w : TangentSpace II y) (hw : w ≠ 0) : R y w ∈ V := by
    obtain ⟨i, z, hz, he⟩ := hc y
    subst y
    have hk : z ∈ K i := Metric.ball_subset_closedBall hz
    obtain ⟨v, h₁, t, ht, h₂⟩ := dir_unit (x i) z (hs i hk) w hw
    apply mem_iUnion.mpr
    refine ⟨i, (z, v), ⟨hk, h₁⟩, ?_⟩
    change R ((c i).symm z) (mfderiv II II (c i).symm z v) = _
    rw [h₂]
    unfold R
    rw [dir_scale _ w θ t, dir_scale _ w Ω t, mul_div_mul_left _ _ (pow_ne_zero _ ht)]
  obtain ⟨y⟩ := ‹Nonempty M›
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  obtain ⟨a, ha, hmax⟩ := hv.exists_isGreatest ⟨_, hm y (w : TangentSpace II y) hw⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨p, hp, rfl⟩ := hi
  have hn : p.2 ≠ 0 := by
    have h := hp.2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  exact ⟨(c i).symm p.1, _, dir_lift (x i) p.1 (hs i hp.1) p.2 hn,
    fun b v hv => hmax (hm b v hv)⟩

end DifferentialGeometry.PDE.RicciFlow
end
