/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeCompactCoreLaplacian
import RicciFlow.Analysis.Sobolev.ScalarRelativeTwoTimeTraceDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The native relative scalar heat generator

The original relative energy form identifies the generator domain of the already
constructed physical scalar L² semigroup. Form-domain data remain in that domain
along the same orbit, with its strong derivative and Duhamel formula. The named
time-H¹ realization is the unique finite-energy weak path with the given initial
datum, and smooth compact supported scalars have the positive physical Laplacian
as their heat derivative in both native H¹ and physical L² norms.
-/
noncomputable section

section

open Set MeasureTheory Filter
open scoped Topology NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace CanonicalHeatProofEngine

private theorem exp_orbit_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (B : V →L[ℝ] V) (x : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • B) x)
      (NormedSpace.exp ((-t) • B) (-(B x))) t := by
  let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  have hd := (hasDerivAt_exp_smul_const (-B) t).clm_apply (hasDerivAt_const t x)
  simpa only [smul_neg, neg_smul, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    neg_apply, map_zero, add_zero] using hd

private theorem uniform_orbit_input {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {l : Filter ι} (S : ι → ℝ → V →L[ℝ] V)
    (W : NNReal → V →L[ℝ] V)
    (hbound : ∀ r (t : NNReal), ‖S r (t : ℝ)‖ ≤ 1)
    (hconv : ∀ (x : V) (T : NNReal), TendstoUniformlyOn
      (fun r (t : NNReal) => S r t x) (fun t => W t x) l (Iic T))
    (y : ι → V) (h : V) (hy : Tendsto y l (𝓝 h)) (T : NNReal) :
    TendstoUniformlyOn (fun r (t : ℝ) => S r t (y r))
      (fun t => W (Real.toNNReal t) h) l (Icc (0 : ℝ) (T : ℝ)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hc := Metric.tendstoUniformlyOn_iff.mp (hconv h T) (ε / 2) (by positivity)
  have hn := hy.eventually (Metric.ball_mem_nhds h (by positivity : 0 < ε / 2))
  filter_upwards [hc, hn] with r hr hn
  intro t ht
  have hcoe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.1
  have ht' : Real.toNNReal t ∈ Iic T := by
    change Real.toNNReal t ≤ T
    simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ht.2
  have hmid := hr (Real.toNNReal t) ht'
  simp only [hcoe] at hmid
  have hnorm : ‖S r t‖ ≤ 1 := by simpa only [hcoe] using hbound r (Real.toNNReal t)
  have hd : dist (S r t (y r)) (S r t h) ≤ dist (y r) h := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    calc
      ‖S r t (y r - h)‖ ≤ ‖S r t‖ * ‖y r - h‖ := (S r t).le_opNorm _
      _ ≤ 1 * ‖y r - h‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖y r - h‖ := one_mul _
  have hnear : dist (S r t h) (S r t (y r)) < ε / 2 := by
    rw [dist_comm]
    exact hd.trans_lt hn
  exact (dist_triangle _ (S r t h) _).trans_lt (by linarith)

private theorem orbit_duhamel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {ι : Type*} {l : Filter ι} [NeBot l] [l.IsCountablyGenerated]
    (S : ι → ℝ → V →L[ℝ] V) (W : NNReal → V →L[ℝ] V)
    (hbound : ∀ r (t : NNReal), ‖S r (t : ℝ)‖ ≤ 1)
    (hconv : ∀ (x : V) (T : NNReal), TendstoUniformlyOn
      (fun r (t : NNReal) => S r t x) (fun t => W t x) l (Iic T))
    (hSc : ∀ r (x : V), Continuous (fun t : ℝ => S r t x))
    (hWc : ∀ x : V, Continuous (fun t : NNReal => W t x))
    (x : V) (y : ι → V) (h : V) (hy : Tendsto y l (𝓝 h))
    (hzero : ∀ r, S r 0 x = x)
    (hderiv : ∀ r (t : ℝ), HasDerivAt (fun s => S r s x) (S r t (y r)) t)
    (T : NNReal) :
    IntervalIntegrable (fun s : ℝ => W (Real.toNNReal s) h) volume 0 (T : ℝ) ∧
      W T x = x + ∫ s in (0 : ℝ)..(T : ℝ), W (Real.toNNReal s) h := by
  have hc : Continuous (fun s : ℝ => W (Real.toNNReal s) h) :=
    (hWc h).comp continuous_real_toNNReal
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  have hu := uniform_orbit_input S W hbound hconv y h hy T
  have hu' : TendstoUniformlyOn (fun r (t : ℝ) => S r t (y r))
      (fun t => W (Real.toNNReal t) h) l (uIcc (0 : ℝ) (T : ℝ)) := by
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.property)]
    exact hu
  have hi := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := volume) (Eventually.of_forall fun r => (hSc r (y r)).continuousOn) hu'
  have hpre (r : ι) : S r (T : ℝ) x = x + ∫ s in (0 : ℝ)..(T : ℝ), S r s (y r) := by
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv r s) ((hSc r (y r)).intervalIntegrable 0 (T : ℝ))
    rw [hzero r] at hf
    rw [hf]
    abel
  have hp := (hconv x T).tendsto_at (show T ∈ Iic T from by simp)
  apply tendsto_nhds_unique hp
  have hh : Tendsto (fun r => x + ∫ s in (0 : ℝ)..(T : ℝ), S r s (y r)) l
      (𝓝 (x + ∫ s in (0 : ℝ)..(T : ℝ), W (Real.toNNReal s) h)) :=
    tendsto_const_nhds.add hi
  exact hh.congr' (Eventually.of_forall fun r => (hpre r).symm)

private theorem deriv_of_duhamel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (u v : ℝ → V) (x : V) (hv : Continuous v)
    (heq : ∀ t : ℝ, 0 ≤ t → u t = x + ∫ s in (0 : ℝ)..t, v s) :
    HasDerivWithinAt u (v 0) (Ici 0) 0 ∧
      ∀ t : ℝ, 0 < t → HasDerivAt u (v t) t := by
  have hd (t : ℝ) : HasDerivAt (fun r => x + ∫ s in (0 : ℝ)..r, v s) (v t) t :=
    (hv.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x
  refine ⟨(hd 0).hasDerivWithinAt.congr_of_mem
    (fun t ht => heq t ht) (by simp), ?_⟩
  intro t ht
  apply (hd t).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact heq s hs.le


open Bundle Manifold
open scoped Manifold ContDiff ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem resolvent_form (g : SmoothRiemannianMetric I M) (D : Set M)
    (k : scalarRelativeL2Domain g D) (b : scalarRelativeFormDomain g D) :
    scalarMinimalEnergy g (scalarRelativeVariationalSolution g D 1 zero_lt_one
      (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))) b =
      ⟪k - scalarRelativeImageResolvent g D 1 zero_lt_one k,
        scalarRelativeToL2 g D b⟫_ℝ := by
  have hs := scalarRelativeVariationalSolution_spec g D 1 zero_lt_one
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) b
  change scalarMinimalEnergy g (scalarRelativeVariationalSolution g D 1 zero_lt_one
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))) b +
      1 * ⟪scalarRelativeImageResolvent g D 1 zero_lt_one k,
        scalarRelativeToL2 g D b⟫_ℝ = ⟪k, scalarRelativeToL2 g D b⟫_ℝ at hs
  rw [inner_sub_left]
  linarith

private theorem resolvent_positive (g : SmoothRiemannianMetric I M) (D : Set M)
    (k : scalarRelativeL2Domain g D) :
    0 ≤ ⟪k - scalarRelativeImageResolvent g D 1 zero_lt_one k,
      scalarRelativeImageResolvent g D 1 zero_lt_one k⟫_ℝ := by
  have hnon : 0 ≤ scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D 1 zero_lt_one
        (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)))
      (scalarRelativeVariationalSolution g D 1 zero_lt_one
        (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))) :=
    scalarMinimalEnergy_nonneg g _
  rw [resolvent_form g D k
    (scalarRelativeVariationalSolution g D 1 zero_lt_one
      (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)))] at hnon
  simpa only [scalarRelativeImageResolvent, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using hnon

private theorem resolvent_bounded_commute (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) (t : NNReal) :
    (scalarRelativeImageResolvent g D 1 zero_lt_one).comp
      (scalarRelativeL2BoundedEvolution g D r hr t) =
    (scalarRelativeL2BoundedEvolution g D r hr t).comp
      (scalarRelativeImageResolvent g D 1 zero_lt_one) := by
  let K := scalarRelativeL2Domain g D
  let R := scalarRelativeImageResolvent g D 1 zero_lt_one
  let Rr := scalarRelativeImageResolvent g D r hr
  let B : K →L[ℝ] K := r • (ContinuousLinearMap.id ℝ K - r • Rr)
  let : NormedAlgebra ℚ (K →L[ℝ] K) := .restrictScalars ℚ ℝ _
  have hb : Commute R B := by
    change R.comp B = B.comp R
    apply ContinuousLinearMap.ext
    intro x
    have hh := congrArg (fun A : K →L[ℝ] K => A x)
      (scalarRelativeImageResolvent_commute g D 1 r zero_lt_one hr)
    change R (Rr x) = Rr (R x) at hh
    simp only [B, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_smul, map_sub]
    rw [hh]
  have he := (hb.smul_right (-(t : ℝ))).exp_right
  change R.comp (NormedSpace.exp ((-(t : ℝ)) • B)) =
    (NormedSpace.exp ((-(t : ℝ)) • B)).comp R at he
  exact he

private theorem resolvent_evolution_commute (g : SmoothRiemannianMetric I M) (D : Set M)
    (t : NNReal) (f : scalarRelativeL2Domain g D) :
    scalarRelativeImageResolvent g D 1 zero_lt_one (scalarRelativeL2Evolution g D t f) =
      scalarRelativeL2Evolution g D t (scalarRelativeImageResolvent g D 1 zero_lt_one f) := by
  let R := scalarRelativeImageResolvent g D 1 zero_lt_one
  have hleft := R.continuous.tendsto (scalarRelativeL2Evolution g D t f) |>.comp
    ((tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g D f t).tendsto_at
      (show t ∈ Set.Iic t from by simp))
  have hright := (tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g D (R f) t).tendsto_at
    (show t ∈ Set.Iic t from by simp)
  apply tendsto_nhds_unique hleft
  convert hright using 1
  funext r
  exact congrArg (fun A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D => A f)
    (resolvent_bounded_commute g D r r.property t)

end CanonicalHeatProofEngine
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

end

section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open CanonicalHeatProofEngine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem domain_solution (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) (h : scalarRelativeL2Domain g D)
    (ha : ∀ b : scalarRelativeFormDomain g D,
      scalarMinimalEnergy g a b = -⟪h, scalarRelativeToL2 g D b⟫_ℝ)
    (r : ℝ) (hr : 0 < r) :
    scalarRelativeVariationalSolution g D r hr
      (r • (scalarRelativeToL2 g D a : Lp ℝ 2 (riemannianVolumeMeasure I M g)) - h) = a := by
  symm
  apply (scalarRelativeVariationalSolution_eq_iff g D r hr _ a).mpr
  intro b
  change scalarMinimalEnergy g a b + r *
    ⟪scalarRelativeToL2 g D a, scalarRelativeToL2 g D b⟫_ℝ =
      ⟪r • scalarRelativeToL2 g D a - h, scalarRelativeToL2 g D b⟫_ℝ
  rw [ha b, inner_sub_left, real_inner_smul_left]
  ring

private theorem image_generator_domain (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) (h : scalarRelativeL2Domain g D)
    (ha : ∀ b : scalarRelativeFormDomain g D,
      scalarMinimalEnergy g a b = -⟪h, scalarRelativeToL2 g D b⟫_ℝ)
    (r : ℝ) (hr : 0 < r) :
    -((r • (ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) -
      r • scalarRelativeImageResolvent g D r hr)) (scalarRelativeToL2 g D a)) =
        r • scalarRelativeImageResolvent g D r hr h := by
  let R := scalarRelativeImageResolvent g D r hr
  let f := scalarRelativeToL2 g D a
  have hs := congrArg (scalarRelativeToL2 g D) (domain_solution g D a h ha r hr)
  change R (r • f - h) = f at hs
  rw [map_sub, map_smul] at hs
  have hd : f - r • R f = -(R h) := by
    calc
      f - r • R f = (r • R f - R h) - r • R f :=
        congrArg (fun z => z - r • R f) hs.symm
      _ = -(R h) := by abel
  change -(r • (f - r • R f)) = r • R h
  rw [hd, smul_neg, neg_neg]

private theorem domain_duhamel (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) (h : scalarRelativeL2Domain g D)
    (ha : ∀ b : scalarRelativeFormDomain g D,
      scalarMinimalEnergy g a b = -⟪h, scalarRelativeToL2 g D b⟫_ℝ)
    (T : NNReal) :
    IntervalIntegrable (fun s : ℝ => scalarRelativeL2Evolution g D (Real.toNNReal s) h)
      volume 0 (T : ℝ) ∧
    scalarRelativeL2Evolution g D T (scalarRelativeToL2 g D a) =
      scalarRelativeToL2 g D a + ∫ s in (0 : ℝ)..(T : ℝ),
        scalarRelativeL2Evolution g D (Real.toNNReal s) h := by
  let K := scalarRelativeL2Domain g D
  let : NormedAlgebra ℚ (K →L[ℝ] K) := .restrictScalars ℚ ℝ _
  let B : Set.Ioi (0 : ℝ) → K →L[ℝ] K := fun r =>
    (r : ℝ) • (ContinuousLinearMap.id ℝ K -
      (r : ℝ) • scalarRelativeImageResolvent g D r r.property)
  let S : Set.Ioi (0 : ℝ) → ℝ → K →L[ℝ] K := fun r t =>
    NormedSpace.exp ((-t) • B r)
  let y : Set.Ioi (0 : ℝ) → K := fun r =>
    (r : ℝ) • scalarRelativeImageResolvent g D r r.property h
  have hy : Tendsto y atTop (𝓝 h) := tendsto_smul_scalarRelativeImageResolvent g D h
  have hb (r : Set.Ioi (0 : ℝ)) (t : NNReal) : ‖S r (t : ℝ)‖ ≤ 1 :=
    norm_scalarRelativeL2BoundedEvolution_le g D r r.property t
  have hu (x : K) (U : NNReal) : TendstoUniformlyOn
      (fun r (t : NNReal) => S r t x) (fun t => scalarRelativeL2Evolution g D t x)
      atTop (Iic U) := tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g D x U
  have hc (r : Set.Ioi (0 : ℝ)) (x : K) : Continuous (fun t : ℝ => S r t x) := by
    exact continuous_iff_continuousAt.mpr fun t => (exp_orbit_deriv (B r) x t).continuousAt
  have hz (r : Set.Ioi (0 : ℝ)) : S r 0 (scalarRelativeToL2 g D a) =
      scalarRelativeToL2 g D a := by
    simp only [S, neg_zero, zero_smul, NormedSpace.exp_zero]
    rfl
  have hd (r : Set.Ioi (0 : ℝ)) (t : ℝ) :
      HasDerivAt (fun s => S r s (scalarRelativeToL2 g D a)) (S r t (y r)) t := by
    have ht := exp_orbit_deriv (B r) (scalarRelativeToL2 g D a) t
    change HasDerivAt (fun s => S r s (scalarRelativeToL2 g D a))
      (S r t (-(B r (scalarRelativeToL2 g D a)))) t at ht
    have he : -(B r (scalarRelativeToL2 g D a)) = y r :=
      image_generator_domain g D a h ha r r.property
    rw [he] at ht
    exact ht
  exact orbit_duhamel S (scalarRelativeL2Evolution g D) hb hu hc
    (continuous_scalarRelativeL2Evolution g D) (scalarRelativeToL2 g D a) y h hy hz hd T

private theorem domain_derivatives (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) (h : scalarRelativeL2Domain g D)
    (ha : ∀ b : scalarRelativeFormDomain g D,
      scalarMinimalEnergy g a b = -⟪h, scalarRelativeToL2 g D b⟫_ℝ) :
    HasDerivWithinAt (fun t : ℝ => scalarRelativeL2Evolution g D (Real.toNNReal t)
      (scalarRelativeToL2 g D a)) h (Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => scalarRelativeL2Evolution g D
      (Real.toNNReal s) (scalarRelativeToL2 g D a))
      (scalarRelativeL2Evolution g D (Real.toNNReal t) h) t := by
  have heq (t : ℝ) (ht : 0 ≤ t) :
      scalarRelativeL2Evolution g D (Real.toNNReal t) (scalarRelativeToL2 g D a) =
        scalarRelativeToL2 g D a + ∫ s in (0 : ℝ)..t,
          scalarRelativeL2Evolution g D (Real.toNNReal s) h := by
    simpa only [Real.coe_toNNReal t ht] using
      (domain_duhamel g D a h ha (Real.toNNReal t)).2
  have hd := deriv_of_duhamel
    (fun t => scalarRelativeL2Evolution g D (Real.toNNReal t) (scalarRelativeToL2 g D a))
    (fun t => scalarRelativeL2Evolution g D (Real.toNNReal t) h)
    (scalarRelativeToL2 g D a)
    ((continuous_scalarRelativeL2Evolution g D h).comp continuous_real_toNNReal) heq
  simpa only [Real.toNNReal_zero, scalarRelativeL2Evolution_zero,
    ContinuousLinearMap.id_apply] using hd

private theorem domain_invariant (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) (h : scalarRelativeL2Domain g D)
    (ha : ∀ b : scalarRelativeFormDomain g D,
      scalarMinimalEnergy g a b = -⟪h, scalarRelativeToL2 g D b⟫_ℝ) (t : NNReal) :
    scalarRelativeToL2 g D (scalarRelativeEvolution g D t a) =
      scalarRelativeL2Evolution g D t (scalarRelativeToL2 g D a) ∧
    ∀ b : scalarRelativeFormDomain g D,
      scalarMinimalEnergy g (scalarRelativeEvolution g D t a) b =
        -⟪scalarRelativeL2Evolution g D t h, scalarRelativeToL2 g D b⟫_ℝ := by
  let F := scalarRelativeToL2 g D
  let R := scalarRelativeImageResolvent g D 1 zero_lt_one
  let Z := scalarRelativeL2Evolution g D t
  have hFW : F (scalarRelativeEvolution g D t a) = Z (F a) :=
    (scalarRelativeL2Evolution_apply_scalarRelativeToL2 g D t a).symm
  have ha1 : a = scalarRelativeVariationalSolution g D 1 zero_lt_one
      ((F a - h : scalarRelativeL2Domain g D) : Lp ℝ 2 (riemannianVolumeMeasure I M g)) := by
    simpa only [one_smul, Submodule.coe_sub] using
      (domain_solution g D a h ha 1 zero_lt_one).symm
  have hFa := congrArg F ha1
  change F a = R (F a - h) at hFa
  have hF : F (scalarRelativeEvolution g D t a) = R (Z (F a - h)) := by
    calc
      F (scalarRelativeEvolution g D t a) = Z (F a) := hFW
      _ = Z (R (F a - h)) := congrArg Z hFa
      _ = R (Z (F a - h)) := (resolvent_evolution_commute g D t (F a - h)).symm
  have hA : scalarRelativeEvolution g D t a =
      scalarRelativeVariationalSolution g D 1 zero_lt_one
        ((Z (F a - h) : scalarRelativeL2Domain g D) :
          Lp ℝ 2 (riemannianVolumeMeasure I M g)) := by
    apply scalarRelativeToL2_injective g D
    exact hF
  refine ⟨hFW, ?_⟩
  intro b
  rw [hA, resolvent_form]
  have hR : R (Z (F a - h)) = Z (F a) := hF.symm.trans hFW
  have hv : Z (F a - h) - R (Z (F a - h)) = -(Z h) := by
    rw [hR, map_sub]
    abel
  rw [hv, inner_neg_left]

private theorem generator_domain_iff (g : SmoothRiemannianMetric I M) (D : Set M)
    (f h : scalarRelativeL2Domain g D) :
    HasDerivWithinAt (fun t : ℝ => scalarRelativeL2Evolution g D (Real.toNNReal t) f)
      h (Ici 0) 0 ↔
    ∃ a : scalarRelativeFormDomain g D, scalarRelativeToL2 g D a = f ∧
      ∀ b : scalarRelativeFormDomain g D,
        scalarMinimalEnergy g a b = -⟪h, scalarRelativeToL2 g D b⟫_ℝ := by
  constructor
  · intro hd
    let R := scalarRelativeImageResolvent g D 1 zero_lt_one
    let a := scalarRelativeVariationalSolution g D 1 zero_lt_one
      (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    have hf : ∀ b : scalarRelativeFormDomain g D,
        scalarMinimalEnergy g a b = -⟪R f - f, scalarRelativeToL2 g D b⟫_ℝ := by
      intro b
      change scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D 1 zero_lt_one
          (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))) b = _
      rw [resolvent_form]
      simp only [inner_sub_left]
      ring
    have hk := (domain_derivatives g D a (R f - f) hf).1
    change HasDerivWithinAt
      (fun t : ℝ => scalarRelativeL2Evolution g D (Real.toNNReal t) (R f))
      (R f - f) (Ici 0) 0 at hk
    have hc := R.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hd
    have hc' : HasDerivWithinAt
        (fun t : ℝ => scalarRelativeL2Evolution g D (Real.toNNReal t) (R f))
        (R h) (Ici 0) 0 := by
      convert hc using 1
      funext t
      exact (resolvent_evolution_commute g D (Real.toNNReal t) f).symm
    have hR : R h = R f - f :=
      (hc'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hk.derivWithin (uniqueDiffWithinAt_Ici 0))
    let b := scalarRelativeVariationalSolution g D 1 zero_lt_one
      ((f - h : scalarRelativeL2Domain g D) : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    have hRb : R (f - h) = f := by
      rw [map_sub, hR]
      abel
    have hFb : scalarRelativeToL2 g D b = f := hRb
    refine ⟨b, hFb, ?_⟩
    intro c
    change scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D 1 zero_lt_one
        ((f - h : scalarRelativeL2Domain g D) :
          Lp ℝ 2 (riemannianVolumeMeasure I M g))) c = _
    rw [resolvent_form]
    have hv : f - h - R (f - h) = -h := by rw [hRb]; abel
    rw [hv, inner_neg_left]
  · rintro ⟨a, hFa, ha⟩
    simpa only [hFa] using (domain_derivatives g D a h ha).1

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

end

section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open CanonicalHeatProofEngine

private theorem regularized_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (R : V →L[ℝ] V) (hinj : Function.Injective R)
    (hpos : ∀ x : V, 0 ≤ ⟪x - R x, R x⟫_ℝ)
    (T : NNReal) (d : ℝ → V) (hc : ContinuousOn d (Icc (0 : ℝ) T)) (h0 : d 0 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) T,
      R (d t) = ∫ s in (0 : ℝ)..t, R (d s) - d s) :
    ∀ t ∈ Icc (0 : ℝ) T, d t = 0 := by
  let p : ℝ → V := fun t => R (d t)
  have hp : ContinuousOn p (Icc (0 : ℝ) T) := R.continuous.comp_continuousOn hc
  have hv : ContinuousOn (fun s => p s - d s) (Icc (0 : ℝ) T) := hp.sub hc
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt p (p t - d t) t := by
    have hi : IntervalIntegrable (fun s => p s - d s) volume 0 t :=
      (hv.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hc' : ContinuousOn (fun s => p s - d s) (Ioo (0 : ℝ) T) :=
      hv.mono Ioo_subset_Icc_self
    have hd' := intervalIntegral.integral_hasDerivAt_right hi
      (hc'.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc'.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply hd'.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hd s hs
  have hq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun s => ⟪p s, p s⟫_ℝ)
        (⟪p t, p t - d t⟫_ℝ + ⟪p t - d t, p t⟫_ℝ) t :=
    HasDerivAt.inner ℝ (hder t ht) (hder t ht)
  have hs (t : ℝ) : ⟪p t, p t - d t⟫_ℝ + ⟪p t - d t, p t⟫_ℝ ≤ 0 := by
    have hh := hpos (d t)
    change 0 ≤ ⟪d t - p t, p t⟫_ℝ at hh
    rw [inner_sub_left] at hh
    have he : ⟪d t, p t⟫_ℝ = ⟪p t, d t⟫_ℝ := real_inner_comm _ _
    rw [he] at hh
    rw [inner_sub_left, inner_sub_right, real_inner_comm (p t) (d t)]
    linarith
  have hanti : AntitoneOn (fun s => ⟪p s, p s⟫_ℝ) (Icc (0 : ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hp.inner hp)
    · intro t ht
      have hh := hq t (by simpa only [interior_Icc] using ht)
      exact hh.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hq t (by simpa only [interior_Icc] using ht)).deriv]
      exact hs t
  intro t ht
  have hb := hanti (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl, T.property⟩) ht ht.1
  have hp0 : p 0 = 0 := by simp only [p, h0, map_zero]
  change ⟪p t, p t⟫_ℝ ≤ ⟪p 0, p 0⟫_ℝ at hb
  rw [hp0, inner_zero_left] at hb
  have hpz : p t = 0 := inner_self_eq_zero.mp
    (le_antisymm hb (by rw [real_inner_self_eq_norm_sq]; positivity))
  apply hinj
  simpa only [map_zero] using hpz

private theorem interval_inner_right {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {v : ℝ → V} {a b : ℝ}
    (hi : IntervalIntegrable v volume a b) (k : V) :
    ⟪∫ s in a..b, v s, k⟫_ℝ = ∫ s in a..b, ⟪v s, k⟫_ℝ := by
  have hh := (innerSL ℝ k).intervalIntegral_comp_comm hi
  change (∫ s in a..b, ⟪k, v s⟫_ℝ) = ⟪k, ∫ s in a..b, v s⟫_ℝ at hh
  calc
    _ = ⟪k, ∫ s in a..b, v s⟫_ℝ := real_inner_comm _ _
    _ = ∫ s in a..b, ⟪k, v s⟫_ℝ := hh.symm
    _ = _ := intervalIntegral.integral_congr (fun s _ => real_inner_comm _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem weak_resolvent_balance (g : SmoothRiemannianMetric I M) (D : Set M)
    (T : NNReal) (f : scalarRelativeL2Domain g D) (w : ℝ → scalarRelativeL2Domain g D)
    (U : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hc : ContinuousOn w (Icc (0 : ℝ) T))
    (hrep : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), scalarRelativeToL2 g D (U s) = w s)
    (hw : ∀ (b : scalarRelativeFormDomain g D) (t : NNReal), t ≤ T →
      IntervalIntegrable (fun s => scalarMinimalEnergy g (U s) b) volume 0 (t : ℝ) ∧
      ⟪w (t : ℝ), scalarRelativeToL2 g D b⟫_ℝ - ⟪f, scalarRelativeToL2 g D b⟫_ℝ =
        -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g (U s) b)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      scalarRelativeImageResolvent g D 1 zero_lt_one (w t) -
        scalarRelativeImageResolvent g D 1 zero_lt_one f =
      ∫ s in (0 : ℝ)..t, scalarRelativeImageResolvent g D 1 zero_lt_one (w s) - w s := by
  let R := scalarRelativeImageResolvent g D 1 zero_lt_one
  let A := scalarRelativeVariationalSolution g D 1 zero_lt_one
  intro t ht
  have hcont : ContinuousOn (fun s => R (w s) - w s) (Icc (0 : ℝ) T) :=
    (R.continuous.comp_continuousOn hc).sub hc
  have hi : IntervalIntegrable (fun s => R (w s) - w s) volume 0 t :=
    (hcont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  apply ext_inner_right ℝ
  intro k
  rw [interval_inner_right hi, inner_sub_left]
  have h := hw (A (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)))
    (Real.toNNReal t) (by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal t ht.1] using ht.2)
  simp only [Real.coe_toNNReal t ht.1] at h
  have he : (fun s => scalarMinimalEnergy g (U s)
      (A (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)))) =ᵐ[
        volume.restrict (uIoc (0 : ℝ) t)]
      (fun s => ⟪w s - R (w s), k⟫_ℝ) := by
    have hre : ∀ᵐ s ∂volume.restrict (uIoc (0 : ℝ) t),
        scalarRelativeToL2 g D (U s) = w s := by
      apply ae_restrict_of_ae_restrict_of_subset _ hrep
      rw [uIoc_of_le ht.1]
      exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    filter_upwards [hre] with s hs
    rw [scalarMinimalEnergy_symm, resolvent_form, hs, inner_sub_left,
      scalarRelativeImageResolvent_inner]
    change ⟪k, w s⟫_ℝ - ⟪k, R (w s)⟫_ℝ = ⟪w s - R (w s), k⟫_ℝ
    rw [inner_sub_left]
    congr 1 <;> exact real_inner_comm _ _
  have hh := h.2
  change ⟪w t, R k⟫_ℝ - ⟪f, R k⟫_ℝ = _ at hh
  rw [← scalarRelativeImageResolvent_inner, ← scalarRelativeImageResolvent_inner,
    intervalIntegral.integral_congr_ae_restrict he] at hh
  calc
    _ = -(∫ s in (0 : ℝ)..t, ⟪w s - R (w s), k⟫_ℝ) := hh
    _ = ∫ s in (0 : ℝ)..t, -⟪w s - R (w s), k⟫_ℝ :=
      intervalIntegral.integral_neg.symm
    _ = _ := intervalIntegral.integral_congr (fun s _ => by
      rw [inner_sub_left, inner_sub_left]; ring)

private theorem weak_path_unique (g : SmoothRiemannianMetric I M) (D : Set M)
    (T : NNReal) (f : scalarRelativeL2Domain g D) (w : ℝ → scalarRelativeL2Domain g D)
    (U : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hc : ContinuousOn w (Icc (0 : ℝ) T)) (h0 : w 0 = f)
    (hrep : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), scalarRelativeToL2 g D (U s) = w s)
    (hw : ∀ (b : scalarRelativeFormDomain g D) (t : NNReal), t ≤ T →
      IntervalIntegrable (fun s => scalarMinimalEnergy g (U s) b) volume 0 (t : ℝ) ∧
      ⟪w (t : ℝ), scalarRelativeToL2 g D b⟫_ℝ - ⟪f, scalarRelativeToL2 g D b⟫_ℝ =
        -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g (U s) b)) :
    (∀ t ∈ Icc (0 : ℝ) T, w t = scalarRelativeL2Evolution g D (Real.toNNReal t) f) ∧
      U = scalarRelativeTimeEvolution g D T f := by
  let R := scalarRelativeImageResolvent g D 1 zero_lt_one
  let z : ℝ → scalarRelativeL2Domain g D := fun t =>
    scalarRelativeL2Evolution g D (Real.toNNReal t) f
  have hz : Continuous z := (continuous_scalarRelativeL2Evolution g D f).comp
    continuous_real_toNNReal
  have hzb := weak_resolvent_balance g D T f z (scalarRelativeTimeEvolution g D T f)
    hz.continuousOn (scalarRelativeTimeEvolution_realizes g D T f)
    (fun b t ht => by
      simpa only [z, Real.toNNReal_coe] using
        scalarRelativeTimeEvolution_weak_identity_of_le g D T f b t ht)
  have hwb := weak_resolvent_balance g D T f w U hc hrep hw
  let d : ℝ → scalarRelativeL2Domain g D := fun t => w t - z t
  have hdc : ContinuousOn d (Icc (0 : ℝ) T) := hc.sub hz.continuousOn
  have hd0 : d 0 = 0 := by simp only [d, z, Real.toNNReal_zero,
    scalarRelativeL2Evolution_zero, ContinuousLinearMap.id_apply, h0, sub_self]
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      R (d t) = ∫ s in (0 : ℝ)..t, R (d s) - d s := by
    have hwi : IntervalIntegrable (fun s => R (w s) - w s) volume 0 t :=
      (((R.continuous.comp_continuousOn hc).sub hc).mono
        (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hzi : IntervalIntegrable (fun s => R (z s) - z s) volume 0 t :=
      ((R.continuous.comp hz).sub hz).intervalIntegrable _ _
    change R (w t - z t) = _
    rw [map_sub]
    calc
      _ = (R (w t) - R f) - (R (z t) - R f) := by abel
      _ = (∫ s in (0 : ℝ)..t, R (w s) - w s) -
          (∫ s in (0 : ℝ)..t, R (z s) - z s) :=
        congrArg₂ (fun a b => a - b) (hwb t ht) (hzb t ht)
      _ = ∫ s in (0 : ℝ)..t, (R (w s) - w s) - (R (z s) - z s) :=
        (intervalIntegral.integral_sub hwi hzi).symm
      _ = _ := intervalIntegral.integral_congr (fun s _ => by
        simp only [d, map_sub]; abel)
  have hd0all := regularized_zero R (scalarRelativeImageResolvent_injective g D 1 zero_lt_one)
    (resolvent_positive g D) T d hdc hd0 hd
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : w t = z t :=
    sub_eq_zero.mp (hd0all t ht)
  refine ⟨heq, scalarRelativeTimeEvolution_unique g D T f U ?_⟩
  filter_upwards [hrep, ae_restrict_mem measurableSet_Icc] with s hs ht
  exact hs.trans (heq s ht)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

end

section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open CanonicalHeatProofEngine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem native_duhamel (g : SmoothRiemannianMetric I M) (D : Set M)
    (a b : scalarRelativeFormDomain g D)
    (hb : Tendsto (fun r : Ioi (0 : ℝ) =>
      scalarRelativeBoundedGenerator g D r r.property a) atTop (𝓝 (-b))) (T : NNReal) :
    scalarRelativeEvolution g D T a = a + ∫ s in (0 : ℝ)..(T : ℝ),
      scalarRelativeEvolution g D (Real.toNNReal s) b := by
  let Q := scalarRelativeFormDomain g D
  let : NormedAlgebra ℚ (Q →L[ℝ] Q) := .restrictScalars ℚ ℝ _
  let B : Ioi (0 : ℝ) → Q →L[ℝ] Q := fun r => scalarRelativeBoundedGenerator g D r r.property
  let S : Ioi (0 : ℝ) → ℝ → Q →L[ℝ] Q := fun r t => NormedSpace.exp ((-t) • B r)
  let y : Ioi (0 : ℝ) → Q := fun r => -(B r a)
  have hy : Tendsto y atTop (𝓝 b) := by simpa only [neg_neg] using hb.neg
  have hbound (r : Ioi (0 : ℝ)) (t : NNReal) : ‖S r (t : ℝ)‖ ≤ 1 :=
    norm_scalarRelativeBoundedEvolution_le g D r r.property t t.property
  have hu (x : Q) (U : NNReal) : TendstoUniformlyOn
      (fun r (t : NNReal) => S r t x) (fun t => scalarRelativeEvolution g D t x)
      atTop (Iic U) := tendstoUniformlyOn_scalarRelativeBoundedEvolution g D x U
  have hc (r : Ioi (0 : ℝ)) (x : Q) : Continuous (fun t : ℝ => S r t x) :=
    continuous_iff_continuousAt.mpr fun t => (exp_orbit_deriv (B r) x t).continuousAt
  have hz (r : Ioi (0 : ℝ)) : S r 0 a = a := by
    simp only [S, neg_zero, zero_smul, NormedSpace.exp_zero]
    rfl
  have hd (r : Ioi (0 : ℝ)) (t : ℝ) :
      HasDerivAt (fun s => S r s a) (S r t (y r)) t := exp_orbit_deriv (B r) a t
  exact (orbit_duhamel S (scalarRelativeEvolution g D) hbound hu hc
    (continuous_scalarRelativeEvolution g D) a y b hy hz hd T).2

private theorem native_derivatives (g : SmoothRiemannianMetric I M) (D : Set M)
    (a b : scalarRelativeFormDomain g D)
    (hb : Tendsto (fun r : Ioi (0 : ℝ) =>
      scalarRelativeBoundedGenerator g D r r.property a) atTop (𝓝 (-b))) :
    HasDerivWithinAt (fun t : ℝ => scalarRelativeEvolution g D (Real.toNNReal t) a)
      b (Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => scalarRelativeEvolution g D
      (Real.toNNReal s) a) (scalarRelativeEvolution g D (Real.toNNReal t) b) t := by
  have heq (t : ℝ) (ht : 0 ≤ t) :
      scalarRelativeEvolution g D (Real.toNNReal t) a = a + ∫ s in (0 : ℝ)..t,
        scalarRelativeEvolution g D (Real.toNNReal s) b := by
    simpa only [Real.coe_toNNReal t ht] using native_duhamel g D a b hb (Real.toNNReal t)
  have hd := deriv_of_duhamel
    (fun t => scalarRelativeEvolution g D (Real.toNNReal t) a)
    (fun t => scalarRelativeEvolution g D (Real.toNNReal t) b) a
    ((continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal) heq
  simpa only [Real.toNNReal_zero, scalarRelativeEvolution_zero,
    ContinuousLinearMap.id_apply] using hd

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

end

section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full native generator-domain, weak uniqueness and physical core heat identities. -/
def ScalarRelativeCanonicalHeatIdentificationFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let j := (scalarH1ToL2 g).comp Q.subtypeL
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  let W := scalarRelativeEvolution g D
  ScalarRelativeCompactCoreLaplacianFullProp g D ∧
  -- FULL form-domain identification, including derivation of the H¹ preimage.
  (∀ f h : K,
    HasDerivWithinAt (fun t : ℝ => Z (Real.toNNReal t) f) h (Ici 0) 0 ↔
      ∃ a : Q, F a = f ∧
        ∀ b : Q, scalarMinimalEnergy g a b = -⟪h, F b⟫_ℝ) ∧
  -- Domain data give the entire same orbit, not only compact initial data.
  (∀ (a : Q) (h : K),
    (∀ b : Q, scalarMinimalEnergy g a b = -⟪h, F b⟫_ℝ) →
    (∀ t : NNReal,
      F (W t a) = Z t (F a) ∧
        ∀ b : Q, scalarMinimalEnergy g (W t a) b = -⟪Z t h, F b⟫_ℝ) ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => Z (Real.toNNReal s) (F a))
        (Z (Real.toNNReal t) h) t) ∧
    (∀ t : NNReal,
      IntervalIntegrable (fun s : ℝ => Z (Real.toNNReal s) h) volume 0 (t : ℝ) ∧
      Z t (F a) = F a + ∫ s in (0 : ℝ)..(t : ℝ), Z (Real.toNNReal s) h)) ∧
  -- The named actual time-Lp realization solves the full-Q weak heat problem.
  (∀ (T : NNReal) (f : K),
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let uT : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
    let z : ℝ → K := fun t => Z (Real.toNNReal t) f
    ContinuousOn z (Icc (0 : ℝ) (T : ℝ)) ∧ z 0 = f ∧
    (∀ᵐ t ∂ν, F (uT t) = z t) ∧
    Integrable (fun t => scalarMinimalEnergy g (uT t) (uT t)) ν ∧
    ‖Z T f‖ ^ 2 + 2 * (∫ t, scalarMinimalEnergy g (uT t) (uT t) ∂ν) = ‖f‖ ^ 2 ∧
    (∀ b : Q,
      Integrable (fun t => scalarMinimalEnergy g (uT t) b) ν ∧
      ∀ t : NNReal, t ≤ T →
        IntervalIntegrable (fun s => scalarMinimalEnergy g (uT s) b) volume 0 (t : ℝ) ∧
        ⟪Z t f, F b⟫_ℝ - ⟪f, F b⟫_ℝ =
          -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g (uT s) b)) ∧
    -- NEW arbitrary weak-path uniqueness, not just representative uniqueness.
    (∀ (w : ℝ → K) (U : Lp Q 2 ν),
      ContinuousOn w (Icc (0 : ℝ) (T : ℝ)) → w 0 = f →
      (∀ᵐ t ∂ν, F (U t) = w t) →
      (∀ (b : Q) (t : NNReal), t ≤ T →
        IntervalIntegrable (fun s => scalarMinimalEnergy g (U s) b) volume 0 (t : ℝ) ∧
        ⟪w (t : ℝ), F b⟫_ℝ - ⟪f, F b⟫_ℝ =
          -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g (U s) b)) →
      (∀ t ∈ Icc (0 : ℝ) (T : ℝ), w t = z t) ∧ U = uT) ∧
    (T = 0 → uT = 0)) ∧
  -- Actual compact-core positive-sign heat derivatives and physical weak tests.
  (∀ (v : C^∞⟮I, M; ℝ⟯)
    (hc : HasCompactSupport (v : M → ℝ)) (hD : tsupport (v : M → ℝ) ⊆ D),
    let δ : M → ℝ := ΔG g v
    let av : Q := scalarRelativeCompactLift g D v v.contMDiff hc hD
    ∃ (hδs : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ)
      (hδc : HasCompactSupport δ) (hδD : tsupport δ ⊆ D)
      (hv2 : MemLp (v : M → ℝ) 2 μ) (hδ2 : MemLp δ 2 μ),
      let aδ : Q := scalarRelativeCompactLift g D δ hδs hδc hδD
      let kv : K := F av
      let kδ : K := F aδ
      j av = hv2.toLp v ∧ j aδ = hδ2.toLp δ ∧
      HasDerivWithinAt (fun t : ℝ => W (Real.toNNReal t) av) aδ (Ici 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ => Z (Real.toNNReal t) kv) kδ (Ici 0) 0 ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ => W (Real.toNNReal s) av)
          (W (Real.toNNReal t) aδ) t ∧
        HasDerivAt (fun s : ℝ => Z (Real.toNNReal s) kv)
          (Z (Real.toNNReal t) kδ) t) ∧
      (∀ (T : NNReal) (f : K),
        let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
        Integrable (fun t => ⟪Z (Real.toNNReal t) f, kδ⟫_ℝ) ν ∧
        ⟪Z T f, kv⟫_ℝ - ⟪f, kv⟫_ℝ =
          ∫ t, ⟪Z (Real.toNNReal t) f, kδ⟫_ℝ ∂ν))


/-- The existing canonical scalar evolution has exactly the original form generator
and is the unique native finite-energy weak heat path on every finite time slab. -/
theorem scalarRelativeCanonicalHeatIdentification (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeCanonicalHeatIdentificationFullProp g D := by
  refine ⟨scalarRelativeCompactCoreLaplacian g D, generator_domain_iff g D, ?_, ?_, ?_⟩
  · intro a h ha
    exact ⟨domain_invariant g D a h ha, (domain_derivatives g D a h ha).2,
      domain_duhamel g D a h ha⟩
  · intro T f
    refine ⟨((continuous_scalarRelativeL2Evolution g D f).comp
      continuous_real_toNNReal).continuousOn, ?_, scalarRelativeTimeEvolution_realizes g D T f,
      (scalarRelativeTimeEvolution_energy_identity g D T f).1,
      (scalarRelativeTimeEvolution_energy_identity g D T f).2, ?_, ?_, ?_⟩
    · simp only [Real.toNNReal_zero, scalarRelativeL2Evolution_zero, ContinuousLinearMap.id_apply]
    · intro b
      exact ⟨(scalarRelativeTimeEvolution_weak_identity g D T f b).1,
        fun t ht => scalarRelativeTimeEvolution_weak_identity_of_le g D T f b t ht⟩
    · exact fun w U hc h0 hr hw => weak_path_unique g D T f w U hc h0 hr hw
    · intro hT
      subst T
      apply Lp.ext
      simp only [NNReal.coe_zero, Icc_self, Measure.restrict_singleton, measure_singleton,
        zero_smul, ae_zero, ZeroMemClass.coe_zero]
      exact Filter.eventually_bot
  · intro v hc hD
    obtain ⟨hδs, hδc, hδD, hv2, hδ2, hrest⟩ :=
      scalarRelativeCompactCoreLaplacian g D v hc hD
    rcases hrest with ⟨hsupp, hjv, hjδ, hkv, hkδ, hae, hgreen, hi1, hi2, he, hm,
      hr, hBQ, hBK⟩
    let av := scalarRelativeCompactLift g D v v.contMDiff hc hD
    let aδ := scalarRelativeCompactLift g D (ΔG g v) hδs hδc hδD
    have hform (b : scalarRelativeFormDomain g D) :
        scalarMinimalEnergy g av b = -⟪scalarRelativeToL2 g D aδ, scalarRelativeToL2 g D b⟫_ℝ := by
      change scalarMinimalEnergy g av b =
        -⟪scalarH1ToL2 g aδ, scalarH1ToL2 g b⟫_ℝ
      have hj : scalarH1ToL2 g aδ = hδ2.toLp (ΔG g v) := hjδ
      rw [hj]
      exact hgreen b
    have hQ := native_derivatives g D av aδ hBQ
    have hK := domain_derivatives g D av (scalarRelativeToL2 g D aδ) hform
    refine ⟨hδs, hδc, hδD, hv2, hδ2, hjv, hjδ, hQ.1, hK.1,
      (fun t ht => ⟨hQ.2 t ht, hK.2 t ht⟩), ?_⟩
    intro T f
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    let z : ℝ → scalarRelativeL2Domain g D := fun t =>
      scalarRelativeL2Evolution g D (Real.toNNReal t) f
    have hi : Integrable (fun t => ⟪z t, scalarRelativeToL2 g D aδ⟫_ℝ) ν :=
      (((continuous_scalarRelativeL2Evolution g D f).comp continuous_real_toNNReal).inner
        continuous_const).integrableOn_Icc
    refine ⟨hi, ?_⟩
    have hweak := (scalarRelativeTimeEvolution_weak_identity g D T f av).2
    have heq : (fun s => scalarMinimalEnergy g (scalarRelativeTimeEvolution g D T f s) av)
        =ᵐ[ν] (fun s => -⟪z s, scalarRelativeToL2 g D aδ⟫_ℝ) := by
      filter_upwards [scalarRelativeTimeEvolution_realizes g D T f] with s hs
      rw [scalarMinimalEnergy_symm, hform, hs]
      congr 1
      exact real_inner_comm _ _
    rw [integral_congr_ae heq, integral_neg, neg_neg] at hweak
    exact hweak

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
