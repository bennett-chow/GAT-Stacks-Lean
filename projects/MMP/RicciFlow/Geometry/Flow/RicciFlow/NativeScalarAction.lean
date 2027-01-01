/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourceGradient

/-! # Scalar gradient action with bounded heat residual -/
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


/-- The moving volume is finite on the chosen slab. -/
def slabVolumeBound {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T V : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T,
    let μ := riemannianVolumeMeasure I M (S.family.metric (a + r))
    IsFiniteMeasure μ ∧ μ.real univ ≤ V

/-- Scalar energy on the original moving manifold, including a bounded inhomogeneity. -/
def nativeScalarActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ a T K V B N : ℝ, 0 < T → 0 ≤ K → 0 ≤ B → 0 ≤ N →
    (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    (∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    slabVolumeBound S a T V →
    ∀ (L : C^∞⟮I, M; ℝ⟯), exceptionalSlabBounds S a T L →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ r ∈ Icc 0 T, ∀ x, |u (a + r) x| ≤ B) →
    (∀ r ∈ Icc 0 T, ∀ x, |deriv (fun t => u t x) (a + r) -
      ΔG (S.family.metric (a + r)) (u (a + r)) x| ≤ N) →
    let Q := fun t => normGradSqFun (S.family.metric t) (u t)
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    slabAction S a T Q ∧
      (∫ r, ∫ x, Q (a + r) x ∂μ r ∂timeMeasure T) ≤
        V * B ^ 2 + T * (V * (K * B ^ 2 + 2 * B * N))

open DifferentialGeometry.Analysis
open private compact_ftc exhaustion from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

open private cutRate moving_rate heat_slice_dt from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private scalar_square compact_weight from
  RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

omit [I.Boundaryless] in
private lemma energy_ftc {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (K : ℝ) {a T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, a + r ∈ J)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := fun r => S.family.metric (a + r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let A := fun r => Real.exp (-K * r) * ∫ x, cutRate (g r) V χ K (a + r) x ∂μ r
    Integrable A (timeMeasure T) ∧ (∫ r, A r ∂timeMeasure T) =
      Real.exp (-K * T) * (∫ x, χ x * V (a + T) x ∂μ T) - ∫ x, χ x * V (a + 0) x ∂μ 0 := by
  intro g μ A
  let q := S.family.metric a
  let ν := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let B := {r | a + r ∈ J}
  have hB : IsOpen B := ho.preimage (continuous_const.add continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (a + p.1, p.2)) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hm : Set.MapsTo (fun p : ℝ × M => (a + p.1, p.2)) (B ×ˢ (univ : Set M))
      (D.regular ×ˢ (univ : Set M)) := fun p ht => ⟨hj ht.1, mem_univ _⟩
  let F := fun r x => riemannianVolumeDensity q (g r) x *
    (Real.exp (-K * r) * (χ x * V (a + r) x))
  let R := fun r x => riemannianVolumeDensity q (g r) x *
    (Real.exp (-K * r) * cutRate (g r) V χ K (a + r) x)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (B ×ˢ (univ : Set M)) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
    have hv := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).comp hrev.contMDiffOn hm
    have he : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Real.exp (-K * p.1)) :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst)
    have hu' := hu.comp hrev.contMDiffOn (s := B ×ˢ (univ : Set M))
      (fun p h => ⟨h.1, mem_univ _⟩)
    exact hv.mul (he.contMDiffOn.mul
      ((χ.contMDiff.comp contMDiff_snd).contMDiffOn.mul hu'))
  have ht := compact_ftc (μ := ν) hB F R (K := tsupport χ) hs hf
    (fun r x _ hx => by simp [F, image_eq_zero_of_notMem_tsupport hx])
    (fun r x _ hx => by simp [R, cutRate, image_eq_zero_of_notMem_tsupport hx])
    (fun r hr x => moving_rate S hS q V χ K a r (hj hr) x (heat_slice_dt ho hu hr x))
    hT (fun r hr => hreg r hr)
  have he (r : ℝ) : A r = ∫ x, R r x ∂ν := by
    dsimp only [A]
    rw [← integral_const_mul]
    exact integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  rw [funext he]
  refine ⟨ht.1, ht.2.trans ?_⟩
  have hv (r : ℝ) : (∫ x, F r x ∂ν) =
      Real.exp (-K * r) * ∫ x, χ x * V (a + r) x ∂μ r := by
    rw [← integral_const_mul]
    exact (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _).symm
  rw [hv, hv, mul_zero, Real.exp_zero, one_mul]

private lemma scalar_error_bound {u R F K B N z : ℝ}
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hn : 0 ≤ N) (hr : -K ≤ R)
    (hu : |u| ≤ B) (hf : |F| ≤ N) (hz : z ∈ Icc 0 1) :
    z ^ 2 * (2 * u * F - R * u ^ 2) ≤ K * B ^ 2 + 2 * B * N := by
  have hp : u * F ≤ B * N := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hu hf (abs_nonneg _) hb)
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  have h : 2 * u * F - R * u ^ 2 ≤ K * B ^ 2 + 2 * B * N := by
    linarith only [hp, mul_le_mul_of_nonneg_right hr (sq_nonneg u),
      mul_le_mul_of_nonneg_left hv hk]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz.1 hz.2))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma square_cross (g : SmoothRiemannianMetric I M) (u χ : C^∞⟮I, M; ℝ⟯)
    (x : M) {B : ℝ} (hb : |u x| ≤ B) :
    -(g.inner x (gradFun g (u * u) x) (gradFun g (χ * χ) x)) ≤
      χ x ^ 2 * normGradSqFun g u x + 4 * B ^ 2 * normGradSqFun g χ x := by
  have hs (f : C^∞⟮I, M; ℝ⟯) :
      gradFun g (f * f) x = (2 * f x) • gradFun g f x := by
    have hd := f.contMDiff.mdifferentiable (by simp) x
    change gradFun g (fun y => f y * f y) x = _
    rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hd hd, two_mul, add_smul]
  have h := pointwise_quadratic g x (gradFun g u x) ((2 * u x) • gradFun g χ x)
    1 (χ x) one_pos
  rw [hs, hs, normGradSqFun_def, normGradSqFun_def]
  simp only [map_smul, smul_apply, smul_eq_mul] at h ⊢
  have hv := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hv
  linarith only [h, mul_le_mul_of_nonneg_right hv
    (metric_inner_self_nonneg g x (gradFun g χ x))]

private lemma rate_integrable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular)
    (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    Integrable (cutRate (S.family.metric t) V χ 0 t)
      (riemannianVolumeMeasure I M (S.family.metric t)) := by
  let g := S.family.metric t
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => V s p.2) p.1) (D.regular ×ˢ (univ : Set M)) := by
    intro p h
    exact (timeDeriv_smoothAt ((hu p h).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds h)) (by simp)).contMDiffWithinAt
  have hsc : Continuous (metricScalarAt g) :=
    slice_cont hS.smoothMetric.metricScalar_continuousOn ht
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (χ.contMDiff.continuous.mul ((slice_cont hθ.continuousOn ht).sub
      ((continuous_const.add hsc).mul (V t).contMDiff.continuous))) hs.mul_right

private lemma scalar_slice {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t K B N V : ℝ} (ht : t ∈ D.regular)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (hn : 0 ≤ N)
    (hl : ∀ x, -K ≤ metricScalarAt (S.family.metric t) x)
    (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hB : ∀ x, |u t x| ≤ B)
    (hN : ∀ x, |deriv (fun s => u s x) t - ΔG (S.family.metric t) (u t) x| ≤ N)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hp : ∀ x, χ x ∈ Icc 0 1) :
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure I M g
    let R := cutRate g (fun s => u s * u s) (χ * χ) 0 t
    IsFiniteMeasure μ ∧ μ.real univ ≤ V →
      (∫ x, χ x ^ 2 * normGradSqFun g (u t) x ∂μ) + (∫ x, R x ∂μ) ≤
        V * (K * B ^ 2 + 2 * B * N) + 4 * B ^ 2 * ∫ x, normGradSqFun g χ x ∂μ := by
  intro g μ R hv
  let : IsFiniteMeasure μ := hv.1
  let p := fun x => g.inner x (gradFun g (u t * u t) x) (gradFun g (χ * χ) x)
  let b := fun x => χ x ^ 2 * ΔG g (u t * u t) x
  let C := K * B ^ 2 + 2 * B * N
  have hs' : HasCompactSupport ⇑(χ * χ : C^∞⟮I, M; ℝ⟯) := hs.mul_right
  have hr : Integrable R μ :=
    rate_integrable S hS ht (fun s => u s * u s) (hu.mul hu) (χ * χ) hs'
  have hi := compact_weight g χ hs (normGradSqFun_contMDiff g (u t).contMDiff).continuous
  have he : Integrable (normGradSqFun g χ) μ := (compact_scalar_green g (gradG g χ) χ hs).1
  obtain ⟨hp', hb', hg⟩ : Integrable p μ ∧ Integrable b μ ∧
      (∫ x, p x ∂μ) = -(∫ x, b x ∂μ) := by
    simp only [b, sq]
    exact compact_scalar_green g (gradG g (u t * u t)) (χ * χ) hs'
  have h := integral_mono (((hi.add hr).sub hp').sub hb')
    ((integrable_const C).add (he.const_mul (4 * B ^ 2))) (fun x => by
      change χ x ^ 2 * normGradSqFun g (u t) x + R x - p x - b x ≤
        C + 4 * B ^ 2 * normGradSqFun g χ x
      have h₁ := scalar_error_bound hk hb hn (hl x) (hB x) (hN x) (hp x)
      have h₂ := square_cross g (u t) χ x (hB x)
      have h₃ := heat_slice_dt D.regular_isOpen hu ht x
      have hr' : R x = χ x ^ 2 * (2 * u t x * deriv (fun s => u s x) t -
          metricScalarAt g x * u t x ^ 2) := by
        change χ x * χ x * (deriv (fun s => u s x * u s x) t -
          (0 + metricScalarAt g x) * (u t x * u t x)) = _
        have hx := (h₃.mul h₃).deriv
        change deriv (fun s => u s x * u s x) t = _ at hx
        rw [hx]
        ring
      rw [hr']
      dsimp only [b, p, C]
      rw [scalar_square, normGradSqFun_def]
      simp only [normGradSqFun_def, g] at h₂ ⊢
      linarith only [h₁, h₂])
  rw [integral_sub' ((hi.add hr).sub hp') hb',
    integral_sub' (hi.add hr) hp', integral_add' hi hr, integral_add' (integrable_const C)
      (he.const_mul _), integral_const, smul_eq_mul, integral_const_mul] at h
  have hh := mul_le_mul_of_nonneg_right hv.2 (show 0 ≤ C by unfold C; positivity)
  linarith only [h, hh, hg]

omit [I.Boundaryless] in
private lemma action_time {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a T : ℝ} (hreg : ∀ r ∈ Icc 0 T, a + r ∈ D.regular)
    (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let μ := fun r => riemannianVolumeMeasure I M (S.family.metric (a + r))
    Integrable (fun r => ∫ x, χ x ^ 2 * normGradSqFun (S.family.metric (a + r))
      (u (a + r)) x ∂μ r) (timeMeasure T) := by
  intro μ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := fun t x => χ x ^ 2 * normGradSqFun (S.family.metric t) (u t) x
  have hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
    have hχ : Continuous (fun p : ℝ × M => χ p.2) := χ.contMDiff.continuous.comp continuous_snd
    have hq := gradSq_joint S.family.metric D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) Subset.rfl α i j) (fun t x => u t x) hu
    exact (hχ.pow 2).continuousOn.mul hq.continuousOn
  have h := continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
    (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j).continuousOn) f hf (K := tsupport χ) hs
    (fun t _ x hx => by simp [f, image_eq_zero_of_notMem_tsupport hx])
  exact (h.comp (continuous_const.add continuous_id).continuousOn hreg).integrableOn_Icc

private lemma compact_scalar_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T K V B N : ℝ} (ht : 0 < T) (hk : 0 ≤ K) (hb : 0 ≤ B) (hn : 0 ≤ N)
    (hreg : ∀ r ∈ Icc 0 T, a + r ∈ D.regular)
    (hl : ∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x)
    (hv : slabVolumeBound S a T V)
    (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hB : ∀ r ∈ Icc 0 T, ∀ x, |u (a + r) x| ≤ B)
    (hN : ∀ r ∈ Icc 0 T, ∀ x, |deriv (fun s => u s x) (a + r) -
      ΔG (S.family.metric (a + r)) (u (a + r)) x| ≤ N)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hp : ∀ x, χ x ∈ Icc 0 1)
    (he : slabAction S a T (fun t => normGradSqFun (S.family.metric t) χ)) :
    let g := fun r => S.family.metric (a + r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let Y := fun r => ∫ x, χ x ^ 2 * normGradSqFun (g r) (u (a + r)) x ∂μ r
    Integrable Y (timeMeasure T) ∧ (∫ r, Y r ∂timeMeasure T) ≤
      V * B ^ 2 + T * (V * (K * B ^ 2 + 2 * B * N)) +
        4 * B ^ 2 * ∫ r, ∫ x, normGradSqFun (g r) χ x ∂μ r ∂timeMeasure T := by
  intro g μ Y
  let F := fun t => u t * u t
  let η := χ * χ
  let R := fun r => ∫ x, cutRate (g r) F η 0 (a + r) x ∂μ r
  let Z := fun r => ∫ x, normGradSqFun (g r) χ x ∂μ r
  let m := fun r => ∫ x, η x * F (a + r) x ∂μ r
  let C := V * (K * B ^ 2 + 2 * B * N)
  have hs' : HasCompactSupport η := hs.mul_right
  have hf := energy_ftc S hS D.regular_isOpen Subset.rfl F (hu.mul hu) 0 ht hreg η hs'
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hf
  obtain ⟨hr, hdiff⟩ : Integrable R (timeMeasure T) ∧
      (∫ r, R r ∂timeMeasure T) = m T - m 0 := hf
  have hy : Integrable Y (timeMeasure T) := action_time S hS hreg u hu χ hs
  have hz : Integrable Z (timeMeasure T) := he.2
  have hle : ∀ᵐ r ∂timeMeasure T, Y r + R r ≤ C + 4 * B ^ 2 * Z r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r h
    exact scalar_slice S hS (hreg _ h) hk hb hn (hl _ h) u hu (hB _ h) (hN _ h)
      χ hs hp (hv _ h)
  have h := integral_mono_ae (hy.add hr) ((integrable_const C).add (hz.const_mul _)) hle
  rw [integral_add' hy hr, integral_add' (integrable_const C) (hz.const_mul _),
    integral_const, integral_const_mul, timeMeasure_real_univ ht.le, smul_eq_mul, hdiff] at h
  have hnn (r : ℝ) (x : M) : 0 ≤ η x * F (a + r) x :=
    mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hT : 0 ≤ m T := integral_nonneg (hnn T)
  have h₀ : m 0 ≤ V * B ^ 2 := by
    have hh := hv 0 ⟨le_rfl, ht.le⟩
    let : IsFiniteMeasure (μ 0) := hh.1
    have hm (x : M) : η x * F (a + 0) x ≤ B ^ 2 := by
      change χ x * χ x * (u (a + 0) x * u (a + 0) x) ≤ _
      rw [← sq, ← sq]
      apply (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hp x).1 (hp x).2)).trans
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB 0 ⟨le_rfl, ht.le⟩ x) 2
    have hh' := integral_mono_of_nonneg (Eventually.of_forall (hnn 0))
      (integrable_const (B ^ 2) (μ := μ 0)) (Eventually.of_forall hm)
    rw [integral_const, smul_eq_mul] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right hh.2 (sq_nonneg B))
  refine ⟨hy, ?_⟩
  change (∫ r, Y r ∂timeMeasure T) ≤ V * B ^ 2 + T * C + 4 * B ^ 2 * ∫ r, Z r ∂timeMeasure T
  linarith only [h, hT, h₀]

/-- Compact square testing with an explicit cost for the residual and moving volume. -/
theorem native_scalar_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeScalarActionContract S := by
  intro hS a T K V B N ht hk hb hn hreg hl hv L hL u hu hB hN Q μ
  have hcut := native_exceptional_cutoff S hS a T hreg L hL
    (fun _ => 0) (fun _ _ => le_rfl) continuousOn_const (by simp [slabAction]) 1 le_rfl
  obtain ⟨χ, hs, hp, hc, he, hm⟩ := hcut
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, zero_div, add_zero, Real.log_one,
    one_pow, one_mul] at he hm
  let C := V * B ^ 2 + T * (V * (K * B ^ 2 + 2 * B * N))
  let Z := fun j r => ∫ x, normGradSqFun (S.family.metric (a + r)) (χ j) x ∂μ r
  have hz : Tendsto (fun j => C + 4 * B ^ 2 * ∫ r, Z j r ∂timeMeasure T) atTop (𝓝 C) := by
    simpa only [mul_zero, add_zero] using! (hm.const_mul (4 * B ^ 2)).const_add C
  have hη (j : ℕ) (x : M) : χ j x ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (hp j x).1 (hp j x).2⟩
  have hη' (x : M) : Tendsto (fun j => χ j x ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using (hc x).pow 2
  have hf : ∀ᵐ r ∂timeMeasure T, Measurable (Q (a + r)) ∧ (∀ x, 0 ≤ Q (a + r) x) ∧
      ∀ j, Integrable (fun x => χ j x ^ 2 * Q (a + r) x) (μ r) := by
    filter_upwards [] with r
    have hc' : Continuous (Q (a + r)) :=
      (normGradSqFun_contMDiff _ (u (a + r)).contMDiff).continuous
    exact ⟨hc'.measurable, fun x => metric_inner_self_nonneg (S.family.metric (a + r)) x _,
      fun j => compact_weight _ _ (hs j) hc'⟩
  have h := exhaustion (timeMeasure T) μ (fun r => Q (a + r))
    (fun j x => χ j x ^ 2) hη hη' hf hz
    (fun j => compact_scalar_action S hS ht hk hb hn hreg hl hv u hu hB hN
      (χ j) (hs j) (hp j) (he j))
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
