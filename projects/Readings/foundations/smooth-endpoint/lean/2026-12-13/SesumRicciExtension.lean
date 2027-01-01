/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ForwardTransfer
import DifferentialGeometry.Geometry.Comparison.Volume.JacobiRiccati.Basic
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Comparing late volume on a bounded-Ricci slab

These lemmas give the two-time comparison of intrinsic balls on the actual
flow, the disappearance of the rescaled Ricci tensor on bounded vectors, and
the equality step for the normal shape operator. The extension argument
assembles these with compactness and the fixed-metric small-ball limit. -/

noncomputable section

namespace RicciFlow.SesumExtension

open Bundle Set Filter MeasureTheory Matrix
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Volume
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section Balls

variable [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- A length distortion of at most L in both directions compares the volumes
of genuine intrinsic balls, with the radius and the density in their own metrics. -/
theorem compare_metric_balls (g h : SmoothRiemannianMetric I M) {L : ℝ} (hL : 0 < L)
    (hgh : ∀ x, ∀ v : TangentSpace I x, g.inner x v v ≤ L ^ 2 * h.inner x v v)
    (hhg : ∀ x, ∀ v : TangentSpace I x, h.inner x v v ≤ L ^ 2 * g.inner x v v)
    (p : M) (r : ℝ) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p r) ≤
      ENNReal.ofReal (L ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M h (riemannianBallOf h p (L * r)) := by
  have hsqrt : Real.sqrt ((L ^ 2) ^ Module.finrank ℝ E) = L ^ Module.finrank ℝ E := by
    rw [show (L ^ 2) ^ Module.finrank ℝ E = (L ^ Module.finrank ℝ E) ^ 2 by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]]
    exact Real.sqrt_sq (pow_nonneg hL.le _)
  have hm := volumeMeasure_le h g (sq_pos_of_pos hL) hgh
  rw [hsqrt] at hm
  have hb := riemannianBallOf_subset_of_inner_le_mul g h p (r := r) (sq_pos_of_pos hL)
    (fun x _ => hhg x)
  rw [Real.sqrt_sq hL.le] at hb
  calc
    _ ≤ ENNReal.ofReal (L ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M h (riemannianBallOf g p r) := by
      simpa only [Measure.smul_apply, smul_eq_mul] using hm (riemannianBallOf g p r)
    _ ≤ _ := mul_le_mul_right (measure_mono hb) _
-- End of compare_metric_balls

/-- On an actual Ricci flow between a frozen reference time a and a later time s,
a global two-sided Ricci bound supplies both intrinsic ball-volume inequalities. -/
theorem frozen_slice_volume_sandwich {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s K : ℝ} (hs : s ∈ Icc a b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ t ∈ Icc a b, ∀ x, ∀ v : TangentSpace I x,
      |ricciTensor (S.base.metric t) x v v| ≤ K * (S.base.metric t).inner x v v)
    (p : M) (r : ℝ) :
    let L := Real.exp (K * (s - a))
    let μ := fun t => riemannianVolumeMeasure I M (S.base.metric t)
    let B := fun t z => riemannianBallOf (S.base.metric t) p z
    μ a (B a (r / L)) ≤ ENNReal.ofReal (L ^ Module.finrank ℝ E) * μ s (B s r) ∧
      μ s (B s r) ≤ ENNReal.ofReal (L ^ Module.finrank ℝ E) * μ a (B a (L * r)) := by
  let L := Real.exp (K * (s - a))
  have hL : 0 < L := Real.exp_pos _
  have hpow : Real.exp (2 * K * (s - a)) = L ^ 2 := by
    dsimp only [L]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hpde := metricPDE_Icc S hS hslab hreg
  have hf := metricEquiv_Icc S.base.metric hpde hRic s hs
  have hfwd (x : M) (v : TangentSpace I x) :
      (S.base.metric s).inner x v v ≤ L ^ 2 * (S.base.metric a).inner x v v :=
    hpow ▸ (hf x v).2
  have hback (x : M) (v : TangentSpace I x) :
      (S.base.metric a).inner x v v ≤ L ^ 2 * (S.base.metric s).inner x v v := by
    have h := mul_le_mul_of_nonneg_left (hf x v).1 (Real.exp_pos (2 * K * (s - a))).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hpow] at h
  constructor
  · have h := compare_metric_balls (S.base.metric a) (S.base.metric s) hL hback hfwd p (r / L)
    have hr : L * (r / L) = r := by field_simp
    rw [hr] at h
    exact h
  · exact compare_metric_balls (S.base.metric s) (S.base.metric a) hL hfwd hback p r
-- End of frozen_slice_volume_sandwich

end Balls

/-- Bounded original Ricci curvature tends to zero on a moving sequence of
vectors whose lengths stay bounded in a diverging metric scale. -/
theorem rescaled_ricci_tends_to_zero
    (g : ℕ → SmoothRiemannianMetric I M) (x : ℕ → M) (v : ∀ i, TangentSpace I (x i))
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQinf : Tendsto Q atTop atTop)
    {K B : ℝ} (hK : 0 ≤ K)
    (hRic : ∀ i, |ricciTensor (g i) (x i) (v i) (v i)| ≤ K * (g i).inner (x i) (v i) (v i))
    (hlen : ∀ i, (scaleMetric (Q i) (hQ i) (g i)).inner (x i) (v i) (v i) ≤ B) :
    Tendsto (fun i => ricciTensor (scaleMetric (Q i) (hQ i) (g i)) (x i) (v i) (v i))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun i => (K * B) / Q i)
  · intro i
    rw [Real.norm_eq_abs, ricciTensor_scaleMetric]
    have hlen' := hlen i
    rw [scaleMetric_inner] at hlen'
    refine (hRic i).trans ((le_div_iff₀ (hQ i)).mpr ?_)
    calc
      _ = K * (Q i * (g i).inner (x i) (v i) (v i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlen' hK
  · exact tendsto_const_nhds.div_atTop hQinf
-- End of rescaled_ricci_tends_to_zero

section Rigidity

variable [NeZero (Module.finrank ℝ E)]

/-- For an actual normal frame of fields along a ray, the Euclidean radial mean
and its Riccati derivative give precisely the Euclidean shape operator. -/
theorem euclidean_radial_shape {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ s, TangentSpace I (γ s)) {t : ℝ} (ht : 0 < t)
    (u : TangentSpace I (γ t)) (huvel : curveVelocity (I := I) γ t = u)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1) (hd : 0 < Module.finrank ℝ E - 1)
    (hu : g.inner (γ t) u u = 1)
    (hV : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDV : ∀ i, g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hind : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (he : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (heperp : ∀ i, g.inner (γ t) (e i) u = 0)
    (hRic : Riemannian.BonnetMyers.RicciBoundedBelow g 0)
    (hmean : curveMean g γ V t = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / t)
    (hderiv : -trace ((curveGram g γ V t)⁻¹ * curveCurvGram g γ V t) -
      trace ((curveShape g γ V t) ^ 2) = -((Module.finrank ℝ E - 1 : ℕ) : ℝ) / t ^ 2) :
    ricciTensor g (γ t) u u = 0 ∧
      curveShape g γ V t = t⁻¹ • (1 : Matrix ι ι ℝ) := by
  let m : ℝ := (Module.finrank ℝ E - 1 : ℕ)
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast hd
  have htest := mean_riccati_eq_iff g γ V t 0 1 u huvel hcard hd one_pos
    (by simpa using hu) hV hDV hind hW e he heperp (by simpa using hRic)
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, neg_zero, zero_sub] at htest
  have hquot : curveMean g γ V t ^ 2 / m = m / t ^ 2 := by
    change curveMean g γ V t = m / t at hmean
    rw [hmean]
    field_simp
  have hc := htest.mp (by
    rw [hderiv, show curveMean g γ V t ^ 2 /
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = m / t ^ 2 from hquot]
    dsimp only [m]
    ring)
  refine ⟨hc.1, hc.2.trans ?_⟩
  congr 1
  rw [hmean]
  change (m / t) / m = t⁻¹
  field_simp

-- End of euclidean_radial_shape

end Rigidity

private theorem positive_from_derivative {f d : ℝ → ℝ} (hzero : f 0 = 0)
    (hder : ∀ x, HasDerivAt f (d x) x)
    (hpos : ∀ x, 0 < x → x < Real.pi → 0 < d x) {x : ℝ} (hx : 0 < x) (hπ : x < Real.pi) :
    0 < f x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) Real.pi)
    (f := f) (fun y _ => (hder y).continuousAt.continuousWithinAt) (fun y hy => by
      rw [interior_Icc] at hy
      rw [(hder y).deriv]
      exact hpos y hy.1 hy.2)
  simpa only [hzero] using hm (left_mem_Icc.mpr Real.pi_pos.le) ⟨hx.le, hπ.le⟩ hx

/-- Along the diagonal product ray the two signed Jacobi separations have
a strictly sub-Euclidean, positive area product all the way to the first focus. -/
theorem signed_jacobi_density {x : ℝ} (hx : 0 < x) (hπ : x < Real.pi) :
    0 < Real.sin x * Real.sinh x / x ^ 2 ∧ Real.sin x * Real.sinh x / x ^ 2 < 1 := by
  let w := fun y => Real.sin y * Real.cosh y - Real.cos y * Real.sinh y
  let v := fun y => 1 - Real.cos y * Real.cosh y
  let b := fun y => 2 * y - (Real.cos y * Real.sinh y + Real.sin y * Real.cosh y)
  have hw (y : ℝ) (hy : 0 < y) (hyπ : y < Real.pi) : 0 < w y := by
    apply positive_from_derivative (d := fun z => 2 * Real.sin z * Real.sinh z) (by simp [w])
      (fun z => ?_) (fun z hz hzπ => by
        exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hz hzπ))
          (Real.sinh_pos_iff.mpr hz)) hy hyπ
    convert ((Real.hasDerivAt_sin z).mul (Real.hasDerivAt_cosh z)).sub
      ((Real.hasDerivAt_cos z).mul (Real.hasDerivAt_sinh z)) using 1
    ring
  have hv (y : ℝ) (hy : 0 < y) (hyπ : y < Real.pi) : 0 < v y := by
    apply positive_from_derivative (d := w) (by simp [v]) (fun z => ?_) hw hy hyπ
    convert (((Real.hasDerivAt_cos z).mul (Real.hasDerivAt_cosh z)).const_sub 1) using 1
    dsimp only [w]
    ring
  have hb (y : ℝ) (hy : 0 < y) (hyπ : y < Real.pi) : 0 < b y := by
    apply positive_from_derivative (d := fun z => 2 * v z) (by simp [b]) (fun z => ?_)
      (fun z hz hzπ => mul_pos (by norm_num) (hv z hz hzπ)) hy hyπ
    convert ((hasDerivAt_id z).const_mul 2).sub
      (((Real.hasDerivAt_cos z).mul (Real.hasDerivAt_sinh z)).add
        ((Real.hasDerivAt_sin z).mul (Real.hasDerivAt_cosh z))) using 1
    all_goals first | rfl | (simp only [v]; ring)
  have hgap : 0 < x ^ 2 - Real.sin x * Real.sinh x := by
    apply positive_from_derivative (f := fun z => z ^ 2 - Real.sin z * Real.sinh z)
      (d := b) (by simp) (fun z => ?_) hb hx hπ
    convert ((hasDerivAt_id z).pow 2).sub
      ((Real.hasDerivAt_sin z).mul (Real.hasDerivAt_sinh z)) using 1
    all_goals first | rfl | (simp only [id_eq, b]; ring)
  constructor
  · exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hx hπ) (Real.sinh_pos_iff.mpr hx))
      (sq_pos_of_pos hx)
  · exact (div_lt_one (sq_pos_of_pos hx)).mpr (sub_pos.mp hgap)
-- End of signed_jacobi_density

end RicciFlow.SesumExtension
