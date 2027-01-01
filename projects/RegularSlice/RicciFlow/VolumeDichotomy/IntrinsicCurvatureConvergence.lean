/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformReferenceCurvatureJets

/-! Intrinsic curvature derivative norm convergence under actual metric convergence. -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

private theorem exists_intrinsic_norm_budget (p : ℕ) {B K ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (Real.sqrt ((1+δ)^(4+p))-1)*B + Real.sqrt ((1+δ)^(4+p))*δ*K + δ < ε := by
  let F := fun δ : ℝ =>
    (Real.sqrt ((1+δ)^(4+p))-1)*B + Real.sqrt ((1+δ)^(4+p))*δ*K + δ
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hzero : F 0 = 0 := by simp [F]
  have hnear : {δ | F δ < ε} ∈ 𝓝 (0 : ℝ) :=
    hF.continuousAt.eventually (gt_mem_nhds (by simpa only [hzero] using hε))
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min (r/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨δ,hδ,(min_le_right _ _).trans (by norm_num),?_⟩
  apply hrsub
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ] using hδr

private theorem abs_sub_lt_of_intrinsic_comparisons
    {a b B f δ K ε : ℝ} (ha : a ≤ B) (hb : b ≤ B) (hf : 1 ≤ f)
    (hforward : a ≤ f * (b + δ * K)) (hreverse : b ≤ f * (a + δ * K))
    (hbudget : (f - 1) * B + f * δ * K + δ < ε) (hδ : 0 ≤ δ) : |a-b| < ε := by
  have ha' := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hf)
  have hb' := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hf)
  rw [abs_lt]
  constructor <;> nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] in
private theorem abs_tensor_norm_sub_le (g : SmoothRiemannianMetric I M) (x : M)
    (r : ℕ) (A B : Tensor0SSpace r I x) :
    |Real.sqrt (normSq0S g x r A)-Real.sqrt (normSq0S g x r B)| ≤
      Real.sqrt (normSq0S g x r (A-B)) := by
  have hA := sqrt_normSq0S_add_le g x r (A-B) B
  rw [sub_add_cancel] at hA
  have hB := sqrt_normSq0S_add_le g x r (B-A) A
  rw [sub_add_cancel] at hB
  have heq : B-A = -(A-B) := by abel
  rw [heq,normSq0S_neg] at hB
  rw [abs_le]
  constructor <;> linarith


omit [I.Boundaryless] in
private theorem curvature_iterCov_norm (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (4+p) (iterCov g 4 (metricRm04 g) p x)) =
      curvDerivNorm p g x := by
  rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]

omit [I.Boundaryless] in
private theorem abs_reference_curvature_norm_sub_le
    (g h : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    |Real.sqrt (normSq0S g x (4+p) (iterCov g 4 (metricRm04 h) p x)) -
      curvDerivNorm p g x| ≤ Real.sqrt (normSq0S g x (4+p)
        (iterCov g 4 (metricRm04 h-metricRm04 g) p x)) := by
  rw [← curvature_iterCov_norm g p x,iterCov_sub]
  exact abs_tensor_norm_sub_le g x (4+p) _ _

omit [I.Boundaryless] in
private theorem metric_equivalence_one_add_of_small_relative_zero_jet
    (g h : SmoothRiemannianMetric I M) {U : Set M} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hjet : ∀ x ∈ U, metricDerivNorm 0 h g g x ≤ δ / 4) :
    MetricUniformEquivalentOn U g h (1+δ) := by
  have hden : 0 < 1+δ := by linarith
  have heq := metricUniformEquivalentOn_of_quadFormDiff
    (g := g) (h := h) (δ := δ/(1+δ)) (by positivity)
    ((div_lt_one hden).2 (by linarith)) (fun x hx v => by
      have hb := metricDifference_abs_le h g g x v v
      have hv : 0 ≤ g.inner x v v := by
        by_cases he : v=0
        · simp [he]
        · exact (g.pos x v he).le
      rw [mul_assoc,Real.mul_self_sqrt hv] at hb
      have hcoef : δ/4 ≤ δ/(1+δ) := by
        apply (le_div_iff₀ hden).2
        nlinarith
      exact hb.trans (mul_le_mul_of_nonneg_right ((hjet x hx).trans hcoef) hv))
  have hcoef : (1-δ/(1+δ))⁻¹ = 1+δ := by
    field_simp
    ring
  simpa only [hcoef] using heq

/-- Finite intrinsic curvature towers have a common eventual compact bound. -/
theorem exists_eventually_intrinsic_curvature_tower_bound
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    (hconv : ∀ K : Set M, IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K k (G j t) (g t) R < η)
    {C : Set M} (hC : IsCompact C) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C, ∀ r ≤ p,
      curvDerivNorm r (G j t) x ≤ B := by
  choose B hB hb using fun r => exists_eventually_uniform_curvature_derivative_bound
    R g G hab hg hC r (hconv C hC (r+2))
  let A := ∑ r ∈ Finset.range (p+1), B r
  refine ⟨A,Finset.sum_nonneg (fun r _ => (hB r).le),?_⟩
  have hh (r : Fin (p+1)) := hb r.val
  filter_upwards [Filter.eventually_all.mpr hh] with j hj
  intro t ht x hx r hr
  exact (hj ⟨r,by omega⟩ t ht x hx).trans
    (Finset.single_le_sum (fun k _ => (hB k).le)
      (Finset.mem_range.mpr (by omega : r < p+1)))

/-- Actual intrinsic curvature derivative norms converge uniformly, at every
fixed order, on compact space-time windows of the original metric convergence. -/
theorem eventually_curvDerivNorm_abs_sub_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    (hconv : ∀ K : Set M, IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K k (G j t) (g t) R < η)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C,
      |curvDerivNorm p (G j t) x - curvDerivNorm p (g t) x| < ε := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨D,hD,hCD⟩ := exists_compact_superset hC
  obtain ⟨A,hA,hmodel⟩ := exists_compact_curvature_tower_bound g hg hC p
  obtain ⟨B,hB,hsource⟩ := exists_eventually_intrinsic_curvature_tower_bound R g G hab hg hconv hC p
  let M₀ := 1+A+B
  have hM : 0 ≤ M₀ := by dsimp [M₀]; positivity
  let Cc := metricCovariantDerivativeComparisonConstant (E := E) 4 p
  have hCc : 0 ≤ Cc := metric_covariant_derivative_comparison_constant_nonneg 4 p
  let K₀ := 1+Cc*(p : ℝ)*M₀
  have hK : 1 ≤ K₀ := by
    dsimp [K₀]
    nlinarith [mul_nonneg (mul_nonneg hCc (Nat.cast_nonneg p)) hM]
  obtain ⟨δ,hδ,hδ1,hbudget⟩ := exists_intrinsic_norm_budget p (B := M₀) (K := K₀) hε
  let f := Real.sqrt ((1+δ)^(4+p))
  have hf : 1 ≤ f := by
    have hh := Real.sqrt_le_sqrt (one_le_pow₀ (by linarith : 1 ≤ 1+δ) :
      (1 : ℝ) ≤ (1+δ)^(4+p))
    simpa only [Real.sqrt_one] using hh
  have hf0 : 0 ≤ f := zero_le_one.trans hf
  have hRef (r : Fin (p+1)) := eventually_reference_curvature_jet_difference_lt R g G hab hg
    hconv hC r.val hδ
  filter_upwards [hsource,eventually_relative_metric_jets_lt R g G hab hg hD p
      (hconv D hD p) (div_pos hδ (by norm_num : (0 : ℝ) < 4)),
    eventually_reverse_relative_metric_jets_lt R g G hab hg hconv hD p (half_pos hδ),
    Filter.eventually_all.mpr hRef] with j hS hF hR hJ
  intro t ht x hx
  let T := metricRm04 (G j t)
  let N := fun r => Real.sqrt (normSq0S (g t) x (4+r) (iterCov (g t) 4 T r x))
  let a₀ := curvDerivNorm p (G j t) x
  let b₀ := curvDerivNorm p (g t) x
  have hsourceBound (r : ℕ) (hr : r ≤ p) : curvDerivNorm r (G j t) x ≤ M₀ := by
    exact (hS t ht x hx r hr).trans (by dsimp [M₀]; linarith)
  have hmodelBound (r : ℕ) (hr : r ≤ p) : curvDerivNorm r (g t) x ≤ A :=
    hmodel t ht x hx r hr
  have hRefNorm (r : ℕ) (hr : r ≤ p) : |N r-curvDerivNorm r (g t) x| < δ :=
    (abs_reference_curvature_norm_sub_le (g t) (G j t) r x).trans_lt
      (hJ ⟨r,by omega⟩ t ht x hx)
  have hNBound (r : ℕ) (hr : r ≤ p) : N r ≤ M₀ := by
    have hh := (abs_lt.mp (hRefNorm r hr)).2
    have hm := hmodelBound r hr
    dsimp [M₀]
    linarith
  have hSumRef : (∑ r ∈ Finset.range p, N r) ≤ (p : ℝ)*M₀ := by
    calc
      _ ≤ ∑ _r ∈ Finset.range p, M₀ := Finset.sum_le_sum fun r hr =>
        hNBound r (by have := Finset.mem_range.mp hr; omega)
      _ = _ := by simp
  have hSumSrc : (∑ r ∈ Finset.range p, curvDerivNorm r (G j t) x) ≤ (p : ℝ)*M₀ := by
    calc
      _ ≤ ∑ _r ∈ Finset.range p, M₀ := Finset.sum_le_sum fun r hr =>
        hsourceBound r (by have := Finset.mem_range.mp hr; omega)
      _ = _ := by simp
  have heq := metric_equivalence_one_add_of_small_relative_zero_jet (g t) (G j t) hδ hδ1
    (fun y hy => (hF t ht y (interior_subset hy) 0 (Nat.zero_le p)).le)
  have hsymm := metricUniformEquivalentOn_symm heq
  have hForwardJet : ∀ y ∈ interior D, ∀ r : ℕ, 1 ≤ r → r ≤ p →
      Real.sqrt (normSq0S (g t) y (2+r)
        (iterCov (g t) 2 (metricTensorField (G j t)) r y)) ≤ δ := by
    intro y hy r hr hrp
    rw [norm_metric_iterCov_eq_metricDerivNorm (G j t) (g t) hr]
    exact (hF t ht y (interior_subset hy) r hrp).le.trans (by linarith)
  have hReverseJet : ∀ y ∈ interior D, ∀ r : ℕ, 1 ≤ r → r ≤ p →
      Real.sqrt (normSq0S (G j t) y (2+r)
        (iterCov (G j t) 2 (metricTensorField (g t)) r y)) ≤ δ := by
    intro y hy r hr hrp
    rw [norm_metric_iterCov_eq_metricDerivNorm (g t) (G j t) hr]
    exact (hR t ht y (interior_subset hy) r hrp).le.trans (by linarith)
  have hForward : a₀ ≤ f*(N p+δ*Cc*∑ r ∈ Finset.range p, N r) := by
    by_cases hp : p=0
    · subst p
      have hh := sqrt_normSq0S_le_of_metric_equiv (g t) (G j t) x 4 heq.1
        (heq.2 x (hCD hx)) (metricRm04At (G j t) x)
      have ha : a₀ = Real.sqrt (normSq0S (G j t) x 4 (metricRm04At (G j t) x)) := rfl
      have hn : N 0 = Real.sqrt (normSq0S (g t) x 4 (metricRm04At (G j t) x)) := rfl
      rw [ha,hn]
      simpa only [f,add_zero,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using hh
    · have hh := iterated_covariant_derivative_norm_comparison_bound isOpen_interior
        (G j t) (g t) T p δ hδ.le hδ1 (fun y hy => heq.2 y hy) hForwardJet
        x (hCD hx) p (Nat.pos_of_ne_zero hp) le_rfl
      simpa only [a₀,f,N,Cc,T,curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] using hh
  have hReverse : N p ≤ f*(a₀+δ*Cc*∑ r ∈ Finset.range p, curvDerivNorm r (G j t) x) := by
    by_cases hp : p=0
    · subst p
      have hh := sqrt_normSq0S_le_of_metric_equiv (G j t) (g t) x 4 hsymm.1
        (hsymm.2 x (hCD hx)) (metricRm04At (G j t) x)
      have ha : a₀ = Real.sqrt (normSq0S (G j t) x 4 (metricRm04At (G j t) x)) := rfl
      have hn : N 0 = Real.sqrt (normSq0S (g t) x 4 (metricRm04At (G j t) x)) := rfl
      rw [ha,hn]
      simpa only [f,add_zero,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using hh
    · have hh := iterated_covariant_derivative_norm_comparison_bound isOpen_interior
        (g t) (G j t) T p δ hδ.le hδ1 (fun y hy => hsymm.2 y hy) hReverseJet
        x (hCD hx) p (Nat.pos_of_ne_zero hp) le_rfl
      simpa only [a₀,f,N,Cc,T,curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq] using hh
  have hRefTop := abs_lt.mp (hRefNorm p le_rfl)
  have hSumRef' := mul_le_mul_of_nonneg_left hSumRef (mul_nonneg hδ.le hCc)
  have hSumSrc' := mul_le_mul_of_nonneg_left hSumSrc (mul_nonneg hδ.le hCc)
  have hFor : a₀ ≤ f*(b₀+δ*K₀) := by
    have hh : N p+δ*Cc*∑ r ∈ Finset.range p, N r ≤ b₀+δ*K₀ := by
      dsimp [K₀]
      nlinarith
    exact hForward.trans (mul_le_mul_of_nonneg_left hh hf0)
  have hRev : b₀ ≤ f*(a₀+δ*K₀) := by
    have hs : a₀+δ*Cc*∑ r ∈ Finset.range p, curvDerivNorm r (G j t) x ≤
        a₀+δ*Cc*((p : ℝ)*M₀) := by linarith only [hSumSrc']
    have hh := hReverse.trans (mul_le_mul_of_nonneg_left hs hf0)
    have hδf := mul_le_mul_of_nonneg_right hf hδ.le
    have hbN : b₀ ≤ N p+δ := by dsimp [b₀]; linarith [hRefTop.1]
    have hha : N p+δ ≤ f*(a₀+δ*Cc*((p : ℝ)*M₀))+δ := by linarith only [hh]
    refine hbN.trans (hha.trans ?_)
    dsimp [K₀]
    nlinarith only [hδf]
  exact abs_sub_lt_of_intrinsic_comparisons (hsourceBound p le_rfl)
    ((hmodelBound p le_rfl).trans (by dsimp [M₀]; linarith)) hf hFor hRev hbudget hδ.le

end RicciFlow.VolumeDichotomy
