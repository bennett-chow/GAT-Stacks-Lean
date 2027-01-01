/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

/-! # A sharp regularized gradient barrier on the moving metric -/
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


/-- Regularization on the original smooth locus, with energy cost before comparison. -/
def nativeHeatBarrierContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ a T B ε : ℝ, 0 < T → 0 < ε → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯),
    (∀ t ∈ D.regular, ∀ x, u t x ^ 2 ≤ B) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) →
    let Q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
      ⟨_, normGradSqFun_contMDiff (S.family.metric t) (u t).contMDiff⟩
    let A := fun t x => frobeniusSqGradVector (S.family.metric t)
      (fun y => gradFun (S.family.metric t) (u t) y) x
    ∃ (J : Set ℝ) (V : ℝ → C^∞⟮I, M; ℝ⟯),
      IsOpen J ∧ J ⊆ D.regular ∧ (∀ r ∈ Icc 0 T, a + r ∈ J) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)) ∧
      (∀ r ∈ Icc 0 T, ∀ x, V (a + r) x =
        (Real.sqrt (2 * r + ε) - Real.sqrt ε) * (Real.sqrt (Q (a + r) x + ε) -
          Real.sqrt ε) - Real.sqrt (B + ε - u (a + r) x ^ 2)) ∧
      (∀ r ∈ Icc 0 T, ∀ x, normGradSqFun (S.family.metric (a + r)) (V (a + r)) x ≤
        4 * T * A (a + r) x + 2 * (B / ε) * Q (a + r) x) ∧
      (∀ x, V a x ≤ 0) ∧
      (∀ r ∈ Icc 0 T, ∀ x, 0 < V (a + r) x →
        deriv (fun t => V t x) (a + r) ≤ ΔG (S.family.metric (a + r)) (V (a + r)) x)

open DifferentialGeometry.Analysis
open private rowQ_bound rowQ_time rowH_nn from RicciFlow.Geometry.Flow.RicciFlow.NativeRowBochner
open private scalar_square grad_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

private def constField (b : ℝ) : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const b

omit [T2Space M] [SigmaCompactSpace M] in
private lemma laplace_scale (g : SmoothRiemannianMetric I M) (c : ℝ)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : ΔG g (c • f) x = c * ΔG g f x := by
  have h : deriv (fun s : ℝ => c * s) = fun _ => c := by
    funext s
    exact ((hasDerivAt_id' s).const_mul c).deriv.trans (mul_one _)
  have hh := Δ_g_comp_smooth g f (fun s => c * s) (contDiff_const.mul contDiff_id) x
  rw [h, deriv_const, zero_mul, add_zero] at hh
  exact hh

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_shift (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (b : ℝ) (x : M) :
    gradFun g ⇑(f + constField b : C^∞⟮I, M; ℝ⟯) x = gradFun g f x := by
  have he := Geometry.Operator.gradFun_add g (f.contMDiff.mdifferentiable (by simp) x)
    (mdifferentiableAt_const (c := b))
  rw [Geometry.Operator.gradFun_const, add_zero] at he
  exact he

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_opposite (g : SmoothRiemannianMetric I M)
    (f h : C^∞⟮I, M; ℝ⟯) (b : ℝ) (he : f + h = constField b) (x : M) :
    normGradSqFun g f x = normGradSqFun g h x := by
  have hh : gradFun g ⇑(f + h : C^∞⟮I, M; ℝ⟯) x = gradFun g f x + gradFun g h x :=
    Geometry.Operator.gradFun_add g (f.contMDiff.mdifferentiable (by simp) x)
      (h.contMDiff.mdifferentiable (by simp) x)
  rw [he] at hh
  have hz : gradFun g f x = -gradFun g h x :=
    eq_neg_of_add_eq_zero_left (hh.symm.trans (Geometry.Operator.gradFun_const g b x))
  rw [normGradSqFun_def, hz, normGradSqFun_def]
  simp only [map_neg, neg_apply, neg_neg]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma upper_root (g : SmoothRiemannianMetric I M)
    (W Q : C^∞⟮I, M; ℝ⟯) (x : M) {A ε d : ℝ} (he : 0 < ε) (ha : 0 ≤ A)
    (hw : 0 < W x) (hs : W * W = Q + constField ε)
    (hk : normGradSqFun g Q x ≤ 4 * Q x * A)
    (hd : 2 * W x * d = ΔG g Q x - 2 * A) :
    normGradSqFun g W x ≤ A ∧ d ≤ ΔG g W x := by
  have hg : normGradSqFun g ⇑(W * W : C^∞⟮I, M; ℝ⟯) x = normGradSqFun g Q x := by
    rw [hs, normGradSqFun_def, grad_shift]
    rfl
  have hw' : W x * W x = Q x + ε := congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x) hs
  have hb : 4 * (W x) ^ 2 * normGradSqFun g W x ≤ 4 * Q x * A :=
    (grad_square g W x).symm.trans_le (hg.trans_le hk)
  have h : normGradSqFun g W x ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * (W x) ^ 2 by positivity)
    linarith only [hb, mul_nonneg he.le ha, congrArg (fun z => z * A) hw']
  have hl := scalar_square g W x
  rw [hs, Δ_g_add, show ΔG g (constField ε) x = 0 from Δ_g_const g ε x] at hl
  refine ⟨h, le_of_mul_le_mul_left ?_ hw⟩
  rw [normGradSqFun_def] at h
  linarith only [h, hl, hd]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma lower_root (g : SmoothRiemannianMetric I M)
    (H u : C^∞⟮I, M; ℝ⟯) (x : M) {B ε d : ℝ} (he : 0 < ε) (hb : u x ^ 2 ≤ B)
    (hs : H * H + u * u = constField (B + ε))
    (hd : 2 * H x * d + 2 * u x * ΔG g u x = 0) :
    normGradSqFun g H x ≤ B / ε * normGradSqFun g u x ∧
      normGradSqFun g u x ≤ H x * (d - ΔG g H x) := by
  have hg := grad_opposite g (H * H) (u * u) (B + ε) hs x
  have hh : H x * H x + u x * u x = B + ε := congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x) hs
  have h : 4 * H x ^ 2 * normGradSqFun g H x = 4 * u x ^ 2 * normGradSqFun g u x :=
    (grad_square g H x).symm.trans (hg.trans (grad_square g u x))
  have hn : 0 ≤ normGradSqFun g H x := metric_inner_self_nonneg g x _
  have hu : 0 ≤ normGradSqFun g u x := metric_inner_self_nonneg g x _
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ he]
    have hh' : ε ≤ H x ^ 2 := by linarith only [hb, hh]
    linarith only [h, mul_le_mul_of_nonneg_right hh' hn, mul_le_mul_of_nonneg_right hb hu]
  have hl : ΔG g (H * H + u * u) x = 0 := by
    rw [hs]
    exact Δ_g_const _ _ _
  rw [Δ_g_add, scalar_square, scalar_square] at hl
  rw [normGradSqFun_def] at hn ⊢
  linarith only [hl, hd, hn]

private def compareField (W H : C^∞⟮I, M; ℝ⟯) (c b : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  c • (W + constField (-b)) + (-1 : ℝ) • H

omit [T2Space M] [SigmaCompactSpace M] in
private lemma compare_laplace (g : SmoothRiemannianMetric I M)
    (W H : C^∞⟮I, M; ℝ⟯) (c b : ℝ) (x : M) :
    ΔG g (compareField W H c b) x = c * ΔG g W x - ΔG g H x := by
  rw [compareField, Δ_g_add, laplace_scale, laplace_scale, Δ_g_add,
    show ΔG g (constField (-b)) x = 0 from Δ_g_const _ _ _]
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma compare_grad (g : SmoothRiemannianMetric I M)
    (W H : C^∞⟮I, M; ℝ⟯) (c b : ℝ) (x : M) :
    normGradSqFun g (compareField W H c b) x ≤
      2 * c ^ 2 * normGradSqFun g W x + 2 * normGradSqFun g H x := by
  let f := W + constField (I := I) (M := M) (-b)
  have he : gradFun g (compareField W H c b) x =
      c • gradFun g W x + (-1 : ℝ) • gradFun g H x := by
    have hh (h : C^∞⟮I, M; ℝ⟯) (d : ℝ) :
        gradFun g ⇑(d • h : C^∞⟮I, M; ℝ⟯) x = d • gradFun g h x :=
      Geometry.Operator.gradFun_const_smul g d (h.contMDiff.mdifferentiable (by simp) x)
    have h := Geometry.Operator.gradFun_add g
      ((c • f).contMDiff.mdifferentiable (by simp) x)
      (((-1 : ℝ) • H).contMDiff.mdifferentiable (by simp) x)
    refine h.trans ?_
    rw [hh, hh, show gradFun g f x = gradFun g W x from grad_shift g W _ x]
  have h := metric_inner_self_nonneg g x (c • gradFun g W x + gradFun g H x)
  rw [normGradSqFun_def, he, normGradSqFun_def, normGradSqFun_def]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at h ⊢
  linarith only [h]

private lemma root_diff {q ε : ℝ} (hq : 0 ≤ q) (he : 0 < ε) :
    0 ≤ Real.sqrt (q + ε) - Real.sqrt ε ∧
      (Real.sqrt (q + ε) - Real.sqrt ε) ^ 2 ≤ q := by
  have h := Real.sqrt_le_sqrt (show ε ≤ q + ε by linarith only [hq])
  refine ⟨sub_nonneg.mpr h, ?_⟩
  linarith only [Real.sq_sqrt he.le, Real.sq_sqrt (add_nonneg hq he.le),
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg ε)]

private lemma positive_rate {s c w h q d f L N : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hc : 0 ≤ c) (hcs : c ≤ s) (hw : 0 ≤ w) (hwq : w ^ 2 ≤ q)
    (hv : 0 < c * w - h) (hd : d ≤ L) (hf : q ≤ h * (f - N)) :
    1 / s * w + c * d - f ≤ c * L - N := by
  have hw' : h * w ≤ s * (h * (f - N)) := calc
    _ ≤ c * w * w := mul_le_mul_of_nonneg_right (sub_pos.mp hv).le hw
    _ = c * w ^ 2 := by ring
    _ ≤ s * q := mul_le_mul hcs hwq (sq_nonneg _) hs.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hf hs.le
  have hx : 1 / s * w ≤ f - N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    apply le_of_mul_le_mul_left _ hh
    linarith only [hw']
  linarith only [hx, mul_le_mul_of_nonneg_left hd hc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma slice_root (J : Set ℝ) (ho : IsOpen J) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ (univ : Set M)))
    (hp : ∀ t ∈ J, ∀ x, 0 < f t x) :
    ∃ W : ℝ → C^∞⟮I, M; ℝ⟯,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => W p.1 p.2) (J ×ˢ (univ : Set M)) ∧
      (∀ t ∈ J, ∀ x, W t x = Real.sqrt (f t x)) ∧
      (∀ t ∈ J, ∀ x, 0 < W t x) ∧
      (∀ t ∈ J, ∀ x, W t x * W t x = f t x) := by
  classical
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Real.sqrt (f p.1 p.2)) (J ×ˢ (univ : Set M)) :=
    fun p h => (Real.contDiffAt_sqrt (hp _ h.1 _).ne').contMDiffAt.comp_contMDiffWithinAt p
      (hf p h)
  have hx (t : ℝ) (h : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (f t x)) :=
    fun x => ((hs (t,x) ⟨h, mem_univ _⟩).contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds ⟨h, mem_univ _⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  let W : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
    if h : t ∈ J then ⟨_, hx t h⟩ else 0
  have hw (t : ℝ) (h : t ∈ J) (x : M) : W t x = Real.sqrt (f t x) := by
    rw [show W t = ⟨_, hx t h⟩ from dite_eq_left h]
    rfl
  refine ⟨W, hs.congr (fun p h => hw _ h.1 _), hw, ?_, ?_⟩
  · exact fun t h x => (hw t h x).symm ▸ Real.sqrt_pos.mpr (hp t h x)
  · intro t h x
    rw [hw _ h, ← sq, Real.sq_sqrt (hp _ h x).le]

private def clock (a ε t : ℝ) := Real.sqrt (2 * (t - a) + ε) - Real.sqrt ε

private lemma clock_dt (a : ℝ) {ε r : ℝ} (he : 0 < ε) (hr : 0 ≤ r) :
    HasDerivAt (clock a ε) (1 / Real.sqrt (2 * r + ε)) (a + r) := by
  have h := (((hasDerivAt_id' (a + r)).sub_const a).const_mul 2).add_const ε
  have hp : 0 < 2 * r + ε := by positivity
  have hx : 2 * (a + r - a) + ε ≠ 0 := by simpa only [add_sub_cancel_left] using hp.ne'
  convert (h.sqrt hx).sub_const (Real.sqrt ε) using 1
  · rfl
  simp only [add_sub_cancel_left, mul_one]
  field_simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma barrier_dt (W H : ℝ → C^∞⟮I, M; ℝ⟯) (a : ℝ) {ε r : ℝ}
    (he : 0 < ε) (hr : 0 ≤ r) (x : M) {d f : ℝ}
    (hd : HasDerivAt (fun t => W t x) d (a + r))
    (hf : HasDerivAt (fun t => H t x) f (a + r)) :
    deriv (fun t => compareField (W t) (H t) (clock a ε t) (Real.sqrt ε) x) (a + r) =
      1 / Real.sqrt (2 * r + ε) * (W (a + r) x - Real.sqrt ε) +
        clock a ε (a + r) * d - f := by
  have h := ((clock_dt a he hr).mul (hd.add_const (-Real.sqrt ε))).add (hf.const_mul (-1))
  refine h.deriv.trans ?_
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma barrier_smooth {J : Set ℝ} {a ε : ℝ}
    (hp : ∀ t ∈ J, 0 < 2 * (t - a) + ε)
    (W H : ℝ → C^∞⟮I, M; ℝ⟯)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => W p.1 p.2) (J ×ˢ (univ : Set M)))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => H p.1 p.2) (J ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => compareField (W p.1) (H p.1) (clock a ε p.1) (Real.sqrt ε) p.2)
      (J ×ˢ (univ : Set M)) := by
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => 2 * (p.1 - a) + ε) :=
    (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)).add contMDiff_const
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => clock a ε p.1) (J ×ˢ (univ : Set M)) :=
    fun p h => ((Real.contDiffAt_sqrt (hp _ h.1).ne').contMDiffAt.comp_contMDiffWithinAt p
      (ht.contMDiffOn p h)).sub contMDiffWithinAt_const
  exact (hc.mul (hw.add (contMDiffOn_const (c := -Real.sqrt ε)))).add
    ((contMDiffOn_const (c := (-1 : ℝ))).mul hh)

private lemma upper_dt {W Q : ℝ → ℝ} {t ε d q : ℝ}
    (hd : HasDerivAt W d t) (hq : HasDerivAt Q q t)
    (he : ∀ᶠ s in 𝓝 t, W s * W s = Q s + ε) : 2 * W t * d = q := by
  have h := (hd.mul hd).unique ((hq.add_const ε).congr_of_eventuallyEq he)
  linarith only [h]

private lemma lower_dt {H u : ℝ → ℝ} {t b d q : ℝ}
    (hd : HasDerivAt H d t) (hq : HasDerivAt u q t)
    (he : ∀ᶠ s in 𝓝 t, H s * H s + u s * u s = b) : 2 * H t * d + 2 * u t * q = 0 := by
  have h := ((hd.mul hd).add (hq.mul hq)).unique
    ((hasDerivAt_const t b).congr_of_eventuallyEq he)
  linarith only [h]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma barrier_bounds (g : SmoothRiemannianMetric I M)
    (W H Q u : C^∞⟮I, M; ℝ⟯) (x : M) {r T B ε A d f : ℝ} (he : 0 < ε)
    (hr : r ∈ Icc 0 T) (ha : 0 ≤ A) (hu : u x ^ 2 ≤ B)
    (hq : Q x = normGradSqFun g u x)
    (hw : 0 < W x) (hh : 0 < H x)
    (hw' : W * W = Q + constField ε) (hh' : H * H + u * u = constField (B + ε))
    (hk : normGradSqFun g Q x ≤ 4 * Q x * A)
    (hd : 2 * W x * d = ΔG g Q x - 2 * A)
    (hf : 2 * H x * f + 2 * u x * ΔG g u x = 0) :
    let s := Real.sqrt (2 * r + ε)
    let c := s - Real.sqrt ε
    let V := compareField W H c (Real.sqrt ε)
    normGradSqFun g V x ≤ 4 * T * A + 2 * (B / ε) * Q x ∧
      (0 < V x → 1 / s * (W x - Real.sqrt ε) + c * d - f ≤ ΔG g V x) := by
  intro s c V
  obtain ⟨hwg, hwd⟩ := upper_root g W Q x he ha hw hw' hk hd
  obtain ⟨hhg, hhd⟩ := lower_root g H u x he hu hh' hf
  have hq' : 0 ≤ Q x := hq.symm ▸ metric_inner_self_nonneg g x _
  have hr' : 0 ≤ 2 * r := mul_nonneg (by norm_num) hr.1
  obtain ⟨hc, hc'⟩ := root_diff hr' he
  constructor
  · refine (compare_grad g W H c _ x).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hwg (show 0 ≤ 2 * c ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (show c ^ 2 ≤ 2 * T from hc'.trans (mul_le_mul_of_nonneg_left hr.2 (by norm_num))) ha
    rw [hq]
    linarith only [h₁, h₂, hhg]
  intro hv
  have hx : W x = Real.sqrt (Q x + ε) := by
    have h : W x * W x = Q x + ε := congrArg (fun z : C^∞⟮I, M; ℝ⟯ => z x) hw'
    rw [← h, ← sq, Real.sqrt_sq hw.le]
  have hy := root_diff hq' he
  rw [← hx] at hy
  rw [← hq] at hhd
  have hv' : 0 < c * (W x - Real.sqrt ε) - H x := by
    change 0 < c * (W x + -Real.sqrt ε) + -1 * H x at hv
    linarith only [hv]
  exact (positive_rate (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hr' he)) hh hc
    (sub_le_self _ (Real.sqrt_nonneg _)) hy.1 hy.2 hv' hwd hhd).trans_eq
      (compare_laplace g W H c _ x).symm

omit [SigmaCompactSpace M] in
private lemma heat_quantities {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) :
    let Q : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
      ⟨_, normGradSqFun_contMDiff (S.family.metric t) (u t).contMDiff⟩
    let A := fun t x => frobeniusSqGradVector (S.family.metric t)
      (fun y => gradFun (S.family.metric t) (u t) y) x
    ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => Q s x) (ΔG (S.family.metric t) (Q t) x - 2 * A t x) t ∧
      normGradSqFun (S.family.metric t) (Q t) x ≤ 4 * Q t x * A t x := by
  intro Q A t ht x
  by_cases he : Module.finrank ℝ E = 0
  · have : Subsingleton (TangentSpace I x) :=
      show Subsingleton E from Module.finrank_zero_iff.mp he
    have hz (s : ℝ) : Q s = constField 0 := by
      ext y
      have : Subsingleton (TangentSpace I y) :=
        show Subsingleton E from Module.finrank_zero_iff.mp he
      change normGradSqFun (S.family.metric s) (u s) y = 0
      rw [normGradSqFun_def, Subsingleton.elim (gradFun _ _ y) 0]
      simp only [map_zero]
    have ha : A t x = 0 := by
      have : IsEmpty (Fin (Module.finrank ℝ E)) := he.symm ▸ Fin.isEmpty'
      exact Finset.sum_of_isEmpty _
    simp only [hz, ha, mul_zero, sub_zero]
    constructor
    · rw [show ΔG (S.family.metric t) (constField 0) x = 0 from Δ_g_const _ _ _]
      exact hasDerivAt_const _ _
    rw [normGradSqFun_def, Subsingleton.elim (gradFun _ _ x) 0]
    simp only [map_zero, le_refl]
  have : NeZero (Module.finrank ℝ E) := ⟨he⟩
  exact ⟨rowQ_time S hS u hu hd t ht x, rowQ_bound (S.family.metric t) (u t) x⟩

omit [SigmaCompactSpace M] in
/-- Initial data enter only through the vanishing time factor of this barrier. -/
theorem native_heat_barrier {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeHeatBarrierContract S := by
  intro hS a T B ε hT he hreg u hb hu hd Q A
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) :=
    gradSq_joint S.family.metric D.regular_isOpen
      (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) Subset.rfl α i j) (fun t x => u t x) hu
  obtain ⟨W, hw, hwv, hwp, hws⟩ := slice_root D.regular D.regular_isOpen
    (fun t x => Q t x + ε) (hq.add contMDiffOn_const)
    (fun t _ x => add_pos_of_nonneg_of_pos (metric_inner_self_nonneg (S.family.metric t) x _) he)
  obtain ⟨H, hh, hhv, hhp, hhs⟩ := slice_root D.regular D.regular_isOpen
    (fun t x => B + ε - u t x ^ 2) (contMDiffOn_const.sub (hu.pow 2))
    (fun t ht x => by linarith only [hb t ht x, he])
  let J := D.regular ∩ {t : ℝ | 0 < 2 * (t - a) + ε}
  let V := fun t => compareField (W t) (H t) (clock a ε t) (Real.sqrt ε)
  have ho : IsOpen J := D.regular_isOpen.inter (isOpen_lt continuous_const (by fun_prop))
  have hj : J ⊆ D.regular := inter_subset_left
  have hsub : J ×ˢ (univ : Set M) ⊆ D.regular ×ˢ (univ : Set M) :=
    fun p h => ⟨hj h.1, h.2⟩
  have hc (r : ℝ) : clock a ε (a + r) = Real.sqrt (2 * r + ε) - Real.sqrt ε := by
    rw [clock, add_sub_cancel_left]
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) (x : M) : V (a + r) x =
      (Real.sqrt (2 * r + ε) - Real.sqrt ε) * (Real.sqrt (Q (a + r) x + ε) -
        Real.sqrt ε) - Real.sqrt (B + ε - u (a + r) x ^ 2) := by
    change clock a ε (a + r) * (W (a + r) x + -Real.sqrt ε) + -1 * H (a + r) x = _
    rw [hc, hwv _ (hreg _ hr), hhv _ (hreg _ hr)]
    ring
  have hinit (x : M) : V a x ≤ 0 := by
    have h := hv 0 ⟨le_rfl, hT.le⟩ x
    simp only [add_zero, mul_zero, zero_add, sub_self, zero_mul, zero_sub] at h
    exact h.trans_le (neg_nonpos.mpr (Real.sqrt_nonneg _))
  refine ⟨J, V, ho, hj, ?_, barrier_smooth (fun _ h => h.2) W H (hw.mono hsub)
    (hh.mono hsub), hv, ?_⟩
  · intro r hr
    refine ⟨hreg r hr, ?_⟩
    change 0 < 2 * (a + r - a) + ε
    rw [add_sub_cancel_left]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hr.1) he
  have hpoints (r : ℝ) (hr : r ∈ Icc 0 T) (x : M) :
      normGradSqFun (S.family.metric (a + r)) (V (a + r)) x ≤
          4 * T * A (a + r) x + 2 * (B / ε) * Q (a + r) x ∧
        (0 < V (a + r) x → deriv (fun t => V t x) (a + r) ≤
          ΔG (S.family.metric (a + r)) (V (a + r)) x) := by
    have ht := hreg r hr
    obtain ⟨hq', hk⟩ := heat_quantities S hS u hu hd _ ht x
    have dw := heat_slice_dt D.regular_isOpen hw ht x
    have dh := heat_slice_dt D.regular_isOpen hh ht x
    have h₁ := upper_dt dw hq' (ε := ε)
      (eventually_of_mem (D.regular_isOpen.mem_nhds ht) fun s h => hws s h x)
    have h₂ := lower_dt dh (hd _ ht x) (b := B + ε)
      (eventually_of_mem (D.regular_isOpen.mem_nhds ht) fun s h => by
        rw [hhs s h x, ← sq, sub_add_cancel])
    have h₃ := barrier_bounds (S.family.metric (a + r)) (W (a + r)) (H (a + r))
      (Q (a + r)) (u (a + r)) x he hr (rowH_nn _ _ _) (hb _ ht x) rfl
      (hwp _ ht x) (hhp _ ht x) (by ext y; exact hws _ ht y) (by
        ext y
        change H (a + r) y * H (a + r) y + u (a + r) y * u (a + r) y = B + ε
        rw [hhs _ ht y, ← sq, sub_add_cancel]) hk h₁ h₂
    have hv' := barrier_dt W H a he hr.1 x dw dh
    dsimp only [V]
    rw [hv', hc]
    exact h₃
  exact ⟨fun r hr x => (hpoints r hr x).1, hinit, fun r hr x => (hpoints r hr x).2⟩

end DifferentialGeometry.PDE.RicciFlow
end
