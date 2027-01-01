/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit
import RicciFlow.Analysis.Complex.CanonicalPotentialTimeEvolution

/-! # Freezing the comparison metric in the affine potential -/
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

/-- Proper potential and speed on the original source. The reference density
contributes an arbitrary time independent logarithmic offset. -/
def nativeAffinePotentialPath {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (s T : ℝ)
    (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  let g := S.family.metric
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  Ioo s T ⊆ D.regular ∧
  (∀ t ∈ Ioo s T, CanonicalKahler.Hermitian (g t) ∧
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm (g t)) = 0) ∧
  (∀ Y ∈ ({φ, v} : Set (ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)),
    ContinuousOn (fun p : ℝ × M => Y p.1 p.2) (Ico s T ×ˢ (univ : Set M)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Y p.1 p.2) (Ioo s T ×ˢ univ)) ∧
  (∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => φ r x) (v t x) t) ∧
  (∃ q : SmoothRiemannianMetric 𝓘(ℝ, E) M, ∃ H : M → ℝ,
    ∀ t ∈ Ioo s T, ∀ x, v t x = 2 * Real.log (riemannianVolumeDensity q (g t) x) + H x) ∧
  (∃ A χ : DifferentialForm 𝓘(ℝ, E) M 2, ∀ t ∈ Ioo s T,
    ComplexManifold.canonicalFundamentalForm (g t) =
      A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico s T, ∀ x, |φ t x| ≤ C) ∧
  ∀ b ∈ Ioo s T, ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc s b, ∀ x, |v r x| ≤ K

/-- Only the last term is frozen. -/
def nativeFrozenPotential (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (b r : ℝ) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  (b - r) • v r + φ r - φ b

/-- Exact differential identities on the original flow, with the correct
uniform quantifier on the initial cap and a terminal value only on W. -/
def nativeFrozenPotentialContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s T B : ℝ) (φ v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
    let g := S.family.metric
    let F := nativeFrozenPotential φ v
    let n : ℝ := Module.finrank ℂ E
    s < T → 0 ≤ B → nativeAffinePotentialPath S s T φ v →
    (∀ b ∈ Ioo s T, nativeBoundedTrial s b T (F b) ∧ (∀ x, F b b x = 0) ∧
      ∀ r ∈ Ioc s b, ∀ x,
        deriv (fun t => F b t x) r = -2 * (b - r) * metricScalarAt (g r) x ∧
        ΔG (g r) (F b r) x = 2 * n - 2 * (b - r) * metricScalarAt (g r) x -
          2 * nativeMixedTrace (g r) (g b) x) ∧
    (∃ L : ℝ, ∀ b ∈ Ioo s T, ∀ x, F b s x + B * (b - s) ^ 2 ≤ L) ∧
    ∀ (x : M) (l : ℝ), Tendsto (fun b => φ b x) (𝓝[<] T) (𝓝 l) →
      Tendsto (fun b => F b s x + B * (b - s) ^ 2) (𝓝[<] T)
        (𝓝 ((T - s) * v s x + φ s x - l + B * (T - s) ^ 2))

open ComplexManifold Tensor0SBundle
open private trace_eq_orthonormal_sum from
  RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
local notation "II" => 𝓘(ℝ, E)
local notation "FunM" => C^∞⟮II, M; ℝ⟯
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)
variable {D : RealTimeInterval} {s T : ℝ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_value {φ v : ℝ → C^∞⟮II, M; ℝ⟯} (b r : ℝ) (x : M) :
    nativeFrozenPotential (E := E) φ v b r x = (b - r) * v r x + φ r x - φ b x := rfl

private lemma frozen_time (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → C^∞⟮II, M; ℝ⟯} (hS : IsSolutionOn S)
    (hp : nativeAffinePotentialPath S s T φ v)
    (b r : ℝ) (hr : r ∈ Ioo s T) (x : M) :
    deriv (fun t => nativeFrozenPotential (E := E) φ v b t x) r =
      -2 * (b - r) * metricScalarAt (S.family.metric r) x := by
  obtain ⟨q, H, hH⟩ := hp.2.2.2.2.1
  have hρ := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q (hp.1 hr) x
  have hne := (riemannianVolumeDensity_pos q (S.base.metric r) x).ne'
  have hv : HasDerivAt (fun t => v t x) (-2 * S.scalar r x) r := by
    have hd := (((hρ.log hne).const_mul 2).add_const (H x))
    rw [mul_div_cancel_right₀ _ hne, mul_neg, ← neg_mul] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact hH t ht x
  have ht := ((((hasDerivAt_id' r).const_sub b).mul hv).add
    (hp.2.2.2.1 r hr x)).sub_const (φ b x)
  change deriv (fun t => (b - t) * v t x + φ t x - φ b x) r =
    -2 * (b - r) * S.scalar r x
  refine ht.deriv.trans ?_
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_scalar (g : SmoothRiemannianMetric II M) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x))
    (ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    metricScalarAt g x = ∑ i, metricRicciAt g x (vec2 (e i) (e i)) := by
  rw [metricScalarAt, metricTracePair0SAt_eq_sum_basis g e _
    (metricInverseInBasis_of_orthonormal g e ho)]
  simp [identityInvMetric, diagonalInvMetric]

private def frozen_form (u : FunM) : DifferentialForm II M 2 :=
  manifoldDdc JJ u u.contMDiff

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_form_add (u w : FunM) :
    frozen_form (u + w) = frozen_form u + frozen_form w :=
  manifoldDdc_add JJ u.contMDiff w.contMDiff (u + w).contMDiff

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_form_mul (u : FunM) (c : ℝ) :
    frozen_form (c • u) = c • frozen_form u :=
  manifoldDdc_smul JJ c u.contMDiff (c • u).contMDiff

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_form_diff (φ v : ℝ → FunM) (b r : ℝ) :
    frozen_form (nativeFrozenPotential φ v b r) + frozen_form (φ b) =
      (b - r) • frozen_form (v r) + frozen_form (φ r) := by
  rw [← frozen_form_add, nativeFrozenPotential, sub_add_cancel,
    frozen_form_add, frozen_form_mul]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_ddc (u : FunM) :
    DifferentialForm.exteriorDerivative (canonicalDC u) = frozen_form u := by
  unfold frozen_form manifoldDdc
  rw [eq_manifoldDc_of_apply JJ u.contMDiff (canonicalDC_apply u)]

private lemma frozen_form_time (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → FunM} (hp : nativeAffinePotentialPath S s T φ v)
    (r : ℝ) (hr : r ∈ Ioo s T) (x : M) (u : TangentSpace II x) :
    HasDerivAt (fun t => frozen_form (φ t) x ![u, JJ x u])
      (frozen_form (v r) x ![u, JJ x u]) r := by
  obtain ⟨a, ha, har⟩ := exists_between hr.1
  obtain ⟨b, hrb, hb⟩ := exists_between hr.2
  have hsub : Icc a b ⊆ Ioo s T := Icc_subset_Ioo ha hb
  have hs := (hp.2.2.1 φ (by simp)).2.mono (prod_mono_left hsub)
  have hd := FCapacityPotentialTimeEvolution.manifoldDdcTimeDerivative E M
    (fun t => φ t) (fun t => (φ t).contMDiff) (v r) (v r).contMDiff a b r
    (har.trans hrb) ⟨har.le, hrb.le⟩ hs
    (fun y => (hp.2.2.2.1 r hr y).hasDerivWithinAt) x u (JJ x u)
  exact hd.hasDerivAt (Icc_mem_nhds har hrb)

private lemma frozen_diagonal (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → FunM} (hS : IsSolutionOn S) (hp : nativeAffinePotentialPath S s T φ v)
    (b r : ℝ) (hb : b ∈ Ioo s T) (hr : r ∈ Ioo s T) (x : M) (u : TangentSpace II x) :
    frozen_form (nativeFrozenPotential φ v b r) x ![u, JJ x u] =
      (S.family.metric r).inner x u u -
      2 * (b - r) * S.ricciAt r x (vec2 u u) - (S.family.metric b).inner x u u := by
  obtain ⟨A, χ, hA⟩ := hp.2.2.2.2.2.1
  let Q (β : DifferentialForm II M 2) := β x ![u, JJ x u]
  have ha (t : ℝ) (ht : t ∈ Ioo s T) :
      (S.family.metric t).inner x u u = Q A + t * Q χ + Q (frozen_form (φ t)) := by
    have hh := (hp.2.1 t ht).1
    change _ = (A + t • χ + frozen_form (φ t)) x ![u, JJ x u]
    unfold frozen_form
    rw [← hA t ht, canonicalFundamentalForm_apply _ hh, hh]
  have hd : HasDerivAt (fun t => (S.family.metric t).inner x u u)
      (Q χ + Q (frozen_form (v r))) r := by
    have hq : HasDerivAt (fun t => Q A + t * Q χ) (Q χ) r := by
      simpa using (((hasDerivAt_id' r).mul_const (Q χ)).const_add (Q A))
    apply (hq.add (frozen_form_time S hp r hr x u)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using ha t ht
  have hu : Q χ + Q (frozen_form (v r)) = -2 * S.ricciAt r x (vec2 u u) :=
    hd.unique (metricDerivAt S hS ⟨r, hp.1 hr⟩ x u u)
  have hq : Q (frozen_form (nativeFrozenPotential φ v b r)) + Q (frozen_form (φ b)) =
      (b - r) * Q (frozen_form (v r)) + Q (frozen_form (φ r)) :=
    congrArg Q (frozen_form_diff φ v b r)
  change Q (frozen_form (nativeFrozenPotential φ v b r)) = _
  rw [ha r hr, ha b hb]
  linear_combination hq + (b - r) * hu

open private mixed_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeMixedTraceLimit

private lemma frozen_lap (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → FunM} (hS : IsSolutionOn S) (hp : nativeAffinePotentialPath S s T φ v)
    (b r : ℝ) (hb : b ∈ Ioo s T) (hr : r ∈ Ioo s T) (x : M) :
    ΔG (S.family.metric r) (nativeFrozenPotential φ v b r) x =
      2 * (Module.finrank ℂ E : ℝ) - 2 * (b - r) * metricScalarAt (S.family.metric r) x -
      2 * nativeMixedTrace (S.family.metric r) (S.family.metric b) x := by
  let g := S.family.metric r
  let k := S.family.metric b
  let F := nativeFrozenPotential φ v b r
  let e := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  obtain ⟨hg, hc⟩ := hp.2.1 r hr
  have hi : nativeMixedTrace g g x = (Module.finrank ℂ E : ℝ) :=
    complexTrace_canonicalFundamentalForm g hg x
  have hs : ΔG g F x =
      ∑ i, frozen_form F x ![e i, JJ x (e i)] := by
    rw [laplacian_canonicalDC g hg hc, frozen_ddc]
    unfold MixedTrace.complexTrace MixedTrace.realTrace
    rw [trace_eq_orthonormal_sum g x e ho, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Finset.sum_congr rfl fun i _ =>
      MixedTrace.inner_raisedEndomorphism g (frozen_form F) x (e i) (e i)
  rw [← hi, mixed_sum g g hg x e ho, mixed_sum g k (hp.2.1 b hb).1 x e ho,
    frozen_scalar g x e ho, hs]
  have he (i) := frozen_diagonal S hS hp b r hb hr x (e i)
  unfold F
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i, g.inner x (e i) (e i)) -
    2 * (b - r) * (∑ i, metricRicciAt g x (vec2 (e i) (e i))) -
    (∑ i, k.inner x (e i) (e i)) = _
  ring

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma frozen_bound (φ v : ℝ → FunM) {b r K C : ℝ} (x : M)
    (hbr : r ≤ b) (hbt : b ≤ T) (hr : s ≤ r)
    (hv : |v r x| ≤ K) (hu : |φ r x| ≤ C) (hb : |φ b x| ≤ C) :
    |nativeFrozenPotential φ v b r x| ≤ (T - s) * K + C + C := by
  rw [frozen_value]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hu)) hb)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbr)]
  exact mul_le_mul (sub_le_sub hbt hr) hv (abs_nonneg _)
    (sub_nonneg.mpr ((hr.trans hbr).trans hbt))

private lemma frozen_trial (S : SolutionOn (I := II) (M := M) D)
    {φ v : ℝ → FunM} (hp : nativeAffinePotentialPath S s T φ v)
    (b : ℝ) (hb : b ∈ Ioo s T) :
    nativeBoundedTrial s b T (nativeFrozenPotential φ v b) := by
  obtain ⟨hφ, hφ'⟩ := hp.2.2.1 φ (by simp)
  obtain ⟨hv, hv'⟩ := hp.2.2.1 v (by simp)
  have hsub : Icc s b ⊆ Ico s T := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hc := (φ b).contMDiff.comp
    (contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod II) II ∞ (Prod.snd : ℝ × M → M))
  refine ⟨?_, ?_, ?_⟩
  · exact ((((continuousOn_const.sub continuousOn_fst).mul hv).add hφ).sub
      hc.continuous.continuousOn).mono (prod_mono_left hsub)
  · exact (((contMDiffOn_const.sub contMDiffOn_fst).mul hv').add hφ').sub hc.contMDiffOn
  obtain ⟨C, _, hC⟩ := hp.2.2.2.2.2.2.1
  obtain ⟨K, _, hK⟩ := hp.2.2.2.2.2.2.2 b hb
  exact ⟨(T - s) * K + C + C, fun r hr x => frozen_bound φ v x hr.2 hb.2.le hr.1
    (hK r hr x) (hC r (hsub hr) x) (hC b ⟨hb.1.le, hb.2⟩ x)⟩

/-- The speed bound needed at s can be taken from one proper interval.
The proper trial bound is allowed to vary with its frozen endpoint. -/
theorem native_frozen_potential (S : SolutionOn (I := II) (M := M) D) :
    nativeFrozenPotentialContract S := by
  intro hS s T B φ v g F n hst hB hp
  refine ⟨fun b hb => ⟨frozen_trial S hp b hb, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp [F, frozen_value]
  · intro r hr x
    have hrt : r ∈ Ioo s T := ⟨hr.1, hr.2.trans_lt hb.2⟩
    exact ⟨frozen_time S hS hp b r hrt x, frozen_lap S hS hp b r hb hrt x⟩
  · obtain ⟨c, hc⟩ := exists_between hst
    obtain ⟨C, _, hC⟩ := hp.2.2.2.2.2.2.1
    obtain ⟨K, _, hK⟩ := hp.2.2.2.2.2.2.2 c hc
    refine ⟨(T - s) * K + C + C + B * (T - s) ^ 2, fun b hb x => ?_⟩
    have h := frozen_bound φ v x hb.1.le hb.2.le le_rfl
      (hK s (left_mem_Icc.mpr hc.1.le) x) (hC s ⟨le_rfl, hst⟩ x) (hC b ⟨hb.1.le, hb.2⟩ x)
    exact add_le_add ((le_abs_self _).trans h) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hb.1.le) (sub_le_sub hb.2.le le_rfl) _) hB)
  intro x l hl
  have h : Tendsto (fun b => b - s) (𝓝[<] T) (𝓝 (T - s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const s)
  exact (((h.mul_const (v s x)).add_const (φ s x)).sub hl).add ((h.pow 2).const_mul B)

end DifferentialGeometry.PDE.RicciFlow
end
