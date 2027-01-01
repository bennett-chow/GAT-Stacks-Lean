/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorVariance
import RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution

/-! # Uniform first-order heat expansion for compact smooth data -/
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

/-- Bounded caloric field with its actual continuous initial trace. -/
def nativeCompactStart {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (s b d : ℝ)
    (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  HasCompactSupport h ∧ nativeInteriorHeat S s d u ∧
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s b ×ˢ (univ : Set M)) ∧
    (∀ x, u s x = h x) ∧ ∃ B : ℝ, ∀ r ∈ Ioc s b, ∀ x, |u r x| ≤ B

/-- First-order expansion in the source metric, uniformly on the open carrier. -/
def nativeFirstExpansionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d K : ℝ, s < b → b < d → s ∈ D.regular → Ioo s d ⊆ D.regular →
    0 ≤ K → slabLogLaplacian S s (b - s) →
    (∀ r ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x) →
    ∀ h u, nativeCompactStart S s b d h u →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Ioc s b, t - s < δ → ∀ x,
          |u t x - h x - (t - s) * ΔG (S.family.metric s) h x| ≤ ε * (t - s)

open DifferentialGeometry.Analysis
open private laplacian_jointContinuousOn from RicciFlow.Analysis.Sobolev.CovectorWeakNormSubsolution
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private lemma compact_laplace_continuous (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (h : Sc) :
    ContinuousOn (fun p : ℝ × M => ΔG (S.family.metric p.1) h p.2)
      (D.regular ×ˢ (univ : Set M)) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hz : CovectorWeakNorm.JointSmoothOn D.regular S.family.metric (fun _ => 0) := by
    refine ⟨fun z i j =>
      hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) Subset.rfl z i j, ?_⟩
    exact ((contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] ℝ)).comp
      contMDiff_snd).contMDiffOn
  exact laplacian_jointContinuousOn S.family.metric _ D.regular_isOpen hz (fun _ => h)
    (h.contMDiff.comp contMDiff_snd).contMDiffOn

omit [SigmaCompactSpace M] in
private lemma laplace_off (g : SmoothRiemannianMetric I M) (h : Sc) {x : M}
    (hx : x ∉ tsupport h) : ΔG g h x = 0 := by
  have he : (h : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact (Δ_g_congr_of_eventuallyEq _ h.contMDiff contMDiff_const he).trans (Δ_g_const _ _ _)

omit [SigmaCompactSpace M] in
private lemma compact_residual (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s : ℝ} (hs : s ∈ D.regular) (h : Sc) (hh : HasCompactSupport h) :
    let g := S.family.metric
    let k : Sc := ⟨_, Δ_g_contMDiff (g s) h⟩
    ∃ N : ℝ, 0 ≤ N ∧ (∀ x, |h x| ≤ N ∧ |k x| ≤ N) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, s < t → t - s < δ → ∀ x,
          |ΔG (g t) h x + (t - s) * ΔG (g t) k x - k x| ≤ ε := by
  intro g k
  have hk : tsupport k ⊆ tsupport h := by
    apply closure_minimal _ (isClosed_tsupport h)
    intro x hx
    by_contra he
    exact hx (laplace_off (g s) h he)
  have hc : IsCompact (tsupport h) := hh
  obtain ⟨A, ha⟩ := hc.exists_bound_of_continuousOn h.contMDiff.continuous.continuousOn
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn k.contMDiff.continuous.continuousOn
  let N := max 0 (max A B)
  have hn : 0 ≤ N := le_max_left _ _
  refine ⟨N, hn, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport h
    · simp only [← Real.norm_eq_abs]
      exact ⟨(ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hb x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport (mt (@hk x) hx),
      abs_zero]
    exact ⟨hn, hn⟩
  intro ε he
  let R := fun t x => ΔG (g t) h x + (t - s) * ΔG (g t) k x - k x
  have hr : ContinuousOn (fun p : ℝ × M => R p.1 p.2) (D.regular ×ˢ (univ : Set M)) :=
    ((compact_laplace_continuous S hS h).add ((continuous_fst.sub continuous_const).continuousOn.mul
      (compact_laplace_continuous S hS k))).sub
        (k.contMDiff.continuous.comp continuous_snd).continuousOn
  have hev : ∀ᶠ t in 𝓝 s, ∀ x ∈ tsupport h, |R t x| < ε := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    have hp := hr.continuousAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds (show (s, x) ∈ _ from ⟨hs, mem_univ _⟩))
    have hx0 : R s x = 0 := by
      unfold R
      rw [sub_self, zero_mul, add_zero, show k x = ΔG (g s) h x from rfl, sub_self]
    exact hp.abs.eventually (gt_mem_nhds (show |R s x| < ε by rwa [hx0, abs_zero]))
  obtain ⟨δ, hd, hd'⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hd, fun t ht hδ x => ?_⟩
  by_cases hx : x ∈ tsupport h
  · exact (hd' (show t ∈ Metric.ball s δ by
      rwa [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]) x hx).le
  rw [laplace_off _ h hx, laplace_off _ k (mt (@hk x) hx),
    image_eq_zero_of_notMem_tsupport (mt (@hk x) hx), mul_zero, add_zero, sub_zero, abs_zero]
  exact he.le

/-- Compare both signs of the error with barriers of arbitrarily
small slope. Time differentiation of the moving Laplacian is unnecessary. -/
theorem native_first_expansion (S : SolutionOn (I := I) (M := M) D) :
    nativeFirstExpansionContract S := by
  intro hS s b d K hsb hbd hs hr hk hl hR h u hu ε he
  obtain ⟨hh, ⟨hf, hd⟩, hcont, h0, B, hB⟩ := hu
  let g := S.family.metric
  let k : Sc := ⟨_, Δ_g_contMDiff (g s) h⟩
  obtain ⟨N, hn, hv, hres⟩ := compact_residual S hS hs h hh
  obtain ⟨δ, hδ, hsmall⟩ := hres ε he
  refine ⟨δ, hδ, ?_⟩
  intro t ht hdt x
  have hm : Ioc s t ⊆ Ioc s b := Ioc_subset_Ioc_right ht.2
  have hj : Ioc s t ⊆ Ioo s d := fun _ h' => ⟨h'.1, (hm h').2.trans_lt hbd⟩
  have hl' : slabLogLaplacian S s (t - s) := by
    obtain ⟨L, C, hL, hp, hcost⟩ := hl
    exact ⟨L, C, hL, hp, fun r h' => hcost r ⟨h'.1, h'.2.trans (sub_le_sub_right ht.2 _)⟩⟩
  have bound (σ : ℝ) (hσ : |σ| = 1) :
      σ * (u t x + -1 * h x + -(t - s) * k x) + -(ε * (t - s)) ≤ 0 := by
    let V : ℝ → Sc := fun r =>
      σ • (u r + (-1 : ℝ) • h + (-(r - s)) • k) + ContMDiffMap.const (-(ε * (r - s)))
    have hc : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc s t ×ˢ (univ : Set M)) :=
      (continuousOn_const.mul (((hcont.mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)).add
        (continuous_const.mul (h.contMDiff.continuous.comp continuous_snd)).continuousOn).add
        ((continuous_fst.sub continuous_const).neg.mul
          (k.contMDiff.continuous.comp continuous_snd)).continuousOn)).add
        (continuous_const.mul (continuous_fst.sub continuous_const)).neg.continuousOn
    have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => V p.1 p.2) (Ioo s d ×ˢ (univ : Set M)) :=
      (contMDiffOn_const.mul ((hf.add
        (contMDiff_const.mul (h.contMDiff.comp contMDiff_snd)).contMDiffOn).add
        ((contMDiff_fst.sub contMDiff_const).neg.mul
          (k.contMDiff.comp contMDiff_snd)).contMDiffOn)).add
        (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const)).neg.contMDiffOn
    refine native_bounded_comparison S hS s t K (B + N + (b - s) * N) (Ioo s d)
      ht.1 hs hk isOpen_Ioo hr hj hl' (fun r h' => hR r (hm h')) V hc hw ?_ ?_ ?_ x
    · intro y
      change σ * (u s y + -1 * h y + -(s - s) * k y) + -(ε * (s - s)) ≤ 0
      simp [h0]
    · intro r h' y
      have hpos := sub_nonneg.mpr h'.1.le
      change σ * (u r y + -1 * h y + -(r - s) * k y) + -(ε * (r - s)) ≤ B + N + (b - s) * N
      refine (add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg he.le hpos))).trans
        ((le_abs_self _).trans ?_)
      rw [abs_mul, hσ, one_mul, neg_one_mul, ← sub_eq_add_neg, neg_mul, ← sub_eq_add_neg]
      refine (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (hB _ (hm h') y) (hv y).1)) ?_)
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul (sub_le_sub_right (hm h').2 _) (hv y).2 (abs_nonneg _)
        (sub_nonneg.mpr hsb.le)
    intro r h' y
    have hz := (hasDerivAt_id' r).sub_const s
    have hder := ((((hd r (hj h') y).add_const (-1 * h y)).add
      (hz.neg.mul_const (k y))).const_mul σ).add (hz.const_mul ε).neg
    have hval : deriv (fun a => V a y) r =
        σ * (ΔG (g r) (u r) y + -1 * k y) + -(ε * 1) := hder.deriv
    rw [hval]
    unfold V
    rw [Δ_g_add, laplace_scale, Δ_g_add, Δ_g_add, laplace_scale, laplace_scale, Δ_g_const]
    have hx := le_abs_self (σ * (ΔG (g r) h y + (r - s) * ΔG (g r) k y - k y))
    rw [abs_mul, hσ, one_mul] at hx
    have hp := hx.trans (hsmall r h'.1 ((sub_le_sub_right h'.2 s).trans_lt hdt) y)
    dsimp only [g] at hp ⊢
    linarith only [hp]
  change |u t x - h x - (t - s) * k x| ≤ _
  exact abs_le.mpr ⟨by linarith only [bound (-1) (by simp)],
    by linarith only [bound 1 (by simp)]⟩

end DifferentialGeometry.PDE.RicciFlow
end
