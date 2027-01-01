/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointClocks
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.RankSpreading

/-! # Strict positivity by compact annuli -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.Parabolic

/-- On the preconnected regular manifold a nonnegative smooth conjugate
solution which is positive somewhere on each slice is positive everywhere.
The scalar curvature need not be bounded on the entire manifold. -/
def nativeAdjointPositivityContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  PreconnectedSpace M → ∀ D : RealTimeInterval, MetricFamilySmoothOn D g →
    ∀ a T : ℝ, Ioo a T ⊆ D.regular →
    ∀ f : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
        (Ioo a T ×ˢ univ) →
      (∀ t ∈ Ioo a T, ∀ x, 0 ≤ f t x) →
      (∀ t ∈ Ioo a T, ∃ x, 0 < f t x) →
      (∀ t ∈ Ioo a T, ∀ x, HasDerivAt (fun s => f s x)
        (metricScalarAt (g t) x * f t x - laplacian (LeviCivita (g t)) (g t) (f t) x) t) →
      ∀ t ∈ Ioo a T, ∀ x, 0 < f t x

open private exists_uniform_lower_bound_near_terminal_time from
  DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.RankSpreading

omit [SigmaCompactSpace M] [T2Space M] in
private lemma compare_on_annulus
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T : ℝ} (hT : 0 < T) {K : Set M} (hK : IsCompact K) (hne : K.Nonempty)
    (u v : ℝ → M → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ K))
    (hut : ∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Icc 0 T, ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2))
    (hi : ∀ x ∈ K, v 0 x ≤ u 0 x)
    (hb : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier K, v t x ≤ u t x)
    (hs : ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      -C * u t x ≤ parabolicOperatorWithDrift G T (fun _ _ => 0) u t x)
    (hf : ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      parabolicOperatorWithDrift G T (fun _ _ => 0) v t x ≤ -C * v t x) :
    ∀ x ∈ K, v T x ≤ u T x := by
  let X : ℝ → (x : M) → TangentSpace I x := fun _ _ => 0
  let w := fun t x => u t x - v t x
  have hvt (t : ℝ) (x : M) : DifferentiableAt ℝ (fun s => v s x) t := by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun s => v s x) :=
      hv.comp (contMDiff_id.prodMk contMDiff_const)
    exact h.contDiff.differentiable (by simp) t
  have hvs (t : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (v t) :=
    hv.comp (contMDiff_const.prodMk contMDiff_id)
  have hws (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ) ∞ (w t) :=
    (hus t ht).sub (hvs t)
  have hh := strict_barrier_on_compact_set G T hT.le X hK hne w
    (hu.sub hv.continuous.continuousOn) (fun x hx => sub_nonneg.mpr (hi x hx))
    (fun t ht x hx => sub_nonneg.mpr (hb t ht x hx))
    (fun t ht _ x _ => ((hut t ht x).sub (hvt t x)).differentiableWithinAt)
    (fun t ht _ x _ => (hws t ht).mdifferentiable (by simp) x)
    (fun t ht _ x _ => gradientFun_mdiffAt (G.metric t) (hws t ht) x)
  have hneg : ∀ t ∈ Icc 0 T, 0 < t → ∀ x ∈ interior K, w t x < 0 →
      0 ≤ parabolicOperatorWithDrift G T X w t x := by
    intro t ht _ x hx hw
    have he := parabolic_sub G T X u v t x (hut t ht x).differentiableWithinAt
      (hvt t x).differentiableWithinAt ((hus t ht).mdifferentiable (by simp))
      ((hvs t).mdifferentiable (by simp)) (gradientFun_mdiffAt (G.metric t) (hus t ht) x)
      (gradientFun_mdiffAt (G.metric t) (hvs t) x)
    unfold w
    rw [he]
    exact sub_nonneg.mpr ((hf t ht x (interior_subset hx)).trans
      ((mul_le_mul_of_nonpos_left (sub_neg.mp hw).le (neg_nonpos.mpr hC)).trans
        (hs t ht x (interior_subset hx))))
  exact fun x hx => sub_nonneg.mp (hh hneg T ⟨hT.le, le_rfl⟩ x hx)

omit [SigmaCompactSpace M] [T2Space M] in
private lemma annular_edge {ρ : M → ℝ} (hρ : Continuous ρ) {r R : ℝ} {x : M}
    (hx : x ∈ frontier {y | r ≤ ρ y ∧ ρ y ≤ R}) (hl : r ≤ ρ x) (hr : ρ x ≤ R) :
    ρ x = r ∨ ρ x = R := by
  by_contra! h
  have hm : x ∈ ρ ⁻¹' Ioo r R := ⟨hl.lt_of_ne h.1.symm, hr.lt_of_ne h.2⟩
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_Ioo.preimage hρ).mem_nhds hm) (fun _ hy => ⟨hy.1.le, hy.2.le⟩)))

omit [SigmaCompactSpace M] in
private lemma terminal_positive [PreconnectedSpace M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn D G.metric) {T : ℝ} (hT : 0 < T)
    (hreg : Icc 0 T ⊆ D.regular)
    (hconn : ∀ t ∈ Icc 0 T, G.connection t = LeviCivita (G.metric t))
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hut : ∀ t ∈ Icc 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Icc 0 T, ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u t x)
    (hP : ∀ t ∈ Icc 0 T, ∀ x, parabolicOperatorWithDrift G T (fun _ _ => 0) u t x =
      -metricScalarAt (G.metric t) x * u t x)
    (hex : ∃ x, 0 < u T x) : ∀ x, 0 < u T x := by
  let S := {x | 0 < u T x}
  have ho : IsOpen S := isOpen_lt continuous_const (hus T ⟨hT.le, le_rfl⟩).continuous
  have hcl : closure S ⊆ S := by
    intro a ha
    obtain ⟨V, hV, haV, _, _, hprop⟩ :=
      SmoothBumpFunction.exists_annulus_neighborhood (I := I) a
        (univ_mem : (univ : Set M) ∈ 𝓝 a)
    obtain ⟨x, hx, hpos⟩ := mem_closure_iff.mp ha V hV haV
    by_cases hxa : x = a
    · exact hxa ▸ hpos
    obtain ⟨ρ, r, R, hρ, _, _, hrR, hK, _, hra, haR, hinner, hgrad⟩ :=
      hprop x hx a haV hxa S (ho.mem_nhds hpos)
    let K := {y | r ≤ ρ y ∧ ρ y ≤ R}
    let L := {y | ρ y = r}
    have haK : a ∈ K := ⟨hra, haR.le⟩
    have hLK : L ⊆ K := by
      intro z hz
      exact ⟨le_of_eq (Eq.symm hz), le_trans (le_of_eq hz) hrR.le⟩
    have hL := hK.of_isClosed_subset (isClosed_eq hρ.continuous continuous_const) hLK
    obtain ⟨δ, η, hδ, hη, hl⟩ := exists_uniform_lower_bound_near_terminal_time hL hT.le u
      (hu.mono (Set.prod_mono Subset.rfl (subset_univ L))) (fun z hz => hinner z hz)
    have hRc := hG.metricScalar_continuousOn.mono (Set.prod_mono hreg (subset_univ K))
    obtain ⟨p, _, hp⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
      ⟨(T, a), ⟨hT.le, le_rfl⟩, haK⟩ hRc
    let C := max 0 (metricScalarAt (G.metric p.1) p.2)
    have hgd := G.gradient_norm_sq_continuousOn hG hreg hρ
    have hheat := G.heatOperatorWithDrift_continuousOn hG hreg
      (uniqueDiffOn_Icc hT) hconn (fun _ _ => 0) hρ (by
        simp only [driftTerm_zero_drift]
        exact continuousOn_const)
    have hsub := Set.prod_mono (Subset.rfl : Icc 0 T ⊆ Icc 0 T) (subset_univ K)
    obtain ⟨v, hv, hi, hb, hout, hearly, hfin, hf⟩ :=
      exists_annular_parabolic_subsolution G le_rfl hT le_rfl (fun _ _ => 0) ρ hρ hrR hK
        (hgd.mono hsub) (fun q _ z hz => hgrad (G.metric q) z hz)
        (hheat.mono hsub) (c := C) hδ hη
    have hedge : ∀ q ∈ Icc 0 T, ∀ z ∈ frontier K, v q z ≤ u q z := by
      intro q hq z hz
      have hzK : z ∈ K := hK.isClosed.frontier_subset hz
      rcases annular_edge hρ.continuous hz hzK.1 hzK.2 with hr | hR
      · rcases le_or_gt q (T - δ) with he | he
        · exact (hearly q hq he z hzK).trans (hn q hq z)
        exact (hb q hq z hzK).le.trans (hl q hq he z hr)
      exact (hout q hq z hzK hR).trans (hn q hq z)
    refine (hfin a haK haR).trans_le (compare_on_annulus G hT hK ⟨a, haK⟩ u v C
      (le_max_left _ _) (hu.mono hsub) hut hus hv
      (fun z hz => (hi z hz).trans (hn 0 ⟨le_rfl, hT.le⟩ z)) hedge ?_ hf a haK)
    intro q hq z hz
    rw [hP q hq]
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg ((hp (show (q, z) ∈ Icc 0 T ×ˢ K from ⟨hq, hz⟩)).trans
        (le_max_right _ _))) (hn q hq z)
  have he : S = univ := IsClopen.eq_univ ⟨isClosed_of_closure_subset hcl, ho⟩ hex
  exact fun x => show x ∈ S from he.symm ▸ mem_univ x

open private reversedInterval from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

omit [SigmaCompactSpace M] in
/-- Reflect on a proper interval ending in the requested slice, then use the
annulus argument on that same slice. -/
theorem native_adjoint_positivity (g : ℝ → SmoothRiemannianMetric I M) :
    nativeAdjointPositivityContract g := by
  intro hconn D hg a T hreg f hf hn hex hp t ht x
  obtain ⟨c, htc, hc⟩ := exists_between ht.2
  let d := c - t
  have hd : 0 < d := sub_pos.mpr htc
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨fun r => g (c - r), fun r => LeviCivita (g (c - r)),
      fun r => LeviCivita_isMetricCompatible (g (c - r))⟩
  have hG : MetricFamilySmoothOn (reversedInterval D c) G.metric :=
    hg.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ hr => hr) (fun _ hr => hr)
  have hm (r : ℝ) (hr : r ∈ Icc 0 d) : c - r ∈ Ioo a T :=
    ⟨ht.1.trans_le (le_sub_comm.mpr hr.2), (sub_le_self _ hr.1).trans_lt hc⟩
  let u := fun r => f (c - r)
  have hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 d ×ˢ univ) :=
    hf.continuousOn.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun p h => ⟨hm _ h.1, h.2⟩)
  have hus (r : ℝ) (hr : r ∈ Icc 0 d) : ContMDiff I 𝓘(ℝ) ∞ (u r) := by
    intro y
    have h := hf.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (c - r, y) ∈ Ioo a T ×ˢ (univ : Set M) from ⟨hm r hr, mem_univ y⟩))
    exact h.comp y ((contMDiffAt_const (c := c - r)).prodMk contMDiffAt_id)
  have hut (r : ℝ) (hr : r ∈ Icc 0 d) (y : M) : HasDerivAt (fun s => u s y)
      (laplacian (G.connection r) (G.metric r) (u r) y -
        metricScalarAt (G.metric r) y * u r y) r := by
    have hh := (hp _ (hm r hr) y).comp r ((hasDerivAt_id' r).const_sub c)
    simp only [Function.comp_def, mul_neg_one, neg_sub] at hh
    exact hh
  have he : ∃ y, 0 < u d y := by simpa only [u, d, sub_sub_cancel] using hex t ht
  have hP : ∀ r ∈ Icc 0 d, ∀ y,
      parabolicOperatorWithDrift G d (fun _ _ => 0) u r y =
        -metricScalarAt (G.metric r) y * u r y := by
    intro r hr y
    rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
      heatOperator_eq_laplacianAt, (hut r hr y).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hd r hr)]
    unfold laplacianAt
    rw [sub_right_comm, sub_self, zero_sub, neg_mul]
  have hh := terminal_positive G hG hd (fun r hr => hreg (hm r hr)) (fun _ _ => rfl)
    u hu (fun r hr y => (hut r hr y).differentiableAt) hus
    (fun r hr => hn _ (hm r hr)) hP he x
  simpa only [u, d, sub_sub_cancel] using hh

end DifferentialGeometry.PDE.RicciFlow
end
