/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallSourceRegions
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

/-! # A fixed interior point eventually belongs to the ordinary source ball of the same radius -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

/-- Use the compact image of one short curve and the strict slack in its length.
This gives actual membership with the same radius and the same chart at both endpoints. -/
theorem eventually_mem_closedComparison_ordinary_ball
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {B q s r : ℝ} (hs : s ∈ Icc (-B * q) 0) {p x : M}
    (hx : x ∈ riemannianBallOf (scalarCanonicalMetric hn s) p r) :
    let n := backwardMovingBallSourceDepth B q
    ∀ᶠ j in atTop, W.commonMaps ((W.tail n).offset+j) x ∈
      riemannianBallOf (W.closedComparisonMetric n j s)
        (W.commonMaps ((W.tail n).offset+j) p) r := by
  intro n
  let h := scalarCanonicalMetric hn s
  obtain ⟨γ,h₀,h₁,hγ,hℓ⟩ := exists_lt_of_edistOf_lt h hx
  let K := γ '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  let d := (metricPathELength h γ 0 1).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdr : d < r := ENNReal.toReal_lt_of_lt_ofReal hℓ
  have hlen : ENNReal.ofReal d = metricPathELength h γ 0 1 :=
    ENNReal.ofReal_toReal (ne_top_of_lt hℓ)
  let L := 1 + (r-d)/(2*(d+1))
  have hL : 1 < L := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hdr) (by positivity))
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hLd : L*d < r := by
    have he : (L-1)*(2*(d+1)) = r-d := by
      dsimp only [L]; rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [he,hL,hdr]
  have hconv (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, ∀ _ : ℝ,
      metricDerivNormSupOn K 0 (W.metricExtension n j s) h g < η := by
    obtain ⟨k,hk⟩ := W.backwardMovingBall_metric_jets B q hK 0 hη
    filter_upwards [eventually_ge_atTop k] with j hj using fun _ => (hk j hj).2 s hs
  have hrel := eventually_relative_metric_jets_lt g (fun _ => h)
    (fun j _ => W.metricExtension n j s) (a := 0) (b := 0) le_rfl
    (h.contMDiff.comp contMDiff_snd).contMDiffOn hK 0
    (fun η hη => (hconv η hη).mono fun _ hj t _ => hj t)
    (show 0 < L^2-1 by nlinarith [sq_nonneg (L-1)])
  filter_upwards [hrel,W.eventually_subset_closedChartAgreement n hK] with j hj hag
  let Φ := W.commonMaps ((W.tail n).offset+j)
  let G := W.closedComparisonMetric n j s
  have hsrc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ Φ.source :=
    W.closedChartAgreement_subset n j (hag ⟨t,ht,rfl⟩)
  have hmap : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 ((Φ : M → N) ∘ γ) (Icc 0 1) :=
    (Φ.contMDiffOn_toFun.of_le (by simp)).comp hγ hsrc
  have hdist := edistOf_le_metricPathELength G (by norm_num : (0:ℝ) ≤ 1) hmap
  simp only [Function.comp_apply,h₀,h₁] at hdist
  have hupper (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (v : TangentSpace 𝓘(ℝ, E) (γ t)) :
      G.inner (Φ (γ t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : M → N) (γ t) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ : M → N) (γ t) v) ≤ L^2*h.inner (γ t) v v := by
    have hz : γ t ∈ K := ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
    rw [← W.closedChartAgreement_metric n j (hag hz) s v v]
    have hdif := metricDifference_abs_le (W.metricExtension n j s) h h (γ t) v v
    have hv := metric_inner_self_nonneg h (γ t) v
    rw [mul_assoc,Real.mul_self_sqrt hv] at hdif
    have hh := (hj 0 ⟨le_rfl,le_rfl⟩ (γ t) hz 0 le_rfl).le
    nlinarith only [(abs_le.mp hdif).2,mul_le_mul_of_nonneg_right hh hv]
  apply (hdist.trans (metricPathELength_comp_le h G Φ hLpos.le hγ hsrc hupper)).trans_lt
  rw [← hlen,← ENNReal.ofReal_mul hLpos.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt hdr)).mpr hLd

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
