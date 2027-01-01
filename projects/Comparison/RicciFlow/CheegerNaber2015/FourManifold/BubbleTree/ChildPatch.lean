/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Order
import RicciFlow.CheegerNaber2015.FourManifold.Body.Original

/-! A uniformly bounded family of smaller-order body balls inside an original terminal core. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- One terminal-core patch consists of original balls, with their indices and labels
expressed in the new unit b. The unoccupied region has harmonic radius above b times
the same positive constant at every stage. -/
def HasSmallerOrderBodyPatch {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
    (δ r₀ : ℝ) (N : ℕ) (q : M) (b : ℝ) (hb : 0 < b) (parentOrder : ℕ) : Prop :=
  let G := scaleMetric (b⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hb)) g
  ∃ m ≤ N, ∃ (y : Fin m → M) (j : Fin m → ℕ) (D : Fin m → RoundSphereQuotient.{0,0} E 3),
    Function.Injective y ∧ (∀ a, y a ∈ riemannianBallOf g q (2*b) ∧
      b*r₀ < b*dyadicRadius (j a) ∧ Nat.card (D a).Γ < parentOrder ∧
      IsLabeledBodyCenter G (hg.scaleMetric _ _) δ (y a) (j a) (D a)) ∧
    ∀ z ∈ riemannianBallOf g q b, (∀ a, z ∉ riemannianBallOf g (y a) (b*dyadicRadius (j a))) →
      ENNReal.ofReal (b*r₀) < harmonicRadius g z

/-- The local construction for (8.73)–(8.75). A uniform lower renormalized volume on a
subball in the core gives a full original labeled cover there, with strict decrease of every
child order. Neither the count nor the relative radius floor depends on the parent scale. -/
theorem exists_smaller_order_body_patches {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (r₀ : ℝ) (N : ℕ), 0 < r₀ ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ (x q : M) (i β : ℕ) (Q : RoundSphereQuotient.{0,0} E 3),
      IsLabeledBodyCenter g hg δ x i Q →
      IsGreatest {l : ℕ | Real.log (Nat.card Q.Γ) - δ ≤
        logVolumeRatio g δ x (dyadicRadius l / 4)} β →
      q ∈ riemannianClosedBallOf g x (dyadicRadius β) →
      ∀ (b : ℝ) (hb : 0 < b), b ≤ dyadicRadius β / 8 →
      v*b^4 ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g q b) →
        HasSmallerOrderBodyPatch g hg δ r₀ N q b hb (Nat.card Q.Γ) := by
  obtain ⟨_,r₀,N,hr₀,_,H⟩ := exists_labeled_body_cover hv hδ
  refine ⟨r₀,N,hr₀,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro x q i β Q hparent hβ hq b hb hb' hvb
  let G := scaleMetric (b⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hb)) g
  let hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  have hr : 0 < dyadicRadius β := dyadicRadius_pos _
  have hr₁ : dyadicRadius β ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  have hb₁ : b ≤ 1 := by linarith
  have hR : RicciBoundedBelow g (-3*δ) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic
  have hRic' (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*δ := by
    rw [metricRicci_norm_scale, inv_pow, inv_inv]
    exact (mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg b)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hb.le hb₁))
  have hvol : v ≤ (riemannianVolumeMeasure (𝓡 4) M G).real (riemannianBallOf G q 1) := by
    rw [volume_real_blowup_ball g q hb,mul_one,finrank_euclideanSpace_fin]
    apply le_trans _ (mul_le_mul_of_nonneg_left hvb (pow_nonneg (inv_nonneg.mpr hb.le) _))
    apply le_of_eq; field_simp
  have hball z (s : ℝ) : riemannianBallOf G z s = riemannianBallOf g z (b*s) := by
    have h := riemannianBallOf_scaleMetric (b⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hb)) g z (b*s)
    rwa [Real.sqrt_sq (inv_nonneg.mpr hb.le), inv_mul_cancel_left₀ hb.ne'] at h
  obtain ⟨m,hm,y,j,D,hinj,hy,hout⟩ := H M G hG q hRic' hvol
  refine ⟨m,hm,y,j,D,hinj,?_,?_⟩
  · intro a
    obtain ⟨hay,_,hrj,hchild⟩ := hy a
    rw [hball,mul_comm b 2] at hay
    have hnear : y a ∈ riemannianBallOf g x (2*dyadicRadius β) := by
      change riemannianEDistOf g x q ≤ ENNReal.ofReal _ at hq
      change riemannianEDistOf g q (y a) < ENNReal.ofReal _ at hay
      have h := (riemannianEDistOf_triangle g x q (y a)).trans_lt (ENNReal.add_lt_add_of_le_of_lt
        (riemannianEDistOf_ne_top g x q) hq hay)
      rw [← ENNReal.ofReal_add hr.le (by positivity)] at h
      exact h.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    exact ⟨hay,mul_lt_mul_of_pos_left hrj hb,hparent.child_order_lt g hg hδ hδ₁ hR hβ hnear
      hb hb' hchild,hchild⟩
  · intro z hz hz'
    have hin : z ∈ riemannianBallOf G q 1 := by rwa [hball,mul_one]
    have h := hout z hin (fun a => by rw [hball]; exact hz' a)
    rw [harmonicRadius_scaleMetric g _ (inv_pos.mpr hb)] at h
    have hL := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top h
    have hcancel : ENNReal.ofReal b * ENNReal.ofReal b⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hb.le,mul_inv_cancel₀ hb.ne',ENNReal.ofReal_one]
    rwa [← mul_assoc,hcancel,one_mul,← ENNReal.ofReal_mul hb.le] at hL
end DifferentialGeometry.FourManifold
