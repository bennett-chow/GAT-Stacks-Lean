/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.ScaleLaws
import RicciFlow.CheegerNaber2015.HarmonicRadius.MiddleBall

/-!
# Harmonic charts with fixed ellipticity constants

Keeping the printed harmonic-coordinate conditions and adding uniform
length factors m,L supplies the bi-Lipschitz coordinate geometry in all
dimensions. The resulting extended radius has an intrinsic distance bound.
-/

noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

/-- A chart satisfying (2.10) and a fixed two-sided quadratic bound. -/
structure IsEllipticChart (g : SmoothRiemannianMetric (𝓡 n) M) (m L : ℝ)
    (x : M) (r : ℝ) (φ : OpenPartialHomeomorph (Coordinates n) M) : Prop where
  chart : IsChart g x r φ
  ellipticity : IsUniformlyEllipticOn g φ (ball 0 r) m L

def HasEllipticChart (g : SmoothRiemannianMetric (𝓡 n) M) (m L : ℝ)
    (x : M) (r : ℝ) : Prop := ∃ φ, IsEllipticChart g m L x r φ

/-- Extended harmonic radius at the prescribed uniform ellipticity levels. -/
def ellipticHarmonicRadius (g : SmoothRiemannianMetric (𝓡 n) M) (m L : ℝ) (x : M) : ℝ≥0∞ :=
  ⨆ r : {s : ℝ // HasEllipticChart g m L x s}, ENNReal.ofReal r.val

theorem HasEllipticChart.le_radius {g : SmoothRiemannianMetric (𝓡 n) M} {m L r : ℝ}
    {x : M} (h : HasEllipticChart g m L x r) : ENNReal.ofReal r ≤ ellipticHarmonicRadius g m L x :=
  le_iSup_of_le ⟨r, h⟩ le_rfl

theorem ellipticHarmonicRadius_le (g : SmoothRiemannianMetric (𝓡 n) M) (m L : ℝ) (x : M) :
    ellipticHarmonicRadius g m L x ≤ harmonicRadius g x := by
  apply iSup_le
  intro r
  obtain ⟨φ, hφ⟩ := r.property
  exact (show HasChart g x r.val from ⟨φ, hφ.chart⟩).le_harmonicRadius

theorem ellipticHarmonicRadius_eq_of_dim_lt (g : SmoothRiemannianMetric (𝓡 n) M)
    (hn : n < 1000) (x : M) :
    ellipticHarmonicRadius g (Real.sqrt (1 - (n : ℝ) / 1000))
      (Real.sqrt (1 + (n : ℝ) / 1000)) x = harmonicRadius g x := by
  apply le_antisymm (ellipticHarmonicRadius_le _ _ _ _) (iSup_le ?_)
  intro s
  obtain ⟨φ, hφ⟩ := s.property
  exact (show HasEllipticChart g _ _ x s.val from ⟨φ, hφ, hφ.elliptic_of_dim_lt hn⟩).le_radius

variable {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {r s m L : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem IsEllipticChart.mono (h : IsEllipticChart g m L x r φ) (hs : 0 < s) (hsr : s ≤ r) :
    IsEllipticChart g m L x s φ :=
  ⟨h.chart.mono hs hsr, h.ellipticity.lower_pos, h.ellipticity.upper_nonneg,
    fun z hz => h.ellipticity.lower z (ball_subset_ball hsr hz),
    fun z hz => h.ellipticity.upper z (ball_subset_ball hsr hz)⟩

theorem hasEllipticChart_of_lt_radius (hs : 0 < s)
    (hr : ENNReal.ofReal s < ellipticHarmonicRadius g m L x) : HasEllipticChart g m L x s := by
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp hr
  obtain ⟨φ, hφ⟩ := t.property
  exact ⟨φ, hφ.mono hs ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).mp ht).le⟩

/-- Tightening the entrywise coefficient error to 1/(1000(n+1)) supplies
fixed length factors 1/2 and 2 in every dimension. The remaining harmonic
coordinate conditions retain the normalization in (2.10). -/
theorem IsChart.elliptic_of_normalized_entries (h : IsChart g x r φ)
    (hentry : ∀ z ∈ ball 0 r, ∀ i j, |coefficient g φ i j z - if i = j then 1 else 0| ≤
      1 / (1000 * ((n : ℝ) + 1))) : IsEllipticChart g (1 / 2) 2 x r φ := by
  let ε : ℝ := 1 / (1000 * ((n : ℝ) + 1))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hdim : ε * n ≤ 1 / 1000 := by
    dsimp [ε]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 1000)]
    linarith
  have hb (z : Coordinates n) (hz : z ∈ ball 0 r) (v : Coordinates n) :=
    (quadratic_error_le_of_entrywise hε (hentry z hz) v).trans
      (mul_le_mul_of_nonneg_right hdim (sq_nonneg _))
  refine ⟨h, by norm_num, by norm_num, ?_, ?_⟩
  · intro z hz v
    nlinarith [(abs_le.mp (hb z hz v)).1, sq_nonneg ‖v‖]
  · intro z hz v
    nlinarith [(abs_le.mp (hb z hz v)).2, sq_nonneg ‖v‖]

theorem IsEllipticChart.similarity (h : IsEllipticChart g m L x r φ)
    (c : ℝ) (hc : 0 < c) (b : Coordinates n) (hs : 0 < s) (hsc : s * c ≤ r)
    (hmap : ∀ z ∈ ball 0 s, c • z + b ∈ ball 0 r) :
    IsEllipticChart (scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g)
      m L (φ b) s (precomposeSimilarity φ c hc b) := by
  let G := scaleMetric (c⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hc)) g
  let ψ := precomposeSimilarity φ c hc b
  have hq (z : Coordinates n) (hz : z ∈ ball 0 s) (v : Coordinates n) :
      G.inner (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z v) (mfderiv (𝓡 n) (𝓡 n) ψ z v) =
        g.inner (φ (c • z + b)) (mfderiv (𝓡 n) (𝓡 n) φ (c • z + b) v)
          (mfderiv (𝓡 n) (𝓡 n) φ (c • z + b) v) := by
    rw [inner_mfderiv_eq_coefficient_sum, inner_mfderiv_eq_coefficient_sum]
    have hd := (h.chart.smooth.contMDiffAt (isOpen_ball.mem_nhds (hmap z hz))).mdifferentiableAt
      (by simp)
    simp only [G, ψ, coefficient_precomposeSimilarity c hc b z hd]
  exact ⟨h.chart.similarity c hc b hs hsc hmap, h.ellipticity.lower_pos, h.ellipticity.upper_nonneg,
    fun z hz v => (hq z hz v).symm ▸ h.ellipticity.lower _ (hmap z hz) v,
    fun z hz v => (hq z hz v).symm ▸ h.ellipticity.upper _ (hmap z hz) v⟩

theorem IsEllipticChart.hasChart_translate (h : IsEllipticChart g m L x r φ) (b : Coordinates n)
    (hs : 0 < s) (hbr : s + ‖b‖ ≤ r) : HasEllipticChart g m L (φ b) s := by
  have h1 : scaleMetric (1⁻¹ ^ 2) (by norm_num) g = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp [scaleMetric_inner]
  rw [← h1]
  refine ⟨_, h.similarity 1 zero_lt_one b hs (by linarith [norm_nonneg b]) ?_⟩
  intro z hz
  simp only [mem_ball_zero_iff, one_smul] at hz ⊢
  exact (norm_add_le z b).trans_lt (by linarith)

theorem HasEllipticChart.scaleMetric (h : HasEllipticChart g m L x r) (a : ℝ) (ha : 0 < a) :
    HasEllipticChart (DifferentialGeometry.scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) m L x
      (a * r) := by
  obtain ⟨φ, hφ⟩ := h
  have hi := inv_pos.mpr ha
  have he : a * r * a⁻¹ = r := by field_simp
  have h' := hφ.similarity a⁻¹ hi 0 (mul_pos ha hφ.chart.radius_pos) he.le (by
    intro z hz
    simp only [mem_ball_zero_iff, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hi] at hz ⊢
    calc
      _ < a⁻¹ * (a * r) := mul_lt_mul_of_pos_left hz hi
      _ = r := by field_simp)
  exact ⟨_, by simpa only [inv_inv, hφ.chart.center] using h'⟩

/-- The ellipticity-normalized radius is homogeneous under metric homotheties. -/
theorem ellipticHarmonicRadius_scaleMetric (g : SmoothRiemannianMetric (𝓡 n) M)
    (m L a : ℝ) (ha : 0 < a) (x : M) :
    ellipticHarmonicRadius (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) m L x =
      ENNReal.ofReal a * ellipticHarmonicRadius g m L x := by
  let G := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  have hcancel : scaleMetric (a⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [G, scaleMetric_inner]
    field_simp
  apply le_antisymm
  · apply iSup_le
    intro s
    have h := s.property.scaleMetric a⁻¹ (inv_pos.mpr ha)
    change HasEllipticChart (scaleMetric (a⁻¹ ^ 2) _ G) m L x (a⁻¹ * s.val) at h
    rw [hcancel] at h
    calc
      _ = ENNReal.ofReal a * ENNReal.ofReal (a⁻¹ * s.val) := by
        rw [← ENNReal.ofReal_mul ha.le, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h.le_radius
  · change ENNReal.ofReal a * (⨆ r : {s : ℝ // HasEllipticChart g m L x s},
      ENNReal.ofReal r.val) ≤ _
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro s
    rw [← ENNReal.ofReal_mul ha.le]
    exact (s.property.scaleMetric a ha).le_radius

end DifferentialGeometry.HarmonicRadius
