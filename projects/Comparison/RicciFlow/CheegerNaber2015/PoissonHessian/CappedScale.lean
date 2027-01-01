/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicScaleEstimate
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.RescaledTube

/-! # Local Hessian charges from the actual harmonic-radius supremum -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius RegularityScale Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Curvature Geometry.Riemannian.BonnetMyers Integral.Measure Tensor0SBundle
universe u
variable {n : ℕ}
local notation "Xn" => Coordinates n

/-- The local integral bound used by the disjoint-ball summation. The eligibility condition
is a strict lower bound on the actual chart-radius supremum at the center. -/
theorem exists_hessian_charge_below_elliptic_radius (hn : 2 ≤ n) {m L q v : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hq : 0 ≤ q) (hv : 0 < v) :
    ∃ a C : ℝ, 1 ≤ a ∧ 0 ≤ C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      v ≤ μ.real (riemannianBallOf g p 1) → RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (2*s) < cappedInteriorRadius (ellipticHarmonicRadius g m L) a x →
      let B := riemannianBallOf g x s
      (∫⁻ y in B, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q) ∂μ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (s ^ (-q)) * μ B := by
  obtain ⟨κ,C,hκ,hκ',hC,H⟩ := exists_hessian_moment_on_elliptic_charts.{u} hn hm hL hq hv
  let a := 2/κ
  have ha : 1 ≤ a := (le_div_iff₀ hκ).mpr (by linarith)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  refine ⟨a,C,ha,hC,?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hvol hRic f hf hb hΔ x hx s hs hρ
  let c := s/κ
  have hc : 0 < c := div_pos hs hκ
  have h4 : 2*s*a = 4*c := by dsimp [a,c]; ring
  have hbuf := (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr ha₀).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hρ
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2*s),h4] at hbuf
  change ENNReal.ofReal (4*c) < min 1 (ellipticHarmonicRadius g m L x) at hbuf
  have hc1 : c ≤ 1/4 := by
    have h := (lt_min_iff.mp hbuf).1
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h
    linarith
  have hchart := hasEllipticChart_of_lt_radius hc
    ((ENNReal.ofReal_le_ofReal (by linarith : c ≤ 4*c)).trans_lt (lt_min_iff.mp hbuf).2)
  have h := H g hg p hvol hRic f hf hb hΔ x hx c hc hc1 hchart
  have he : κ*c = s := by dsimp [c]; field_simp
  rw [he] at h
  apply h.trans
  apply mul_le_mul' _ le_rfl
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos hs _ (neg_nonpos.mpr hq)
  exact (le_div_iff₀ hκ).mpr (mul_le_of_le_one_right hs.le (by linarith))

end DifferentialGeometry.PoissonHessian
