/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.LandmarkNativeStopping
import HarmonicMaps.QuantitativeStratification.NormalChartPlaneComparison
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartTransition
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartRadius
import HarmonicMaps.Analysis.Sobolev.UniformNormalEnergy

/-! # Original native centers near the fixed landmark plane

Source: working2026-10-30-v208, Chapter9, native fallback localization.
The same retained charts, gradients and corrected-energy baseline are used.
The original energy budget supplies both transition-error margins.
-/

noncomputable section
open Bundle Filter Function Manifold Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

section ActualGood
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

set_option maxHeartbeats 600000 in
-- Retained-chart transport and the final polynomial budgets exceed the default limit.
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every actual native Good center is close to the fixed root plane under
explicit score, energy-error and curvature budgets. The transition is derived
from the original geometry and the retained supplied charts. Only the symmetry
part of Good is used; its original corrected-energy conjunct is not changed. -/
theorem landmark_native_good_center_near_root_plane
    (g : SmoothRiemannianMetric I M) (p₀ : M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (p : U) (hp : p.val ∈ riemannianBallOf g p₀ 1)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    let D := a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E)))
    let C := {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
      x.val ∈ riemannianBallOf g p.val D}
    ∀ lam R S : ℝ, 0 < lam → D ≤ 2 * lam → 16 * lam ≤ ρ →
      0 < R → R ≤ 1 → 2 ≤ S →
    ∀ Ψ₀ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ₀.source = ball (0 : E) (2 * ρ) →
      Ψ₀.target = Subtype.val ⁻¹' riemannianBallOf g p.val (2 * ρ) →
      (∀ v ∈ Ψ₀.source, (Ψ₀ v : M) = framedExpMap g p.val v) →
    ∀ Ψ : C → PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
    ∀ {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
      (hv₀ : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ₀ z) j) Ψ₀.source)
      (hv : ∀ x j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ x z) j) (Ψ x).source),
      (∀ j v i, (hv₀ j).weakGrad v i = (g.restrictOpen U).inner (Ψ₀ v)
        ((hu j).weakGrad (Ψ₀ v))
          (mfderiv 𝓘(ℝ, E) I Ψ₀ v (EuclideanSpace.single i 1))) →
    ∀ (P₀ : Submodule ℝ E) (k : ℕ), Module.finrank ℝ P₀ = k →
    ∀ δ ε Δ Mbase : ℝ,
    let η := 64 * K ^ 2 * (4 * lam) ^ 2
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Hland := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
    DeGiorgi.weakSymmetryEnergy hv₀ P₀ 0 (4 * lam) < Δ →
    (Hland / 2) * D ^ 2 ≤ lam * R / 8 →
    (∀ x : C,
      let Eplus := 10 * η ^ 2 * Cplus * lam ^ 2 *
        (⨍ z in ball (0 : E) ((1 + η) * lam), DeGiorgi.weakEnergyDensity (hv x) z)
      let Eminus := 10 * η ^ 2 * Cminus * lam ^ 2 *
        (⨍ z in ball (Ψ₀.symm x.val) lam, DeGiorgi.weakEnergyDensity hv₀ z)
      2 * Cplus * δ + Eplus < Δ ∧ Eminus < ε ∧
        4608 * (4 : ℝ) ^ d * Δ ≤ ((ε - Eminus) / (2 * Cminus)) * R ^ 2) →
    ∀ z q, q ≤ R →
      landmarkNativeGoodRadius g p₀ p.val U a lam ρ S K k δ ε Mbase hu Ψ hv z q →
      infDist z (P₀ : Set E) ≤ R / 4 := by
  classical
  intro ρ a ha haρ D C lam R S hlam hDlam hlamρ hR hR1 hS Ψ₀ hsrc₀ htgt₀ hval₀
    Ψ u hu hv₀ hv hgrad₀ P₀ k hP δ ε Δ Mbase η Cplus Cminus Hland
    hscoreRoot hTaylorBudget hmargins z q hqR hgood
  rcases hgood with ⟨x, hz, hsrcx, htgtx, hvalx, hgradx, hband, _⟩
  let v : E := Ψ₀.symm x.val
  let Φ := signedSquaredDistanceCoordinates g p.val a
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD16 : D ≤ a / 16 := by
    have hm : (1 : ℝ) ≤ max 1 (Real.sqrt (Module.finrank ℝ E)) := le_max_left _ _
    have heq : D * (16 * max 1 (Real.sqrt (Module.finrank ℝ E))) = a := by
      dsimp only [D]
      exact div_mul_cancel₀ _ (by positivity)
    have hh := mul_le_mul_of_nonneg_left hm hD.le
    nlinarith
  have hxroot : x.val ∈ Ψ₀.target := by
    rw [htgt₀]
    exact riemannianBallOf_mono g p.val (by linarith : D ≤ 2 * ρ) x.property.2
  have hfinite : riemannianEDistOf g p.val x.val.val ≠ ⊤ :=
    ne_top_of_lt (x.property.2.trans_le le_top)
  have hdist : (riemannianEDistOf g p.val x.val.val).toReal < D :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mp x.property.2
  have hvnorm : ‖v‖ = (riemannianEDistOf g p.val x.val.val).toReal :=
    norm_symm_eq_riemannianEDist_of_open_normal_chart g p.val U Ψ₀ hsrc₀ hval₀ hxroot
  have hvD : ‖v‖ ≤ D := by rw [hvnorm]; exact hdist.le
  have hvlam : ‖v‖ ≤ 2 * lam := hvD.trans hDlam
  have hexp : framedExpMap g p.val v = x.val.val :=
    (hval₀ v (Ψ₀.map_target hxroot)).symm.trans
      (congrArg Subtype.val (Ψ₀.right_inv hxroot))
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm : 0 < max (1 : ℝ) K := zero_lt_one.trans_le (le_max_left _ _)
    have hr : ρ ≤ 1 / (16 * max 1 K) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hm)).mp hr
    have hk := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hLρ : 4 * lam ≤ ρ / 4 := by linarith
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hη64 : η ≤ 1 / 64 := by
    have hk : 0 ≤ K * (4 * lam) := mul_nonneg hK (by positivity)
    have hkl : K * (4 * lam) ≤ 1 / 64 := by
      have hh := mul_le_mul_of_nonneg_left hLρ hK
      nlinarith
    have hs := (sq_le_sq₀ hk (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hkl
    dsimp only [η]
    nlinarith
  have hCminus : 0 < Cminus := pow_pos (div_pos zero_lt_one (by linarith)) _
  have hbandRadius (σ : ℝ) (hσ : 1 - η ≤ σ) (hσ' : σ ≤ 1 + η) :
      q / 2 ≤ σ ∧ σ ≤ S ∧ ball (0 : E) (lam * σ) ⊆ (Ψ x).source := by
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hsrcx]
    apply ball_subset_ball
    have hh := mul_le_mul_of_nonneg_left hσ' hlam.le
    have hηlam := mul_le_mul_of_nonneg_right hη64 hlam.le
    nlinarith
  have hpairs := hbandRadius (1 + η) (by linarith) le_rfl
  obtain ⟨Q, hQ, hscoreQ⟩ :=
    (hband (1 + η) hpairs.1 hpairs.2.1 hpairs.2.2).1.2.2
  have hminus := hbandRadius (1 - η) le_rfl (by linarith)
  have hn := (hband (1 - η) hminus.1 hminus.2.1 hminus.2.2).2
  have hscoreQ' : DeGiorgi.weakSymmetryEnergy (hv x) Q 0 ((1 + η) * lam) ≤ δ := by
    simpa only [mul_comm] using hscoreQ.le
  have hn' : ¬ DeGiorgi.IsQuantitativelySymmetric (hv x) (k + 1) ε 0
      ((1 - η) * lam) := by simpa only [mul_comm] using hn
  have hxquarter : x.val.val ∈ riemannianClosedBallOf g p.val (ρ / 4) :=
    x.property.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith : D ≤ ρ / 4))
  obtain ⟨A, _, _, _, _, _, _, hanchor, _, hgeo⟩ :=
    exists_retained_open_normal_chart_transition_comparison
      g p₀ U hK hι hinj hsec p hp x.val x.property.1 hxquarter
        Ψ₀ (Ψ x) hsrc₀ htgt₀ hval₀ hsrcx htgtx hvalx
  let G : Fin n → (y : U) → TangentSpace I y := fun j y => (hu j).weakGrad y
  have hpair₀ : ∀ w ∈ Ψ₀.source, ∀ t j,
      (DeGiorgi.weakDifferential hv₀ w t) j =
        (g.restrictOpen U).inner (Ψ₀ w) (G j (Ψ₀ w))
          (mfderiv 𝓘(ℝ, E) I Ψ₀ w t) := by
    intro w _ t j
    exact weakDifferential_eq_parametric_pairing Ψ₀ hv₀ hgrad₀ w t j
  have hpairx : ∀ w ∈ (Ψ x).source, ∀ t j,
      (DeGiorgi.weakDifferential (hv x) w t) j =
        (g.restrictOpen U).inner (Ψ x w) (G j (Ψ x w))
          (mfderiv 𝓘(ℝ, E) I (Ψ x) w t) := by
    intro w _ t j
    exact weakDifferential_eq_parametric_pairing (Ψ x) (hv x) hgradx w t j
  let B₀ : ℝ≥0 := ⟨⨍ w in ball v lam, DeGiorgi.weakEnergyDensity hv₀ w,
    average_nonneg (fun w => DeGiorgi.weakEnergyDensity_nonneg hv₀ w)⟩
  let Bx : ℝ≥0 := ⟨⨍ w in ball (0 : E) ((1 + η) * lam),
    DeGiorgi.weakEnergyDensity (hv x) w,
    average_nonneg (fun w => DeGiorgi.weakEnergyDensity_nonneg (hv x) w)⟩
  let Eminus := 10 * η ^ 2 * Cminus * lam ^ 2 * (B₀ : ℝ)
  let εc := (ε - Eminus) / (2 * Cminus)
  obtain ⟨hforward, hreverse, hbudget⟩ := hmargins x
  change Eminus < ε at hreverse
  change 4608 * (4 : ℝ) ^ d * Δ ≤ εc * R ^ 2 at hbudget
  have hεc : 0 < εc := div_pos (sub_pos.mpr hreverse) (by positivity)
  have hΔ : 0 < Δ := (DeGiorgi.weakSymmetryEnergy_nonneg hv₀ P₀ 0 (4 * lam)).trans_lt
    hscoreRoot
  have hratio : (4 * lam) / lam = (4 : ℝ) := by field_simp [hlam.ne']
  have hsmall : 14 * (((4 * lam) / lam) ^ d * Δ) ≤ εc := by
    rw [hratio]
    have hR2 : R ^ 2 ≤ 1 := by nlinarith only [hR, hR1]
    have hh := mul_le_mul_of_nonneg_left hR2 hεc.le
    have hd : 0 ≤ (4 : ℝ) ^ d * Δ := by positivity
    nlinarith only [hbudget, hh, hd]
  obtain ⟨_, hoffset⟩ := normal_center_sq_le_of_separated_normal_chart_symmetry_queries
    (g := g.restrictOpen U) (G := G) Ψ₀ (Ψ x) hv₀ (hv x) hpair₀ hpairx A v
      hρ hK hKρ (by rw [hsrcx]) hanchor hgeo P₀ Q hP hQ hlam hLρ
      (by linarith) (by linarith) (by rw [hsrc₀]; exact ball_subset_ball (by linarith))
      B₀ Bx δ Δ ε hscoreRoot hscoreQ' hn' le_rfl le_rfl hforward hreverse hsmall
  change εc * ‖P₀ᗮ.starProjection v‖ ^ 2 ≤
    72 * (((4 * lam) / lam) ^ d * Δ) * lam ^ 2 at hoffset
  rw [hratio] at hoffset
  have hsq : ‖P₀ᗮ.starProjection v‖ ^ 2 ≤ (lam * R / 8) ^ 2 := by
    have hb := mul_le_mul_of_nonneg_right hbudget (sq_nonneg lam)
    apply (mul_le_mul_iff_right₀ hεc).mp
    nlinarith only [hoffset, hb]
  have hnormal : ‖P₀ᗮ.starProjection v‖ ≤ lam * R / 8 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hproot : p.val ∈ riemannianBallOf g p.val (a / 8) := by
    change riemannianEDistOf g p.val p.val < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hvt : Real.sqrt (g.inner p.val (normalFrame g p.val v)
      (normalFrame g p.val v)) ≤ a / 16 := by
    rw [normalFrame_sqrt]
    exact hvD.trans hD16
  have ht := (signedSquaredDistanceCoordinates_taylor_on_uniform_ball
    g p₀ hK hι hinj hsec p.val hp a ha haρ p.val hproot
      (normalFrame g p.val v) hvt).2.2
  have hroot := signedSquaredDistanceCoordinates_on_uniform_ball
    g p₀ hK hι hinj hsec p.val hp a ha haρ
  have hΦzero : Φ p.val = 0 := hroot.1
  have hΦD := hroot.2.2.1
  rw [normalFrame_normSq] at ht
  change ‖Φ (framedExpMap g p.val v) -
    (Φ p.val + mvfderiv I Φ p.val (normalFrame g p.val v))‖ ≤ _ at ht
  rw [hexp, hΦzero, zero_add, hΦD, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at ht
  have hcoef : (25 / 32 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a =
      Hland / 2 := by dsimp only [Hland]; ring
  rw [hcoef] at ht
  have hTaylor : ‖Φ x.val.val - v‖ ≤ lam * R / 8 :=
    (ht.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg v) hD.le).mpr hvD) (by positivity))).trans hTaylorBudget
  have hpnormal : ‖P₀ᗮ.starProjection (Φ x.val.val)‖ ≤ lam * R / 4 := by
    calc
      _ = ‖P₀ᗮ.starProjection (Φ x.val.val - v) + P₀ᗮ.starProjection v‖ := by
        rw [map_sub, sub_add_cancel]
      _ ≤ ‖P₀ᗮ.starProjection (Φ x.val.val - v)‖ + ‖P₀ᗮ.starProjection v‖ :=
        norm_add_le _ _
      _ ≤ ‖Φ x.val.val - v‖ + ‖P₀ᗮ.starProjection v‖ :=
        add_le_add_left (P₀ᗮ.norm_starProjection_apply_le _) _
      _ ≤ lam * R / 4 := by linarith
  have hinf (w : E) : infDist w (P₀ : Set E) = ‖P₀ᗮ.starProjection w‖ := by
    rw [Submodule.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]
  rw [hz, hinf]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
  calc
    _ ≤ lam⁻¹ * (lam * R / 4) := mul_le_mul_of_nonneg_left hpnormal (inv_nonneg.mpr hlam.le)
    _ = R / 4 := by field_simp [hlam.ne']
end ActualGood
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original stationary-map energy budget supplies uniform margins for
localization of the same native Good centers near the fixed root plane.
No chart, weak gradient, native plane or corrected-energy baseline is replaced.
The shift cost is the real power `4 ^ ((d : ℝ) - (2 : ℝ))`, in every dimension. -/
theorem landmark_native_good_center_near_root_plane_of_uniform_energy
    (g : SmoothRiemannianMetric I M) (p₀ : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p₀ 2 ⊆ U)
    (p : U) (hp : p.val ∈ riemannianBallOf g p₀ 1)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ : ℝ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let unitBallVolume : ℝ := volume.real (ball (0 : E) 1)
    let Γ : ℝ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - (2 : ℝ))
    ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    let D : ℝ := a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E)))
    ∀ lam R S : ℝ, 0 < lam → D ≤ 2 * lam → 16 * lam ≤ ρ →
      0 < R → R ≤ 1 → 2 ≤ S →
    ∀ Ψ₀ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ₀.source = ball (0 : E) (2 * ρ) →
      Ψ₀.target = Subtype.val ⁻¹' riemannianBallOf g p.val (2 * ρ) →
      (∀ v ∈ Ψ₀.source, (Ψ₀ v : M) = framedExpMap g p.val v) →
    ∀ Ψ : {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
        x.val ∈ riemannianBallOf g p.val D} → PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      (∀ x : {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
        x.val ∈ riemannianBallOf g p.val D}, (Ψ x).source = ball (0 : E) (2 * ρ) ∧
        (Ψ x).target = Subtype.val ⁻¹' riemannianBallOf g x.val.val (2 * ρ) ∧
        ∀ v ∈ (Ψ x).source, (Ψ x v : M) = framedExpMap g x.val.val v) →
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
      (hv₀ : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ₀ z) j) Ψ₀.source)
      (hv : ∀ x j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ x z) j) (Ψ x).source),
      (∀ j v i, (hv₀ j).weakGrad v i = (g.restrictOpen U).inner (Ψ₀ v)
        ((hu j).weakGrad (Ψ₀ v))
          (mfderiv 𝓘(ℝ, E) I Ψ₀ v (EuclideanSpace.single i 1))) →
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ q in riemannianBallOf g p₀ 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
    let M₀ : ℝ := Real.exp (((d : ℝ) + (2 : ℝ)) * K ^ (2 : ℕ) * ρ ^ (2 : ℕ) / (2 : ℝ)) *
      ρ ^ ((2 : ℝ) - (d : ℝ)) * Λ
    ∀ (P₀ : Submodule ℝ E) (k : ℕ), Module.finrank ℝ P₀ = k →
    ∀ δ ε Δ Mbase : ℝ,
    let η : ℝ := (64 : ℝ) * K ^ (2 : ℕ) * ((4 : ℝ) * lam) ^ (2 : ℕ)
    let Cplus : ℝ := (((1 : ℝ) + η) / ((1 : ℝ) - η)) ^ d
    let Cminus : ℝ := ((1 : ℝ) / ((1 : ℝ) - (2 : ℝ) * η)) ^ d
    let Hland : ℝ := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ (2 : ℕ) * a
    let EplusBound : ℝ := (10 : ℝ) * η ^ (2 : ℕ) * Cplus * Γ * M₀
    let EminusBound : ℝ := (10 : ℝ) * η ^ (2 : ℕ) * Cminus * Γ * M₀ * (4 : ℝ) ^ ((d : ℝ) - (2 : ℝ))
    DeGiorgi.weakSymmetryEnergy hv₀ P₀ 0 (4 * lam) < Δ →
    (Hland / (2 : ℝ)) * D ^ (2 : ℕ) ≤ lam * R / (8 : ℝ) →
    (2 : ℝ) * Cplus * δ + EplusBound < Δ → EminusBound < ε →
    (4608 : ℝ) * (4 : ℝ) ^ d * Δ ≤ ((ε - EminusBound) / ((2 : ℝ) * Cminus)) * R ^ (2 : ℕ) →
    ∀ z q, q ≤ R →
      landmarkNativeGoodRadius g p₀ p.val U a lam ρ S K k δ ε Mbase hu Ψ hv z q →
      infDist z (P₀ : Set E) ≤ R / 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro a ha haρ lam R S hlam hDlam hlamρ hR hR1 hS Ψ₀ hsrc₀ htgt₀ hval₀
    Ψ hcharts n u hu hv₀ hv hgrad₀ hstationary Λ henergy P₀ k hP δ ε Δ Mbase
    hscoreRoot hTaylorBudget hforward hreverse hbudget
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let D := a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E)))
  let unitBallVolume := volume.real (ball (0 : E) 1)
  let Γ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
    (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
  let M₀ := Real.exp (((d : ℝ) + (2 : ℝ)) * K ^ (2 : ℕ) * ρ ^ (2 : ℕ) / (2 : ℝ)) *
    ρ ^ ((2 : ℝ) - (d : ℝ)) * Λ
  let η := 64 * K ^ 2 * (4 * lam) ^ 2
  let Cplus := ((1 + η) / (1 - η)) ^ d
  let Cminus := (1 / (1 - 2 * η)) ^ d
  let EplusBound := 10 * η ^ 2 * Cplus * Γ * M₀
  let EminusBound := 10 * η ^ 2 * Cminus * Γ * M₀ * (4 : ℝ) ^ ((d : ℝ) - 2)
  change D ≤ 2 * lam at hDlam
  change 16 * lam ≤ ρ at hlamρ
  change 2 * Cplus * δ + EplusBound < Δ at hforward
  change EminusBound < ε at hreverse
  change 4608 * (4 : ℝ) ^ d * Δ ≤
    ((ε - EminusBound) / (2 * Cminus)) * R ^ 2 at hbudget
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm : 0 < max (1 : ℝ) K := zero_lt_one.trans_le (le_max_left _ _)
    have hr : ρ ≤ 1 / (16 * max 1 K) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hm)).mp hr
    have hk := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith only [hh, hk]
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hη64 : η ≤ 1 / 64 := by
    have hk : 0 ≤ K * (4 * lam) := mul_nonneg hK (by positivity)
    have hkl : K * (4 * lam) ≤ 1 / 64 := by
      have hLρ : 4 * lam ≤ ρ / 4 := by linarith only [hlamρ]
      have hh := mul_le_mul_of_nonneg_left hLρ hK
      nlinarith only [hh, hKρ]
    have hh := (sq_le_sq₀ hk (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hkl
    dsimp only [η]
    nlinarith only [hh]
  have hCplus : 0 ≤ Cplus := by
    exact pow_nonneg (div_nonneg (by linarith only [hη]) (by linarith only [hη64])) _
  have hCminus : 0 < Cminus := by
    exact pow_pos (div_pos zero_lt_one (by linarith only [hη64])) _
  have hp3 : p.val ∈ riemannianBallOf g p₀ (3 / 2) :=
    riemannianBallOf_mono g p₀ (by norm_num) hp
  apply landmark_native_good_center_near_root_plane
    g p₀ U p hp hK hι hinj hsec a ha haρ lam R S hlam hDlam hlamρ hR hR1 hS
      Ψ₀ hsrc₀ htgt₀ hval₀ Ψ hu hv₀ hv hgrad₀ P₀ k hP δ ε Δ Mbase
      hscoreRoot hTaylorBudget
  intro x
  obtain ⟨hsrcx, htgtx, hvalx⟩ := hcharts x
  have hx3 : x.val.val ∈ riemannianBallOf g p₀ (3 / 2) :=
    riemannianBallOf_mono g p₀ (by norm_num) x.property.1
  let v : E := Ψ₀.symm x.val
  have hxroot : x.val ∈ Ψ₀.target := by
    rw [htgt₀]
    exact riemannianBallOf_mono g p.val
      (by linarith only [hDlam, hlamρ, hlam] : D ≤ 2 * ρ) x.property.2
  have hfinite : riemannianEDistOf g p.val x.val.val ≠ ⊤ :=
    ne_top_of_lt (x.property.2.trans_le le_top)
  have hdist : (riemannianEDistOf g p.val x.val.val).toReal < D :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mp x.property.2
  have hvnorm : ‖v‖ = (riemannianEDistOf g p.val x.val.val).toReal :=
    norm_symm_eq_riemannianEDist_of_open_normal_chart g p.val U Ψ₀ hsrc₀ hval₀ hxroot
  have hvlam : ‖v‖ ≤ 2 * lam := by rw [hvnorm]; exact hdist.le.trans hDlam
  have hroot := scaled_average_weakEnergyDensity_le_on_shifted_retained_normal_ball
    g p₀ U hBU hK hι hinj hsec p hp3 Ψ₀ hsrc₀ htgt₀ hval₀
      hu hv₀ hstationary henergy v lam (4 * lam) hlam
        (by linarith only [hvlam, hlam]) (by linarith only [hlamρ, hlam])
  have hratio : (4 * lam) / lam = (4 : ℝ) := by field_simp [hlam.ne']
  have hroot' : lam ^ 2 * (⨍ z in ball v lam, DeGiorgi.weakEnergyDensity hv₀ z) ≤
      Γ * M₀ * (4 : ℝ) ^ ((d : ℝ) - 2) := by
    simpa only [hratio] using hroot
  have hlamplus : lam ≤ (1 + η) * lam := by nlinarith only [mul_nonneg hη hlam.le]
  have hplus : 0 < (1 + η) * lam := hlam.trans_le hlamplus
  have hplusρ : 2 * ((1 + η) * lam) ≤ ρ := by
    have hh := mul_le_mul_of_nonneg_right hη64 hlam.le
    nlinarith only [hh, hlamρ, hlam]
  have hxcenter :=
    (scaled_average_weakEnergyDensity_bounds_on_retained_uniform_normal_chart
      g p₀ U hBU hK hι hinj hsec x.val hx3 (Ψ x) hsrcx htgtx hvalx
        hu (hv x) hstationary henergy).1 ((1 + η) * lam) hplus hplusρ
  have havg : 0 ≤ (⨍ z in ball (0 : E) ((1 + η) * lam),
      DeGiorgi.weakEnergyDensity (hv x) z) :=
    average_nonneg (fun z => DeGiorgi.weakEnergyDensity_nonneg (hv x) z)
  have hxcenter' : lam ^ 2 * (⨍ z in ball (0 : E) ((1 + η) * lam),
      DeGiorgi.weakEnergyDensity (hv x) z) ≤ Γ * M₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam.le hlamplus 2) havg).trans hxcenter
  let Eplus := 10 * η ^ 2 * Cplus * lam ^ 2 *
    (⨍ z in ball (0 : E) ((1 + η) * lam), DeGiorgi.weakEnergyDensity (hv x) z)
  let Eminus := 10 * η ^ 2 * Cminus * lam ^ 2 *
    (⨍ z in ball v lam, DeGiorgi.weakEnergyDensity hv₀ z)
  have hEp : Eplus ≤ EplusBound := by
    dsimp only [Eplus, EplusBound]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hxcenter'
      (by positivity : 0 ≤ 10 * η ^ 2 * Cplus)
  have hEm : Eminus ≤ EminusBound := by
    dsimp only [Eminus, EminusBound]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hroot'
      (by positivity : 0 ≤ 10 * η ^ 2 * Cminus)
  change 2 * Cplus * δ + Eplus < Δ ∧ Eminus < ε ∧
    4608 * (4 : ℝ) ^ d * Δ ≤ ((ε - Eminus) / (2 * Cminus)) * R ^ 2
  refine ⟨(add_le_add_right hEp _).trans_lt hforward, hEm.trans_lt hreverse, ?_⟩
  exact hbudget.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub_left hEm ε)
      (mul_pos (by norm_num : (0 : ℝ) < 2) hCminus).le) (sq_nonneg R))

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
