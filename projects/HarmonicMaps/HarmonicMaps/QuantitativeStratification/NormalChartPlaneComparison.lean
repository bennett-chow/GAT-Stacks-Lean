/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformNormalTransition
import HarmonicMaps.QuantitativeStratification.SymmetryComparison

/-! # Retained native plane comparison at separated radii

One common-score argument serves the direction and affine primaries. The
near-center public interfaces are exact L=2R specializations. Initial family
coherence, native tolerance matching and mass recursion are not assumed proved. -/

noncomputable section

open Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem common_symmetry_of_separated_normal_chart_queries
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖)
    (Q : Submodule ℝ E) {k : ℕ} (hQ : Module.finrank ℝ Q = k)
    {R L : ℝ} (hR : 0 < R) (hLρ : L ≤ ρ / 4) (hbuffer : ‖a‖ + R ≤ L)
    (Bₓ Bᵧ : ℝ≥0) (δy Δ εy : ℝ) :
    let η := 64 * K ^ 2 * L ^ 2
    let Rplus := (1 + η) * R
    let rminus := (1 - η) * R
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Eplus := 10 * η ^ 2 * Cplus * R ^ 2 * (Bᵧ : ℝ)
    let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
    let εcommon := (εy - Eminus) / (2 * Cminus)
    DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus ≤ δy →
    ¬ DeGiorgi.IsQuantitativelySymmetric vy (k + 1) εy 0 rminus →
    (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ (Bₓ : ℝ) →
    (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z) ≤ (Bᵧ : ℝ) →
    2 * Cplus * δy + Eplus < Δ → Eminus < εy →
    0 < εcommon ∧ Metric.ball a R ⊆ Ψx.source ∧
      Module.finrank ℝ (Q.map Axy.symm.toLinearEquiv.toLinearMap) = k ∧
      DeGiorgi.weakSymmetryEnergy vx
        (Q.map Axy.symm.toLinearEquiv.toLinearMap) a R < Δ ∧
      ¬ DeGiorgi.IsQuantitativelySymmetric vx (k + 1) εcommon a R := by
  classical
  let η := 64 * K ^ 2 * L ^ 2
  let Rplus := (1 + η) * R
  let rminus := (1 - η) * R
  let Cplus := ((1 + η) / (1 - η)) ^ d
  let Cminus := (1 / (1 - 2 * η)) ^ d
  let Eplus := 10 * η ^ 2 * Cplus * R ^ 2 * (Bᵧ : ℝ)
  let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
  let εcommon := (εy - Eminus) / (2 * Cminus)
  dsimp only
  intro hscoreY hnY henergyX henergyY hforwardMargin hreverseMargin
  obtain ⟨hη, hηbound, hrminus, _, _, _, hreverseSource, hsource, hcompare⟩ :=
    two_sided_symmetry_comparison_on_separated_normal_balls
      Ψx Ψy vx vy hpairx hpairy Axy a hρ hK hKρ hysource hanchor hgeo L hLρ R hR hbuffer
  change 0 ≤ η at hη
  change η ≤ 1 / 64 at hηbound
  change 0 < rminus at hrminus
  have hCplus : 0 < Cplus := by
    apply pow_pos
    exact div_pos (by linarith) (by linarith)
  have hCminus : 0 < Cminus := by
    apply pow_pos
    exact div_pos zero_lt_one (by linarith)
  have htwoCminus : 0 < 2 * Cminus := mul_pos (by norm_num) hCminus
  have hεcommon : 0 < εcommon :=
    div_pos (sub_pos.mpr hreverseMargin) htwoCminus
  have herrorX :
      10 * η ^ 2 * Cminus * R ^ 2 *
          (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ Eminus :=
    mul_le_mul_of_nonneg_left henergyX (by positivity)
  have herrorY :
      10 * η ^ 2 * Cplus * R ^ 2 *
          (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z) ≤ Eplus :=
    mul_le_mul_of_nonneg_left henergyY (by positivity)
  let Qx := Q.map Axy.symm.toLinearEquiv.toLinearMap
  have hQx : Module.finrank ℝ Qx = k :=
    ((Axy.symm.submoduleMap Q).toLinearEquiv.finrank_eq.symm).trans hQ
  have hback : Qx.map Axy.toLinearEquiv.toLinearMap = Q :=
    (Submodule.map_symm_eq_iff Axy.toLinearEquiv (p := Qx) (K := Q)).mp rfl
  have hscoreQx : DeGiorgi.weakSymmetryEnergy vx Qx a R < Δ := by
    have hf := (hcompare Qx).2.2.1
    rw [hback] at hf
    have hscore := mul_le_mul_of_nonneg_left hscoreY
      (show 0 ≤ 2 * Cplus by positivity)
    exact (hf.trans (add_le_add hscore herrorY)).trans_lt hforwardMargin
  have hnCommon : ¬ DeGiorgi.IsQuantitativelySymmetric vx (k + 1) εcommon a R := by
    rintro ⟨_, _, W, hW, hscoreW⟩
    apply hnY
    refine ⟨hrminus, (fun z hz => (hreverseSource hz).1),
      W.map Axy.toLinearEquiv.toLinearMap, (hcompare W).1.trans hW, ?_⟩
    calc
      DeGiorgi.weakSymmetryEnergy vy (W.map Axy.toLinearEquiv.toLinearMap) 0 rminus
          ≤ 2 * Cminus * DeGiorgi.weakSymmetryEnergy vx W a R +
              10 * η ^ 2 * Cminus * R ^ 2 *
                (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) :=
            (hcompare W).2.2.2
      _ ≤ 2 * Cminus * DeGiorgi.weakSymmetryEnergy vx W a R + Eminus :=
        add_le_add le_rfl herrorX
      _ < 2 * Cminus * εcommon + Eminus :=
        by simpa only [add_comm] using
          add_lt_add_right (mul_lt_mul_of_pos_left hscoreW htwoCminus) Eminus
      _ = εy := by
        simp only [εcommon, mul_div_cancel₀ _ htwoCminus.ne', sub_add_cancel]
  exact ⟨hεcommon, hsource, hQx, hscoreQx, hnCommon⟩

/-- Two already chosen native query planes have close directions after
transport to the same retained chart. The y-plane is pulled back by the inverse
of the supplied x-to-y transport. The native y nonsymmetry radius is contracted,
while its score radius is enlarged; neither may be silently replaced by R.

The strict margins derive a positive common-chart nonsymmetry tolerance and a
common score tolerance. The original x-plane score is only assumed on its
native containing ball. No stationarity, new plane selection, affine-offset
claim or recursive family conclusion is used. -/
theorem norm_starProjection_sub_le_of_separated_normal_chart_symmetry_queries
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {R S L : ℝ} (hR : 0 < R) (hLρ : L ≤ ρ / 4) (hbuffer : ‖a‖ + R ≤ L)
    (hcontain : ‖a‖ + R ≤ S)
    (hSsource : Metric.ball (0 : E) S ⊆ Ψx.source)
    (Bₓ Bᵧ : ℝ≥0) (δy Δ εy : ℝ) :
    let η := 64 * K ^ 2 * L ^ 2
    let Rplus := (1 + η) * R
    let rminus := (1 - η) * R
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Eplus := 10 * η ^ 2 * Cplus * R ^ 2 * (Bᵧ : ℝ)
    let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
    let εcommon := (εy - Eminus) / (2 * Cminus)
    DeGiorgi.weakSymmetryEnergy vx P 0 S < Δ →
    DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus ≤ δy →
    ¬ DeGiorgi.IsQuantitativelySymmetric vy (k + 1) εy 0 rminus →
    (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ (Bₓ : ℝ) →
    (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z) ≤ (Bᵧ : ℝ) →
    2 * Cplus * δy + Eplus < Δ → Eminus < εy →
    ‖P.starProjection -
      (Q.map Axy.symm.toLinearEquiv.toLinearMap).starProjection‖ ≤
      2 * Real.sqrt (19 * ((S / R) ^ d * Δ) / εcommon) := by
  classical
  dsimp only
  intro hscoreX hscoreY hnY henergyX henergyY hforwardMargin hreverseMargin
  obtain ⟨hεcommon, hsource, hQx, hscoreQx, hnCommon⟩ :=
    common_symmetry_of_separated_normal_chart_queries
      Ψx Ψy vx vy hpairx hpairy Axy a hρ hK hKρ hysource hanchor hgeo
      Q hQ hR hLρ hbuffer Bₓ Bᵧ δy Δ εy
      hscoreY hnY henergyX henergyY hforwardMargin hreverseMargin
  let Qx := Q.map Axy.symm.toLinearEquiv.toLinearMap
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg a)).trans hcontain
  have hball : Metric.ball a R ⊆ Metric.ball (0 : E) S :=
    Metric.ball_subset_ball' (by simpa only [dist_zero_right, add_comm] using hcontain)
  have hlocal : DeGiorgi.IsQuantitativelySymmetric vx k Δ a R :=
    ⟨hR, hsource, Qx, hQx, hscoreQx⟩
  have hgap := DeGiorgi.norm_starProjection_sub_le_of_symmetry_on_containing_balls
    vx P Qx hP hQx (a := (0 : E)) (b := a) (z := a)
    (r := R) (R := S) (S := R) hRS (le_refl R)
    hSsource hsource hball (Subset.refl _) hscoreX hscoreQx hlocal hnCommon hεcommon
  have hratio : 1 ≤ (S / R) ^ d :=
    one_le_pow₀ ((le_div_iff₀ hR).mpr (by simpa only [one_mul] using hRS))
  simpa only [div_self hR.ne', one_pow, max_eq_left hratio] using hgap

/-- The same two native planes, with their actual normal shifts, have close
clipped affine planes and close affine projection maps after transport by the
same retained isometry. The y-plane in x-coordinates has anchor `a + Axy.symm w`.

The containing score ball, enlarged y score ball and contracted y nonsymmetry
ball are exactly those of the direction theorem. The additional budgets are
scalar score/normal-shift margins, not a common-chart affine comparison premise.
The supplied inner anchor belongs to the actual first shifted plane. A stricter
scalar clipping margin derives the second inner anchor as its actual projection
onto the second shifted plane, and hence gives the global projection bound. -/
theorem affine_projection_comparison_of_separated_normal_chart_symmetry_queries
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {R S L : ℝ} (hR : 0 < R) (hLρ : L ≤ ρ / 4) (hbuffer : ‖a‖ + R ≤ L)
    (hcontain : ‖a‖ + R ≤ S)
    (hSsource : Metric.ball (0 : E) S ⊆ Ψx.source)
    (Bₓ Bᵧ : ℝ≥0) (δy Δ εy : ℝ)
    (v w xclip a₀ : E) (hv : v ∈ Pᗮ) (hw : w ∈ Qᗮ)
    {rclip σ : ℝ} (hrclip : 0 < rclip) (hRclip : R ≤ 500 * rclip)
    (hxclip : dist xclip a ≤ 2 * rclip)
    (ha₀ : a₀ ∈ AffineSubspace.mk' v P)
    (ha₀x : dist a₀ xclip ≤ rclip / 4)
    (hshift : ‖v‖ + ‖w‖ ≤ σ * rclip) :
    let η := 64 * K ^ 2 * L ^ 2
    let Rplus := (1 + η) * R
    let rminus := (1 - η) * R
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Eplus := 10 * η ^ 2 * Cplus * R ^ 2 * (Bᵧ : ℝ)
    let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
    let εcommon := (εy - Eminus) / (2 * Cminus)
    let τ := Real.sqrt (((S / R) ^ d * Δ) / εcommon)
    let εclip := (20000 * τ + 4 * σ) * rclip
    DeGiorgi.weakSymmetryEnergy vx P 0 S < Δ →
    DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus ≤ δy →
    ¬ DeGiorgi.IsQuantitativelySymmetric vy (k + 1) εy 0 rminus →
    (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ (Bₓ : ℝ) →
    (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z) ≤ (Bᵧ : ℝ) →
    2 * Cplus * δy + Eplus < Δ → Eminus < εy →
    5000 * τ + σ ≤ 1 / 4 →
    Metric.hausdorffEDist
        ((AffineSubspace.mk' v P : Set E) ∩ Metric.ball xclip rclip)
        ((AffineSubspace.mk' (a + Axy.symm w)
          (Q.map Axy.symm.toLinearEquiv.toLinearMap) : Set E) ∩
            Metric.ball xclip rclip) ≤ ENNReal.ofReal εclip ∧
      (εclip < rclip / 4 → ∀ z : E,
        dist (EuclideanGeometry.orthogonalProjection (AffineSubspace.mk' v P) z : E)
          (EuclideanGeometry.orthogonalProjection
            (AffineSubspace.mk' (a + Axy.symm w)
              (Q.map Axy.symm.toLinearEquiv.toLinearMap)) z : E) ≤
            εclip + (4 * εclip / rclip) * dist z a₀) := by
  classical
  let η := 64 * K ^ 2 * L ^ 2
  let Cminus := (1 / (1 - 2 * η)) ^ d
  let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
  let εcommon := (εy - Eminus) / (2 * Cminus)
  let τ := Real.sqrt (((S / R) ^ d * Δ) / εcommon)
  let εclip := (20000 * τ + 4 * σ) * rclip
  let Qx := Q.map Axy.symm.toLinearEquiv.toLinearMap
  let Lx := AffineSubspace.mk' v P
  let Ly := AffineSubspace.mk' (a + Axy.symm w) Qx
  dsimp only
  intro hscoreX hscoreY hnY henergyX henergyY hforwardMargin hreverseMargin
    hmargin
  obtain ⟨hεcommon, hsource, hQx, hscoreQx, hnCommon⟩ :=
    common_symmetry_of_separated_normal_chart_queries
      Ψx Ψy vx vy hpairx hpairy Axy a hρ hK hKρ hysource hanchor hgeo
      Q hQ hR hLρ hbuffer Bₓ Bᵧ δy Δ εy
      hscoreY hnY henergyX henergyY hforwardMargin hreverseMargin
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg a)).trans hcontain
  have hball : Metric.ball a R ⊆ Metric.ball (0 : E) S :=
    Metric.ball_subset_ball' (by simpa only [dist_zero_right, add_comm] using hcontain)
  have hlocal : DeGiorgi.IsQuantitativelySymmetric vx k Δ a R :=
    ⟨hR, hsource, Qx, hQx, hscoreQx⟩
  have hratio : 1 ≤ (S / R) ^ d :=
    one_le_pow₀ ((le_div_iff₀ hR).mpr (by simpa only [one_mul] using hRS))
  change 0 < εcommon at hεcommon
  change 5000 * τ + σ ≤ 1 / 4 at hmargin
  have hσ : 0 ≤ σ := by
    have hh : 0 ≤ σ * rclip := (add_nonneg (norm_nonneg v) (norm_nonneg w)).trans hshift
    exact (mul_nonneg_iff_of_pos_right hrclip).mp hh
  have hτ : 0 ≤ τ := Real.sqrt_nonneg _
  have hτsq : τ ^ 2 = (S / R) ^ d * Δ / εcommon :=
    Real.sq_sqrt (div_nonneg
      (mul_nonneg (zero_le_one.trans hratio) hlocal.tolerance_pos.le) hεcommon.le)
  have hτbound : 20000 * τ ≤ 1 := by linarith only [hmargin, hσ]
  have hbudget : (20000 : ℝ) ^ 2 * (S / R) ^ d * Δ ≤ εcommon := by
    have hsquare : (20000 : ℝ) ^ 2 * τ ^ 2 ≤ 1 := by
      simpa only [mul_pow, one_pow] using
        ((sq_le_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20000) hτ)
          zero_le_one).mpr hτbound)
    rw [hτsq, ← mul_div_assoc] at hsquare
    simpa only [one_mul, mul_assoc] using (div_le_iff₀ hεcommon).mp hsquare
  have hwx : Axy.symm w ∈ Qxᗮ := by
    change Axy.symm w ∈ (Q.map Axy.symm.toLinearEquiv.toLinearMap)ᗮ
    rw [← Submodule.map_orthogonal_equiv]
    exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  have hshiftX : ‖Pᗮ.starProjection v‖ + ‖Qxᗮ.starProjection (Axy.symm w)‖ ≤
      σ * rclip := by
    rw [Pᗮ.starProjection_eq_self_iff.mpr hv,
      Qxᗮ.starProjection_eq_self_iff.mpr hwx, Axy.symm.norm_map]
    exact hshift
  have hclip : Metric.hausdorffEDist ((Lx : Set E) ∩ Metric.ball xclip rclip)
      ((Ly : Set E) ∩ Metric.ball xclip rclip) ≤ ENNReal.ofReal εclip := by
    simpa only [zero_add] using
      (DeGiorgi.hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
        vx P Qx hP hQx
        (a := (0 : E)) (b := a) (z := a) (x := xclip) (a₀ := a₀)
        (v := v) (w := Axy.symm w) (ℓ := R) (R := S) (S := R)
        (ρ := rclip) (K := (S / R) ^ d) (δ := Δ) (ε := εcommon) (σ := σ)
        hRS (le_refl R) hSsource hsource hball (Subset.refl _)
        hscoreX hscoreQx hlocal hnCommon (Or.inr rfl) (le_refl _)
        (by simpa only [div_self hR.ne', one_pow] using hratio)
        hbudget hrclip hRclip hxclip (by simpa only [zero_add] using ha₀)
        ha₀x hshiftX hmargin)
  have hεclip : 0 ≤ εclip := by
    dsimp only [εclip, τ]
    positivity
  change Metric.hausdorffEDist ((Lx : Set E) ∩ Metric.ball xclip rclip)
      ((Ly : Set E) ∩ Metric.ball xclip rclip) ≤ ENNReal.ofReal εclip ∧ _
  refine ⟨hclip, ?_⟩
  intro hprojectionMargin
  change εclip < rclip / 4 at hprojectionMargin
  have ha₀half : a₀ ∈ (Lx : Set E) ∩ Metric.ball xclip (rclip / 2) :=
    ⟨ha₀, Metric.mem_ball.mpr (by linarith only [ha₀x, hrclip])⟩
  let b₀ : E := (EuclideanGeometry.orthogonalProjection Ly a₀ : E)
  have hb₀ : b₀ ∈ Ly := (EuclideanGeometry.orthogonalProjection Ly a₀).property
  have hab : dist a₀ b₀ ≤ εclip := by
    change dist a₀ (EuclideanGeometry.orthogonalProjection Ly a₀ : E) ≤ εclip
    rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    simpa only [dist_self, mul_zero, add_zero] using
      (AffineSubspace.infDist_le_of_clipped_hausdorffEDist_le
        Lx Ly (z := a₀) hrclip hεclip ha₀half hclip ha₀)
  have hb₀half : b₀ ∈ (Ly : Set E) ∩ Metric.ball xclip (rclip / 2) := by
    refine ⟨hb₀, Metric.mem_ball.mpr ?_⟩
    calc
      dist b₀ xclip ≤ dist b₀ a₀ + dist a₀ xclip := dist_triangle _ _ _
      _ = dist a₀ b₀ + dist a₀ xclip := by rw [dist_comm b₀ a₀]
      _ ≤ εclip + rclip / 4 := add_le_add hab ha₀x
      _ < rclip / 2 := by linarith only [hprojectionMargin]
  intro z
  exact AffineSubspace.dist_orthogonalProjection_le_of_hausdorffEDist_le
    Lx Ly hrclip hεclip ha₀half hb₀half hclip z

/-- The original near-center statement, specialized from the separated-radius primary. -/
theorem norm_starProjection_sub_le_of_normal_chart_symmetry_queries
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {R S : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ / 8) (ha : ‖a‖ ≤ R)
    (hcontain : ‖a‖ + R ≤ S)
    (hSsource : Metric.ball (0 : E) S ⊆ Ψx.source)
    (Bₓ Bᵧ : ℝ≥0) (δy Δ εy : ℝ) :
    let η := 256 * K ^ 2 * R ^ 2
    let Rplus := (1 + η) * R
    let rminus := (1 - η) * R
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Eplus := 10 * η ^ 2 * Cplus * R ^ 2 * (Bᵧ : ℝ)
    let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
    let εcommon := (εy - Eminus) / (2 * Cminus)
    DeGiorgi.weakSymmetryEnergy vx P 0 S < Δ →
    DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus ≤ δy →
    ¬ DeGiorgi.IsQuantitativelySymmetric vy (k + 1) εy 0 rminus →
    (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ (Bₓ : ℝ) →
    (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z) ≤ (Bᵧ : ℝ) →
    2 * Cplus * δy + Eplus < Δ → Eminus < εy →
    ‖P.starProjection -
      (Q.map Axy.symm.toLinearEquiv.toLinearMap).starProjection‖ ≤
      2 * Real.sqrt (19 * ((S / R) ^ d * Δ) / εcommon) := by
  have hLρ : 2 * R ≤ ρ / 4 := by linarith only [hRρ]
  have hbuffer : ‖a‖ + R ≤ 2 * R := by linarith only [ha]
  have hη : 64 * K ^ 2 * (2 * R) ^ 2 = 256 * K ^ 2 * R ^ 2 := by ring
  simpa only [hη] using
    norm_starProjection_sub_le_of_separated_normal_chart_symmetry_queries
      Ψx Ψy vx vy hpairx hpairy Axy a hρ hK hKρ hysource hanchor hgeo
      P Q hP hQ hR hLρ hbuffer hcontain hSsource Bₓ Bᵧ δy Δ εy

/-- The original near-center statement, specialized from the separated-radius primary. -/
theorem affine_projection_comparison_of_normal_chart_symmetry_queries
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {R S : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ / 8) (ha : ‖a‖ ≤ R)
    (hcontain : ‖a‖ + R ≤ S)
    (hSsource : Metric.ball (0 : E) S ⊆ Ψx.source)
    (Bₓ Bᵧ : ℝ≥0) (δy Δ εy : ℝ)
    (v w xclip a₀ : E) (hv : v ∈ Pᗮ) (hw : w ∈ Qᗮ)
    {rclip σ : ℝ} (hrclip : 0 < rclip) (hRclip : R ≤ 500 * rclip)
    (hxclip : dist xclip a ≤ 2 * rclip)
    (ha₀ : a₀ ∈ AffineSubspace.mk' v P)
    (ha₀x : dist a₀ xclip ≤ rclip / 4)
    (hshift : ‖v‖ + ‖w‖ ≤ σ * rclip) :
    let η := 256 * K ^ 2 * R ^ 2
    let Rplus := (1 + η) * R
    let rminus := (1 - η) * R
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Eplus := 10 * η ^ 2 * Cplus * R ^ 2 * (Bᵧ : ℝ)
    let Eminus := 10 * η ^ 2 * Cminus * R ^ 2 * (Bₓ : ℝ)
    let εcommon := (εy - Eminus) / (2 * Cminus)
    let τ := Real.sqrt (((S / R) ^ d * Δ) / εcommon)
    let εclip := (20000 * τ + 4 * σ) * rclip
    DeGiorgi.weakSymmetryEnergy vx P 0 S < Δ →
    DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus ≤ δy →
    ¬ DeGiorgi.IsQuantitativelySymmetric vy (k + 1) εy 0 rminus →
    (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ (Bₓ : ℝ) →
    (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z) ≤ (Bᵧ : ℝ) →
    2 * Cplus * δy + Eplus < Δ → Eminus < εy →
    5000 * τ + σ ≤ 1 / 4 →
    Metric.hausdorffEDist
        ((AffineSubspace.mk' v P : Set E) ∩ Metric.ball xclip rclip)
        ((AffineSubspace.mk' (a + Axy.symm w)
          (Q.map Axy.symm.toLinearEquiv.toLinearMap) : Set E) ∩
            Metric.ball xclip rclip) ≤ ENNReal.ofReal εclip ∧
      (εclip < rclip / 4 → ∀ z : E,
        dist (EuclideanGeometry.orthogonalProjection (AffineSubspace.mk' v P) z : E)
          (EuclideanGeometry.orthogonalProjection
            (AffineSubspace.mk' (a + Axy.symm w)
              (Q.map Axy.symm.toLinearEquiv.toLinearMap)) z : E) ≤
            εclip + (4 * εclip / rclip) * dist z a₀) := by
  have hLρ : 2 * R ≤ ρ / 4 := by linarith only [hRρ]
  have hbuffer : ‖a‖ + R ≤ 2 * R := by linarith only [ha]
  have hη : 64 * K ^ 2 * (2 * R) ^ 2 = 256 * K ^ 2 * R ^ 2 := by ring
  simpa only [hη] using
    affine_projection_comparison_of_separated_normal_chart_symmetry_queries
      Ψx Ψy vx vy hpairx hpairy Axy a hρ hK hKρ hysource hanchor hgeo
      P Q hP hQ hR hLρ hbuffer hcontain hSsource Bₓ Bᵧ δy Δ εy
      v w xclip a₀ hv hw hrclip hRclip hxclip ha₀ ha₀x hshift

section CommonCenter
open Metric

/-- The same separated native queries control the root-normal center offset,
without requiring a clipping anchor or selecting a new assigned plane. -/
theorem normal_center_sq_le_of_separated_normal_chart_symmetry_queries
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (v : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) v = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖v‖ ≤ r →
      ∀ z ∈ closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - v)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - v‖)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {s S L : ℝ} (hs : 0 < s) (hLρ : L ≤ ρ / 4)
    (hbuffer : ‖v‖ + s ≤ L) (hcontain : ‖v‖ + s ≤ S)
    (hSsource : ball (0 : E) S ⊆ Ψx.source)
    (Bₓ Bᵧ : ℝ≥0) (δ Δ ε : ℝ) :
    let η := 64 * K ^ 2 * L ^ 2
    let Cplus := ((1 + η) / (1 - η)) ^ d
    let Cminus := (1 / (1 - 2 * η)) ^ d
    let Eplus := 10 * η ^ 2 * Cplus * s ^ 2 * (Bᵧ : ℝ)
    let Eminus := 10 * η ^ 2 * Cminus * s ^ 2 * (Bₓ : ℝ)
    let εc := (ε - Eminus) / (2 * Cminus)
    DeGiorgi.weakSymmetryEnergy vx P 0 S < Δ →
    DeGiorgi.weakSymmetryEnergy vy Q 0 ((1 + η) * s) ≤ δ →
    ¬ DeGiorgi.IsQuantitativelySymmetric vy (k + 1) ε 0 ((1 - η) * s) →
    (⨍ z in ball v s, DeGiorgi.weakEnergyDensity vx z) ≤ (Bₓ : ℝ) →
    (⨍ z in ball (0 : E) ((1 + η) * s), DeGiorgi.weakEnergyDensity vy z) ≤ (Bᵧ : ℝ) →
    2 * Cplus * δ + Eplus < Δ → Eminus < ε →
    14 * ((S / s) ^ d * Δ) ≤ εc →
      0 < εc ∧ εc * ‖Pᗮ.starProjection v‖ ^ 2 ≤
        72 * ((S / s) ^ d * Δ) * s ^ 2 := by
  dsimp only
  intro hscoreP hscoreQ hn hEX hEY hforward hreverse hsmall
  obtain ⟨hεc, hsource, hQx, hscoreQx, hnX⟩ :=
    common_symmetry_of_separated_normal_chart_queries
      Ψx Ψy vx vy hpairx hpairy Axy v hρ hK hKρ hysource hanchor hgeo
      Q hQ hs hLρ hbuffer Bₓ Bᵧ δ Δ ε
      hscoreQ hn hEX hEY hforward hreverse
  have hsS : s ≤ S := by linarith [norm_nonneg v]
  have hb : ball v s ⊆ ball (0 : E) S := by
    apply ball_subset_ball'
    simpa only [dist_zero_right, add_comm] using hcontain
  have hlocal : DeGiorgi.IsQuantitativelySymmetric vx k Δ v s :=
    ⟨hs, hsource, Q.map Axy.symm.toLinearEquiv.toLinearMap, hQx, hscoreQx⟩
  refine ⟨hεc, ?_⟩
  simpa only [sub_zero] using
    DeGiorgi.norm_normal_center_sq_le_of_symmetry_on_containing_ball
      vx P hP hsS hSsource hb hscoreP hlocal hnX hsmall
end CommonCenter


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

end
