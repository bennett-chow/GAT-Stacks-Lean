/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ForwardFlatChartsProof
import RicciFlow.Bamler.Structure.CentredPastChartBallT2

/-! # Shi's estimates on the fixed forward window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147. This file reduces
`ForwardWindowShiStatement` (child 1 of `forwardFlatCharts_of_children`) to Hamilton's
coordinate lemma on the closed window `[-1/16, 1/8]`, by proving the Shi step.

* `forwardWindowCurvDerivBound` (proved): under the hypotheses of `ForwardWindowShiStatement`,
  every `|∇^m Rm|` is eventually uniformly bounded at the chart images of a compact set on
  `[Tᵢ - 1/16, Tᵢ + 1/8]`. The `C⁰` past convergence at the slice `-3/32` gives
  `χᵢ^* g ≥ ½ |·|²` on `B̄(x, 1)`, so the row ball of radius `1/2` about `χᵢ x` at time
  `Tᵢ - 3/32` lies in `χᵢ(B̄(x, 1))` (`chartBallCapture'`). On it `|Rm| ≤ 33` on
  `[-3/32, -1/16]` (pseudolocality from `Tᵢ - 1/8`, `forwardFlat_initialGeometry`) and
  `|Rm| ≤ C` on `[-1/16, 1/8]` (the hypothesis). Three applications of the local interior
  Shi estimate (`localInteriorShi`, Chow–Lu–Ni Thm 14.16) with initial time `Tᵢ - 3/32` and
  final times `1/8`, `1/64`, `-5/128` cover `[-1/16, 1/8]`.
* `ForwardWindowHamiltonStatement` (child): Hamilton's coordinate lemma on the closed
  window, with all `|∇^m Rm|` bounds as input.
* `forwardWindowShi_of_hamilton`: the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow.LocalInteriorShi RicciFlow.Geometry.ModelChange
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The Shi step -/

/-- **Curvature derivative bounds on the fixed forward window.** Under the hypotheses of
`ForwardWindowShiStatement`, for each compact `K` and order `m`, eventually
`|∇^m Rm|(χ i x, Tᵢ + σ) ≤ C` for `x ∈ K`, `σ ∈ [-1/16, 1/8]`. Source: Shi, J. Differential
Geom. 30 (1989); Chow–Lu–Ni, Thm 14.16; Bamler III, TeX line 7147. -/
def ForwardWindowCurvDerivBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ →
  FlatWindowConverges X T χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (T i + σ)) (χ i x) ≤
        C) →
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (T i + σ)
        (χ i x)) ≤ C

/-- **The Shi step, proved.** See the module docstring. -/
theorem forwardWindowCurvDerivBound : ForwardWindowCurvDerivBoundStatement.{u} E := by
  intro hdim X T p U χ hreg hch hpast hcurv K hK m
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set K' : Set (EuclideanSpace ℝ (Fin 4)) := Metric.closedBall 0 (R0 + 1) with hK'def
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have hballK : ∀ x ∈ K, Metric.closedBall x 1 ⊆ K' := by
    intro x hx y hy
    have h1 := mem_closedBall_zero_iff.1 (hR0 hx)
    rw [Metric.mem_closedBall] at hy
    rw [hK'def, mem_closedBall_zero_iff]
    have := norm_le_of_mem_closedBall (show y ∈ Metric.closedBall x 1 from hy)
    linarith [norm_sub_norm_le y x, dist_eq_norm y x]
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry (E := E) hdim
      one_pos one_pos le_rfl
  obtain ⟨Cf, hCf⟩ := hcurv K' hK'c
  obtain ⟨k0, hk0⟩ := hpast K' hK'c 0 (1 / 2) (by norm_num)
  set Λ : ℝ := max Cf 33 + 1 with hΛdef
  have hΛ : 0 < Λ := by linarith [le_max_right Cf 33]
  -- the curvature bound on the row balls about the chart images
  have hcov : ∀ᶠ i in atTop, ∀ x ∈ K, ∀ s ∈ Icc (T i + -3 / 32) (T i + 1 / 8),
      ∀ y : (X i).data.M,
        riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (T i + -3 / 32)) (χ i x) y ≤
            ENNReal.ofReal (1 / 2) →
          RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric s) y ≤ Λ := by
    filter_upwards [forwardFlat_initialGeometry hdim hreg hch hpast
      (σ := -1 / 8) ⟨le_rfl, by norm_num⟩ δ hδ r hr K' hK'c, hCf, eventually_ge_atTop k0,
      hch.2.1 K' hK'c] with i hps hCfi hik hK'U
    intro x hx s hs y hy
    have hlow : ∀ z ∈ Metric.closedBall x 1, ∀ v : EuclideanSpace ℝ (Fin 4),
        1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients ((X i).data.S.base.metric (T i + -3 / 32))
          (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) z v v := by
      intro z hz
      refine le_bilin_of_unit _ fun w hw => ?_
      have hmem : ((-3 / 32, z, w, w) : ℝ × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) ∈
          Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ (K' ×ˢ (Metric.closedBall 0 1 ×ˢ
            Metric.closedBall 0 1)) :=
        ⟨⟨by norm_num, by norm_num⟩, hballK x hx hz, by simp [hw], by simp [hw]⟩
      have h0 := hk0 i hik 0 le_rfl _ hmem
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have h4 := (abs_le.mp h0).1
      have hR : rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) (-3 / 32, z, w, w) =
          pullbackMetricCoefficients ((X i).data.S.base.metric (T i + -3 / 32))
            (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) z w w := rfl
      have hI : inner ℝ w w = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hw]
        norm_num
      rw [hR, hI] at h4
      linarith
    have hsm : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) (U i) :=
      (hch.2.2 i).1
    have hlt : riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (T i + -3 / 32))
        ((χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) x) y <
        ENNReal.ofReal (Real.sqrt (1 / 2) * 1) := by
      refine hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
      rw [mul_one]
      exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    obtain ⟨z, hz, rfl⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E 4 (X i).data.M
      ((X i).data.S.base.metric (T i + -3 / 32))
      (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) (U i) x 1 (1 / 2)
      hdim.symm (hch.1 i).1 hsm (by norm_num) ((hballK x hx).trans hK'U) hlow y hlt
    have hzK : z ∈ K' := hballK x hx hz
    change RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric s) (χ i z) ≤ Λ
    rcases le_total s (T i + -1 / 16) with hs1 | hs1
    · have hw : Icc (T i + -1 / 8 - 2) (T i + -1 / 8 + 2) ⊆ (X i).domain.regular :=
        (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
      have h := hrow (X i) (T i + -1 / 8) hw (χ i z) (hps z hzK) (s - (T i + -1 / 8))
        ⟨by linarith [hs.1], by linarith⟩
      rw [show T i + -1 / 8 + (s - (T i + -1 / 8)) = s by ring] at h
      have hinv : 1 / (s - (T i + -1 / 8)) ≤ 1 / (1 / 32) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [hs.1])
      linarith [le_max_right Cf 33]
    · have h := hCfi z hzK (s - T i) ⟨by linarith, by linarith [hs.2]⟩
      rw [show T i + (s - T i) = s by ring] at h
      linarith [le_max_left Cf 33]
  -- three Shi windows
  set L : ℝ → ℝ := fun τ => localInteriorShiConst (Module.finrank ℝ E) m Λ (1 / 2) τ with hL
  refine ⟨max (L (7 / 32)) (max (L (7 / 64)) (L (7 / 128))), ?_⟩
  filter_upwards [hcov] with i hi x hx σ hσ
  have hshi : ∀ τ θ : ℝ, 0 < θ → τ - θ = -3 / 32 → τ ≤ 1 / 8 → τ - θ / 2 ≤ σ → σ ≤ τ →
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (T i + σ)
        (χ i x)) ≤ L θ := by
    intro τ θ hθ hτθ hτ h1 h2
    have he : T i + τ - θ = T i + -3 / 32 := by linarith
    refine localInteriorShi 𝓘(ℝ, E) (X i).data.M (X i).data.S (X i).data.isSolution
      (a := T i - 1) (b := T i + 1) (t₀ := T i + τ) (T := θ) hΛ (by norm_num) hθ
      (by linarith) (by linarith)
      (fun t ht => (X i).domain.regular_subset
        (hreg i ((Icc_subset_Icc (by linarith) (by linarith)) ht)))
      (fun t ht => hreg i ((Icc_subset_Icc (by linarith) (by linarith))
        (Ioo_subset_Icc_self ht))) (χ i x) ?_ ?_ m (T i + σ)
      ⟨by linarith, by linarith⟩ (χ i x) ?_
    · exact (isClosed_le (Geometry.Riemannian.continuous_riemannianEDist _ _)
        continuous_const).isCompact
    · rw [he]
      intro t ht y hy
      exact hi x hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy
    · rw [riemannianEDistOf_self]
      exact zero_le
  rcases le_total (1 / 64 : ℝ) σ with h1 | h1
  · exact (hshi (1 / 8) (7 / 32) (by norm_num) (by norm_num) le_rfl (by linarith) hσ.2).trans
      (le_max_left _ _)
  rcases le_total (-5 / 128 : ℝ) σ with h2 | h2
  · exact (hshi (1 / 64) (7 / 64) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      h1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hshi (-5 / 128) (7 / 128) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hσ.1]) h2).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ## Hamilton's coordinate lemma on the closed window -/

/-- **Child: Hamilton's coordinate lemma on the closed forward window.** Rows regular on
`[Tᵢ - 3, Tᵢ + 3]`, centred charts, flat past convergence on `[Tᵢ - 1/8, Tᵢ - 1/16]`, and on
each compact `K`, for every `m`, a uniform bound `|∇^m Rm|(χ i x, Tᵢ + σ) ≤ C_{K,m}` for
`σ ∈ [-1/16, 1/8]`: then every derivative of the coordinate coefficients is uniformly bounded
on `[-1/16, 1/8] × K × B̄ × B̄`.

*Why true.* Hamilton, *A compactness property for solutions of the Ricci flow*, Amer. J.
Math. 117 (1995), Lemma 2.4 (Chow et al., *The Ricci flow: techniques and applications I*,
Ch. 3, Lemma 3.11). By the `C^∞` past convergence at `σ = -1/16`, eventually
`χᵢ^* g(Tᵢ - 1/16) ≥ ½ |·|²` near `K` and every spatial derivative of the coefficients is
bounded there; `dχᵢ` is injective and `dim = 4`, so `χᵢ` is a local diffeomorphism and the
pulled-back metrics solve `∂_σ g = -2 Ric(g)` in coordinates. `|Ric| ≤ 4|Rm| ≤ C` keeps the
coefficients uniformly equivalent on `[-1/16, 1/8]`. At fixed `x`,
`∂_σ ∂^k g = -2 ∂^k Ric` is bounded by `C(1 + |∂^k g|)` from `|∇^{≤k} Rm|` and `∂^{<k} g`
(`ChartRicciDerivativeGrowthStatement`, proved as `chartRicciDerivativeGrowth`), and
Grönwall from `σ = -1/16` bounds `∂^k g` on the closed window. Time derivatives follow from
the equation, all at the same point and time, so the closed endpoint `σ = 1/8` needs no
data beyond it (each row is smooth up to `Tᵢ + 3`). The coefficients are bilinear in
`(v, w) ∈ B̄ × B̄`. The project's `hamiltonChartMetricDerivativeNoInj` proves the same on
symmetric open windows `(-ρ², ρ²)` about a convergence time, which cannot reach `1/8` from the
past window; this is the one-sided closed-window form. Source: Bamler III, TeX line 7147. -/
def ForwardWindowHamiltonStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ →
  FlatWindowConverges X T χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (T i + σ)
        (χ i x)) ≤ C) →
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)))) v‖ ≤ C

/-- **`ForwardWindowShiStatement` over Hamilton's closed-window coordinate lemma**: the Shi
step `forwardWindowCurvDerivBound` supplies its curvature derivative input. -/
theorem forwardWindowShi_of_hamilton (hH : ForwardWindowHamiltonStatement.{u} E) :
    ForwardWindowShiStatement.{u} E := by
  intro hdim X T p U χ hreg hch hpast hcurv
  exact hH hdim X T p U χ hreg hch hpast
    (forwardWindowCurvDerivBound hdim X T p U χ hreg hch hpast hcurv)

end RicciFlow.Bamler.Structure
