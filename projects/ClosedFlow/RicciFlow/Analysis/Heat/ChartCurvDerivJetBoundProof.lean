/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBound
import RicciFlow.Analysis.Heat.ChartCurvTower

/-! # Curvature derivatives from coordinate jets: the assembly

`ChartCurvDerivJetBoundStatement E` (Hamilton, Amer. J. Math. 117 (1995), §2) over two
strictly smaller children:

* `ChartRm04JetFormulaStatement E` (geometric): the pulled back curvature tensor
  `T_0 = Φ^* Rm_h = chartCurv h Φ 0` is a fixed smooth function `F` of the coordinate `2`-jet
  of `G = Φ^* h`, on every open set where `Φ` is immersive;
* `TowerJetBoundStatement` (Euclidean calculus): the tower identity
  `∂_u T_l(v) = T_{l+1}(u, v) + ∑_r T_l(…, Γ(u, v_r), …)` with `T_0 = F(j² G)` bounds
  `‖T_m(z)‖` by a constant depending on `d, m, λ, B, F` from `G(z) ≥ λ` and
  `‖∂^{≤ m + 2} G(z)‖ ≤ B`.

Proved here: the tower identity (`chartCurvTower`, proved in the project), the open
neighbourhood of `z` on which `Φ` is immersive, and the comparison
`|∇^m Rm|_h(Φ z) ≤ d^{m+4} ‖T_m(z)‖ λ^{-(m+4)/2}`, through an `h`-orthonormal basis of
`T_{Φ z} M` and its preimage under `dΦ_z` (`curvDerivNorm_le_chartCurv`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.HamiltonChart

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.ChartRicciGrowth RicciFlow.Analysis.Heat.ChartCurvature
open RicciFlow.Analysis.Heat.ParabolicInterior (MetricJet2)
open DifferentialGeometry.Analysis (jet2)

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (the curvature tensor as a function of the `2`-jet).** For every `d` there is a
map `F` from coordinate `2`-jets to `4`-forms on `ℝ^d`, smooth on the nondegenerate jets
`jetDomain d`, such that for `Φ : ℝ^d → M` smooth with injective differential on an open `U`
(`d = dim M`) the pulled back curvature `chartCurv h Φ 0 y = Φ^* Rm_h (y)` equals
`F (j²_y Φ^* h)` for `y ∈ U`.

Source: the classical coordinate formula
`R_{ijkl} = G_{lm} (∂_i Γ^m_{jk} - ∂_j Γ^m_{ik} + Γ^m_{ip} Γ^p_{jk} - Γ^m_{jp} Γ^p_{ik})` with
`Γ` from `G⁻¹ ∂G` (the pinned `jetRm04`/`jetRiemann`); Chow et al., The Ricci flow:
techniques and applications I, Ch. 3. True: as for the Ricci tensor
(`ricciTensor_pull_eq_ricciJetFormula`), `Φ` restricted to `U` is a local diffeomorphism,
`Rm` is natural under it (`curvCovDeriv_localPull` at order `0`), and in the identity chart
of `U` the components of `Rm` of `Φ^* h` are `jetRm04` of the `2`-jet of `G`, a polynomial in
`G⁻¹`, `∂G`, `∂²G`, smooth where `det G ≠ 0`. Strictly smaller than the parent: no
derivatives of curvature and no bound. -/
def ChartRm04JetFormulaStatement : Prop :=
  ∀ d : ℕ, ∃ F : MetricJet2 d →
      ContinuousMultilinearMap ℝ (fun _ : Fin (0 + 4) => EuclideanSpace ℝ (Fin d)) ℝ,
    ContDiffOn ℝ ∞ F (jetDomain d) ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
      (Φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d))),
      d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U →
      (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y)) →
      ∀ y ∈ U, chartCurv h Φ 0 y = F (jet2 (pullbackMetricCoefficients h Φ) y)

/-- **Child (Euclidean tower bound).** Let `F` be smooth on the nondegenerate `2`-jets. Let `G`
(bilinear forms on `ℝ^d`) and `T_l` (`(l + 4)`-forms) be smooth on an open `V ∋ z`, with the
tower identity `∂_u T_l(v) = T_{l+1}(u, v) + ∑_r T_l(…, Γ(u, v_r), …)` (`Γ = christoffelVec`
of the `1`-jet of `G`) and `T_0 = F(j² G)` on `V`. If `G(z) ≥ λ` and `‖∂^j G(z)‖ ≤ B` for
`j ≤ m + 2`, then `‖T_m(z)‖ ≤ C(d, m, λ, B, F)`.

Source: Hamilton, Amer. J. Math. 117 (1995), §2. True: by the tower identity,
`T_{l+1}(y)(u, v) = ∂_u T_l(y)(v) - ∑_r T_l(y)(…, Γ(y)(u, v_r), …)` on `V`, so by induction
`∂^k T_l(z)` (`k + l ≤ m`) is a universal polynomial in `∂^{≤ k + l} T_0(z)` and
`∂^{≤ k + l - 1} Γ(z)`. Here `Γ` is smooth in `(G, ∂G)` where `det G ≠ 0`, and
`∂^i Γ(z)` involves `∂^{≤ i + 1} G(z)` and `G(z)⁻¹`, `‖G(z)⁻¹‖ ≤ c/λ`. By Faà di Bruno,
`∂^k (F ∘ j² G)(z)` is bounded by the derivatives of `F` of order `≤ k` at `j² G(z)` and
`‖∂^{≤ k + 2} G(z)‖ ≤ B`; the jet `j² G(z)` lies in the compact set
`{p | p.1 ≥ λ, ‖p.1‖, ‖p.2.1‖, ‖p.2.2‖ ≤ B}` of `jetDomain d`, on which these derivatives of
`F` are bounded. Strictly smaller than the parent: no manifold, no metric, no
curvature operator. -/
def TowerJetBoundStatement : Prop :=
  ∀ (d m : ℕ) (lam B : ℝ) (F : MetricJet2 d →
      ContinuousMultilinearMap ℝ (fun _ : Fin (0 + 4) => EuclideanSpace ℝ (Fin d)) ℝ),
    0 < lam → ContDiffOn ℝ ∞ F (jetDomain d) → ∃ C : ℝ,
    ∀ (G : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (T : (l : ℕ) → EuclideanSpace ℝ (Fin d) →
        ContinuousMultilinearMap ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ)
      (V : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)),
      IsOpen V → z ∈ V → ContDiffOn ℝ ∞ G V → (∀ l, ContDiffOn ℝ ∞ (T l) V) →
      (∀ l, ∀ y ∈ V, ∀ (u : EuclideanSpace ℝ (Fin d))
          (v : Fin (l + 4) → EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (T l) y u v = T (l + 1) y (Fin.cons u v) +
          ∑ r, T l y (Function.update v r (christoffelVec (G y) (fderiv ℝ G y) u (v r)))) →
      (∀ y ∈ V, T 0 y = F (jet2 G y)) →
      (∀ v, lam * ‖v‖ ^ 2 ≤ G z v v) →
      (∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j G z‖ ≤ B) →
      ‖T m z‖ ≤ C

section Norm

variable {E}

/-- **Norm comparison.** If `G = Φ^* h` satisfies `G(z) ≥ λ` (`d = dim M`), then
`|∇^m Rm|_h(Φ z) ≤ d^{m+4} ‖T_m(z)‖ λ^{-(m+4)/2}`, with `T_m = chartCurv h Φ m`: an
`h`-orthonormal basis `b` of `T_{Φ z} M` is `dΦ_z w` with `|w_a| ≤ λ^{-1/2}`. -/
theorem curvDerivNorm_le_chartCurv {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → M)
    (z : EuclideanSpace ℝ (Fin d)) (hd : d = Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ v, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients h Φ z v v) (m : ℕ) :
    curvDerivNorm m h (Φ z) ≤
      (Module.finrank ℝ E : ℝ) ^ (m + 4) *
        (‖chartCurv h Φ m z‖ * (Real.sqrt lam)⁻¹ ^ (m + 4)) := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := 𝓘(ℝ, E)) h (Φ z)
  set D := mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z with hD
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    let w : EuclideanSpace ℝ (Fin d) := v
    have h1 := hlow w
    have h0 : pullbackMetricCoefficients h Φ z w w = 0 := by
      change h.inner (Φ z) (D v) (D v) = 0
      rw [hv]
      simp
    rw [h0] at h1
    have h2 : ‖w‖ ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos hlam (lt_of_not_ge hc)
      linarith
    have h3 : ‖w‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
  have hfr : Module.finrank ℝ (TangentSpace (𝓡 d) z) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Φ z)) := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E
    rw [finrank_euclideanSpace_fin, hd]
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hfr).1 hinj
  have hpre : ∀ a, ∃ v : EuclideanSpace ℝ (Fin d), D v = b a := fun a => hsurj (b a)
  choose w hw using hpre
  have hwle : ∀ a, ‖w a‖ ≤ (Real.sqrt lam)⁻¹ := by
    intro a
    have h1 := hlow (w a)
    have h2 : pullbackMetricCoefficients h Φ z (w a) (w a) = 1 := by
      change h.inner (Φ z) (D (w a)) (D (w a)) = 1
      rw [hw a, hb a a]
      simp
    rw [h2] at h1
    have h3 : ‖w a‖ ^ 2 ≤ 1 / lam := (le_div_iff₀' hlam).2 h1
    rw [one_div] at h3
    rw [← Real.sqrt_inv, ← Real.sqrt_sq (norm_nonneg (w a))]
    exact Real.sqrt_le_sqrt h3
  set T := chartCurv h Φ m z with hT
  set K : ℝ := ‖T‖ * (Real.sqrt lam)⁻¹ ^ (m + 4) with hK
  have hK0 : 0 ≤ K := by positivity
  have hcomp : ∀ slots : Fin (m + 4) → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Φ z))),
      |Tensor0SBundle.component0S (I := 𝓘(ℝ, E)) b
        (curvCovDeriv (I := 𝓘(ℝ, E)) h m (Φ z)) slots| ≤ K := by
    intro slots
    rw [Tensor0SBundle.component0S_apply]
    have he : curvCovDeriv (I := 𝓘(ℝ, E)) h m (Φ z) (fun a => b (slots a)) =
        T (fun a => w (slots a)) := by
      rw [hT]
      change _ = curvCovDeriv (I := 𝓘(ℝ, E)) h m (Φ z) fun a => D (w (slots a))
      simp_rw [hw]
    rw [he, ← Real.norm_eq_abs]
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ∏ a, ‖w (slots a)‖ ≤ ∏ _a : Fin (m + 4), (Real.sqrt lam)⁻¹ := by
          gcongr with a
          exact hwle _
      _ = (Real.sqrt lam)⁻¹ ^ (m + 4) := by simp
  have hN := Tensor0SBundle.normSq0S_le_card_of_component_bound (I := 𝓘(ℝ, E)) h (Φ z)
    (m + 4) b (Tensor0SBundle.metricInverseInBasis_of_orthonormal h b hb)
    (curvCovDeriv (I := 𝓘(ℝ, E)) h m (Φ z)) K hK0 hcomp
  have hcard : (Fintype.card (Fin (m + 4) →
      Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (Φ z)))) : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ (m + 4) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at hN
  have hc1 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ (m + 4) := by positivity
  change Real.sqrt (Tensor0SBundle.normSq0S (I := 𝓘(ℝ, E)) h (Φ z) (m + 4)
    (curvCovDeriv (I := 𝓘(ℝ, E)) h m (Φ z))) ≤ _
  refine (Real.sqrt_le_sqrt hN).trans ?_
  rw [Real.sqrt_mul hc1, Real.sqrt_sq hK0]
  gcongr
  rcases (Module.finrank ℝ E).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ (m + 4) :=
      one_le_pow₀ (by exact_mod_cast hpos)
    exact Real.sqrt_le_iff.2 ⟨hc1, by nlinarith⟩

end Norm

/-- **`ChartCurvDerivJetBoundStatement`** over the jet formula of `Rm` and the Euclidean
tower bound. On `V = U ∩ G⁻¹(B(G(z), λ/2))` the form `G` is positive definite, so `Φ` is
immersive there; `chartCurvTower` gives the tower identity on `V`, the jet formula gives
`T_0 = F(j² G)` on `V`, the Euclidean child bounds `‖T_m(z)‖`, and
`curvDerivNorm_le_chartCurv` converts to `|∇^m Rm|_h(Φ z)`. -/
theorem chartCurvDerivJetBound_of_children (hF : ChartRm04JetFormulaStatement.{u} E)
    (hT : TowerJetBoundStatement) : ChartCurvDerivJetBoundStatement.{u} E := by
  intro d m lam B hlam
  obtain ⟨F, hFs, hFeq⟩ := hF d
  obtain ⟨C, hC⟩ := hT d m lam B F hlam hFs
  refine ⟨(Module.finrank ℝ E : ℝ) ^ (m + 4) * (C * (Real.sqrt lam)⁻¹ ^ (m + 4)), ?_⟩
  intro M _ _ _ _ _ h Φ U z hd hU hΦ hz hlow hjet
  set G := pullbackMetricCoefficients h Φ with hGdef
  have hGc : ContDiffOn ℝ ∞ G U := contDiffOn_pullback_metric_coefficients h hU hΦ
  set V := U ∩ G ⁻¹' Metric.ball (G z) (lam / 2) with hVdef
  have hV : IsOpen V := hGc.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hzV : z ∈ V := ⟨hz, Metric.mem_ball_self (half_pos hlam)⟩
  have hVU : V ⊆ U := inter_subset_left
  have hΦV : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ V := hΦ.mono hVU
  have hinj : ∀ y ∈ V, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y) := by
    intro y hy
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    let w : EuclideanSpace ℝ (Fin d) := v
    have h0 : G y w w = 0 := by
      have he : G y w w = h.inner (Φ y) (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y v) := rfl
      rw [he, hv]
      simp
    have hdist : ‖G y - G z‖ < lam / 2 := by
      rw [← dist_eq_norm]
      exact hy.2
    have hle : |(G y - G z) w w| ≤ ‖G y - G z‖ * ‖w‖ * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact (G y - G z).le_opNorm₂ w w
    have hsub : (G y - G z) w w = G y w w - G z w w := by
      rw [_root_.sub_apply, _root_.sub_apply]
    have hlz := hlow w
    have hnn : 0 ≤ ‖w‖ * ‖w‖ := mul_nonneg (norm_nonneg w) (norm_nonneg w)
    have hab := (abs_le.1 hle).1
    rw [hsub, h0] at hab
    have hm := mul_le_mul_of_nonneg_right hdist.le hnn
    rw [sq] at hlz
    have h2 : lam * (‖w‖ * ‖w‖) ≤ lam / 2 * (‖w‖ * ‖w‖) := by
      have : ‖G y - G z‖ * ‖w‖ * ‖w‖ = ‖G y - G z‖ * (‖w‖ * ‖w‖) := by ring
      linarith
    have h3 : ‖w‖ * ‖w‖ = 0 := by nlinarith
    exact norm_eq_zero.1 (mul_self_eq_zero.1 h3)
  have htow := chartCurvTower E d M h Φ V hd hV hΦV hinj
  have hTm : ‖chartCurv h Φ m z‖ ≤ C :=
    hC G (chartCurv h Φ) V z hV hzV (hGc.mono hVU) (fun l => (htow l).1)
      (fun l => (htow l).2) (fun y hy => hFeq M h Φ V hd hV hΦV hinj y hy) hlow hjet
  refine (curvDerivNorm_le_chartCurv h Φ z hd hlam hlow m).trans ?_
  gcongr

end RicciFlow.Analysis.Heat.HamiltonChart
