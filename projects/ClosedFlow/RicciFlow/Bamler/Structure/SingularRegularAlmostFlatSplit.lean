/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlatOfScalarZeroSplit
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison

/-! # (F-1r) regular points of a singular space are infinitesimally Euclidean (job J453)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Definition 2.15 (l.683–705), clause 3
(`d|_{ℛ_X} = d_{g_X}`). Target: `SingularRegularAlmostFlatStatement`
(`Box218FlatOfScalarZeroSplit.lean`).

*Route (no normal coordinates).* Fix `a ∈ ℛ_X` and `K > 1`.

* `isInfinitesimallyFlat4_bot_of_biLipschitz` (pure metric geometry): if for every `K > 1` there
  is a map `π : ℝ⁴ → X`, `π 0 = x`, that is `K`-bi-Lipschitz on a ball `B(0, r)` and whose image
  of `B(0, r)` contains a ball `B(x, ρ₁)`, then `X` is almost `ℝ⁴` at small scales about `x`:
  with `K = 1 + δ`, the distortion on `B(0, ρ)` is `≤ δ ⋅ 2ρ`, and a point `y = π v` of
  `B(x, ρ)` has `|v| < Kρ`, so `π (v / K)` lies within `(K - 1)|v| < δ K ρ` of `y`.
* `singularRegularBiLipschitzChart`: the chart `π = ι ∘ φ⁻¹ ∘ A⁻¹` with `φ` the manifold chart at
  `a` and `A = metricChartEuclideanEquiv g_X a` (an orthonormal frame of `g_X(a)` read in the
  chart). `exists_open_riemannianEDistOf_comparison` gives `K`-bi-Lipschitz comparison of `d_g`
  with `|A φ x - A φ y|` on a neighbourhood of `a` (continuity of `g` in the chart and short
  near-minimising curves), and clause 3 (`edist_eq`) turns `d_g` into `d`. The covering clause
  holds because `ι` is an open embedding.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-- **A `K`-bi-Lipschitz chart of `X` at `x` on `B(0, r)`**: `π 0 = x`, `π` is `K`-bi-Lipschitz
on `B(0, r)`, and `π(B(0, r))` contains a ball about `x`. -/
def IsBiLipschitzChart4 {X : Type} [MetricSpace X] (x : X) (K r : ℝ) (π : 𝔼⁴ → X) : Prop :=
  π 0 = x ∧ (∀ v ∈ ball (0 : 𝔼⁴) r, ∀ w ∈ ball (0 : 𝔼⁴) r,
      dist (π v) (π w) ≤ K * dist v w ∧ dist v w ≤ K * dist (π v) (π w)) ∧
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ y ∈ ball x ρ₁, ∃ v ∈ ball (0 : 𝔼⁴) r, π v = y

/-- The quotient distance of `ℝ⁴/{1}` is the Euclidean distance. -/
theorem iInf_dist_bot (a b : 𝔼⁴) :
    ⨅ γ : (⊥ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)), dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b) = dist a b := by
  have h : ∀ γ : (⊥ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)),
      dist a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b) = dist a b := by
    intro γ
    rw [Subgroup.mem_bot.mp γ.2]
    rfl
  simp only [h, ciInf_const]

/-- **Bi-Lipschitz charts at all `K > 1` make a point infinitesimally Euclidean.** -/
theorem isInfinitesimallyFlat4_bot_of_biLipschitz {X : Type} [MetricSpace X] (x : X)
    (h : ∀ K : ℝ, 1 < K → ∃ r : ℝ, 0 < r ∧ ∃ π : 𝔼⁴ → X, IsBiLipschitzChart4 x K r π) :
    IsInfinitesimallyFlat4 x ⊥ := by
  intro ε hε
  set δ := min (ε / 4) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨r, hr, π, h0, hlip, ρ₁, hρ₁, hcov⟩ := h (1 + δ) (by linarith)
  refine ⟨min r ρ₁, lt_min hr hρ₁, fun ρ hρ hρ₀ => ⟨π, h0, ?_, ?_⟩⟩
  · intro y hy
    have hyρ : dist y x < ρ := mem_ball.1 hy
    obtain ⟨v, hv, rfl⟩ :=
      hcov y (mem_ball.2 (hyρ.trans_le (hρ₀.trans (min_le_right _ _))))
    have hv0 := (hlip v hv 0 (mem_ball_self hr)).2
    rw [h0, dist_zero_right] at hv0
    have hvρ : ‖v‖ < (1 + δ) * ρ := by
      calc ‖v‖ ≤ (1 + δ) * dist (π v) x := hv0
        _ < (1 + δ) * ρ := by gcongr
    have hvr : ‖v‖ < r := by simpa using mem_ball.1 hv
    have hK : (0 : ℝ) < 1 + δ := by linarith
    have hnorm : ‖(1 + δ)⁻¹ • v‖ = (1 + δ)⁻¹ * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK.le)]
    have hsub : (1 + δ)⁻¹ • v - v = (-(δ / (1 + δ))) • v := by
      have hc : -(δ / (1 + δ)) = (1 + δ)⁻¹ - 1 := by
        field_simp
        ring
      rw [hc, sub_smul, one_smul]
    have hdist : dist ((1 + δ)⁻¹ • v) v = δ / (1 + δ) * ‖v‖ := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity)]
    have hinv : (1 + δ)⁻¹ * ‖v‖ ≤ ‖v‖ := by
      have : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [norm_nonneg v]
    have ha : (1 + δ)⁻¹ • v ∈ ball (0 : 𝔼⁴) r := by
      rw [mem_ball, dist_zero_right, hnorm]
      exact hinv.trans_lt hvr
    refine ⟨(1 + δ)⁻¹ • v, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hnorm, inv_mul_lt_iff₀ hK]
      exact hvρ
    · have h1 := (hlip _ ha v hv).1
      rw [hdist] at h1
      have h2 : (1 + δ) * (δ / (1 + δ) * ‖v‖) = δ * ‖v‖ := by
        field_simp
      rw [h2] at h1
      have h3 : δ * ‖v‖ ≤ δ * ((1 + δ) * ρ) := by gcongr
      have e1 : δ * δ * ρ ≤ δ * ρ := mul_le_mul_of_nonneg_right (by nlinarith) hρ.le
      have e2 : δ * ρ ≤ ε / 4 * ρ := mul_le_mul_of_nonneg_right hδε hρ.le
      have e3 : 0 ≤ ε * ρ := by positivity
      linarith
  · intro a ha b hb
    rw [iInf_dist_bot]
    have hρr : ρ ≤ r := hρ₀.trans (min_le_left _ _)
    have ha' : a ∈ ball (0 : 𝔼⁴) r := ball_subset_ball hρr ha
    have hb' : b ∈ ball (0 : 𝔼⁴) r := ball_subset_ball hρr hb
    obtain ⟨hup, hlow⟩ := hlip a ha' b hb'
    have hab : dist a b < 2 * ρ := by
      have := dist_triangle a 0 b
      rw [mem_ball] at ha hb
      rw [dist_comm 0 b] at this
      linarith
    have hd0 : 0 ≤ dist (π a) (π b) := dist_nonneg
    have he0 : 0 ≤ dist a b := dist_nonneg
    have hd2 : dist (π a) (π b) ≤ 2 * dist a b := by nlinarith
    have f1 : δ * dist a b ≤ δ * (2 * ρ) := mul_le_mul_of_nonneg_left hab.le hδ0.le
    have f2 : δ * dist (π a) (π b) ≤ δ * (4 * ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have f3 : δ * ρ ≤ ε / 4 * ρ := mul_le_mul_of_nonneg_right hδε hρ.le
    have f4 : 0 ≤ ε * ρ := by positivity
    rw [abs_sub_le_iff]
    constructor
    · linarith
    · linarith

/-- **(F-1r) bi-Lipschitz charts at regular points.** For every singular space structure of
dimension `4` on `X`, every `a ∈ ℛ_X` and every `K > 1`, there is a `K`-bi-Lipschitz chart of `X`
at `ι a`. -/
def SingularRegularBiLipschitzChartStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X) (a : reg.R) (K : ℝ), 1 < K →
    ∃ r : ℝ, 0 < r ∧ ∃ π : 𝔼⁴ → X, IsBiLipschitzChart4 (reg.ι a) K r π

/-- **(F-1r) over the bi-Lipschitz chart child.** -/
theorem singularRegularAlmostFlat_of_biLipschitzChart
    (h : SingularRegularBiLipschitzChartStatement) : SingularRegularAlmostFlatStatement :=
  fun X _ reg a => isInfinitesimallyFlat4_bot_of_biLipschitz _ fun K hK => h X reg a K hK

/-- **Bi-Lipschitz charts at regular points** (the chart `ι ∘ φ⁻¹ ∘ A⁻¹`, `A` a `g_X(a)`-orthonormal
frame read in the manifold chart `φ` at `a`). -/
theorem singularRegularBiLipschitzChart : SingularRegularBiLipschitzChartStatement := by
  intro X _ reg a K hK
  have : LocallyCompactSpace reg.R := ChartedSpace.locallyCompactSpace 𝔼⁴ reg.R
  obtain ⟨U, haU, -, hcomp⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_open_riemannianEDistOf_comparison reg.g a hK
  set A := DifferentialGeometry.Geometry.Metric.metricChartEuclideanEquiv reg.g a with hA
  set φ := extChartAt (𝓡 4) a with hφ
  set C : EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔼⁴)) ≃ₗᵢ[ℝ] 𝔼⁴ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_euclideanSpace_fin)) with hC
  set c₀ : 𝔼⁴ := C (A (φ a)) with hc₀
  set Φ : reg.R → 𝔼⁴ := fun x => C (A (φ x)) - c₀ with hΦ
  set L : 𝔼⁴ → 𝔼⁴ := fun v => A.symm (C.symm (v + c₀)) with hL
  set χ : 𝔼⁴ → reg.R := fun v => φ.symm (L v) with hχ
  have hbil : ∀ x ∈ U, ∀ y ∈ U,
      edist (Φ x) (Φ y) ≤ ENNReal.ofReal K * DifferentialGeometry.riemannianEDistOf reg.g x y ∧
        DifferentialGeometry.riemannianEDistOf reg.g x y ≤
          ENNReal.ofReal K * edist (Φ x) (Φ y) := by
    intro x hx y hy
    have he : edist (Φ x) (Φ y) = edist (A (φ x)) (A (φ y)) := by
      simp only [hΦ, edist_sub_right, LinearIsometryEquiv.edist_map]
    rw [he, DifferentialGeometry.Geometry.Metric.edist_metricChartEuclideanEquiv]
    exact hcomp x hx y hy
  have ha0 : φ a ∈ φ.target := φ.map_source (mem_extChartAt_source a)
  have hL0 : L 0 = φ a := by simp [hL, hc₀]
  have hχ0 : χ 0 = a := by
    simp only [hχ, hL0]
    exact φ.left_inv (mem_extChartAt_source a)
  have hLc : Continuous L := by
    simp only [hL]
    fun_prop
  have hχc : ContinuousAt χ 0 := by
    refine ContinuousAt.comp (f := L) (g := φ.symm) ?_ hLc.continuousAt
    rw [hL0]
    exact continuousAt_extChartAt_symm a
  have hN : L ⁻¹' φ.target ∩ χ ⁻¹' U ∈ 𝓝 (0 : 𝔼⁴) := by
    refine inter_mem (hLc.continuousAt.preimage_mem_nhds ?_) (hχc.preimage_mem_nhds ?_)
    · rw [hL0]
      exact extChartAt_target_mem_nhds a
    · rw [hχ0]
      exact U.isOpen.mem_nhds haU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hΦχ : ∀ v ∈ ball (0 : 𝔼⁴) r, Φ (χ v) = v := by
    intro v hv
    have hvt : L v ∈ φ.target := (hball hv).1
    simp only [hΦ, hχ]
    rw [φ.right_inv hvt]
    simp [hL]
  have hχΦ : ∀ b ∈ φ.source, χ (Φ b) = b := by
    intro b hb
    simp only [hχ, hL, hΦ, sub_add_cancel, LinearIsometryEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    exact φ.left_inv hb
  refine ⟨r, hr, fun v => reg.ι (χ v), ?_, ?_, ?_⟩
  · simp only [hχ0]
  · intro v hv w hw
    have hχv : χ v ∈ U := (hball hv).2
    have hχw : χ w ∈ U := (hball hw).2
    obtain ⟨h1, h2⟩ := hbil _ hχv _ hχw
    rw [hΦχ v hv, hΦχ w hw, ← reg.singular.edist_eq, edist_dist, edist_dist,
      ← ENNReal.ofReal_mul (by linarith)] at h1 h2
    have hK0 : 0 ≤ K := by linarith
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2,
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1⟩
  · set W : Set reg.R := φ.source ∩ Φ ⁻¹' ball 0 r with hW
    have hΦc : ContinuousOn Φ φ.source :=
      (show Continuous fun z : 𝔼⁴ => C (A z) - c₀ by fun_prop).comp_continuousOn
        (continuousOn_extChartAt a)
    have hWo : IsOpen W := hΦc.isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_ball
    have haW : a ∈ W := ⟨mem_extChartAt_source a, by simp [hΦ, hc₀, hr]⟩
    have hιW : IsOpen (reg.ι '' W) := reg.singular.isOpenEmbedding.isOpenMap W hWo
    obtain ⟨ρ₁, hρ₁, hsub⟩ := Metric.isOpen_iff.mp hιW (reg.ι a) ⟨a, haW, rfl⟩
    refine ⟨ρ₁, hρ₁, fun y hy => ?_⟩
    obtain ⟨b, hbW, rfl⟩ := hsub hy
    refine ⟨Φ b, hbW.2, ?_⟩
    change reg.ι (χ (Φ b)) = reg.ι b
    rw [hχΦ b hbW.1]

/-- **(F-1r) `SingularRegularAlmostFlatStatement`**: every regular point of a 4-dimensional
singular space is infinitesimally `ℝ⁴`. -/
theorem singularRegularAlmostFlat : SingularRegularAlmostFlatStatement :=
  singularRegularAlmostFlat_of_biLipschitzChart singularRegularBiLipschitzChart

end RicciFlow.Bamler.Structure
